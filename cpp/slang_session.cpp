#include "slang_session.h"
#include "slang_model.h"
#include "slang/analysis/AnalysisManager.h"
#include "slang/analysis/DataFlowAnalysis.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/EvalContext.h"
#include "slang/ast/expressions/AssertionExpr.h"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/expressions/CallExpression.h"
#include "slang/ast/expressions/ConversionExpression.h"
#include "slang/ast/expressions/LiteralExpressions.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/expressions/OperatorExpressions.h"
#include "slang/ast/expressions/SelectExpressions.h"
#include "slang/ast/statements/ConditionalStatements.h"
#include "slang/ast/statements/LoopStatements.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/ast/types/NetType.h"
#include "slang/ast/types/TypePrinter.h"
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/driver/Driver.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/util/VersionInfo.h"
#include "vigil/src/ffi.rs.h"
#include <algorithm>
#include <deque>
#include <mutex>
#include "slang/util/ScopeGuard.h"
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>

namespace vigil::frontend {
using namespace slang;
using namespace slang::ast;
rust::String text(std::string_view value) {
  return rust::String(value.data(), value.size());
}
template <class T> rust::String tag(T value) { return text(toString(value)); }

// Capture all phases through the diagnostic engine, including analysis-only
// errors. Preserve rendered severity, location, and notes without writing
// stderr.
class CapturedDiagnostics : public TextDiagnosticClient {
public:
  explicit CapturedDiagnostics(rust::Vec<rust::String> &output)
      : output(output) {
    showColors(false);
  }
  void report(const ReportedDiagnostic &diagnostic) override {
    TextDiagnosticClient::report(diagnostic);
    output.push_back(text(getString()));
    clear();
  }

private:
  rust::Vec<rust::String> &output;
};

template <class T> struct Handles {
  std::vector<const T *> objects;
  flat_hash_map<const T *, uint32_t> ids;
  uint32_t add(const T *object) {
    if (!object)
      return 0;
    if (auto it = ids.find(object); it != ids.end())
      return it->second;
    if (objects.size() >= UINT32_MAX)
      throw std::runtime_error("AST handle limit exceeded");
    objects.push_back(object);
    const auto id = uint32_t(objects.size());
    ids.emplace(object, id);
    return id;
  }
  const T &get(uint32_t id) const {
    if (!id || id > objects.size())
      throw std::runtime_error("invalid AST handle");
    return *objects[id - 1];
  }
};

static bool isRecord(const Type &type) {
  auto kind = type.getCanonicalType().kind;
  return kind == SymbolKind::PackedStructType || kind == SymbolKind::PackedUnionType ||
         kind == SymbolKind::UnpackedStructType;
}

// Lookup resolves a hoisted enumerator to its original declaration. Use that
// same handle when walking declarations; other transparent members are not
// necessarily constants (e.g. an inherited class member).
static const Symbol &enumDeclaration(const Symbol &member) {
  if (auto *alias = member.as_if<TransparentMemberSymbol>();
      alias && alias->wrapped.kind == SymbolKind::EnumValue)
    return alias->wrapped;
  return member;
}

// A static local's declaration initializer runs at startup, not on a call.
static bool hasStaticInitializer(const Scope &scope) {
  for (auto &member : scope.members()) {
    if (member.kind == SymbolKind::Variable) {
      auto &var = member.as<VariableSymbol>();
      if (var.lifetime == VariableLifetime::Static && var.getInitializer())
        return true;
    } else if (auto *block = member.as_if<StatementBlockSymbol>()) {
      if (hasStaticInitializer(*block))
        return true;
    }
  }
  return false;
}

// Only unwrap sequential statement containers, never declarations, forks, or
// control flow. Slang may represent a statement label as a named block.
template <typename Leaf>
static bool allLeaves(const Statement &s, std::string_view label, const Leaf &accept) {
  if (s.syntax && s.syntax->label)
    label = s.syntax->label->name.valueText();
  if (auto *b = s.as_if<BlockStatement>()) {
    if (b->blockKind != StatementBlockKind::Sequential)
      return false;
    if (b->blockSymbol) {
      for (auto &member : b->blockSymbol->members())
        if (member.kind != SymbolKind::StatementBlock)
          return false;
      if (!b->blockSymbol->name.empty())
        label = b->blockSymbol->name;
    }
    return allLeaves(b->body, label, accept);
  }
  if (auto *list = s.as_if<StatementList>())
    return std::ranges::all_of(list->list, [&](auto *child) {
      return allLeaves(*child, label, accept);
    });
  return s.kind == StatementKind::Empty || accept(s, label);
}

// A discarded observer may capture into its own SVA locals, but must not
// schedule calls or write design state. Unknown effects keep the original
// directive on the ordinary lowering path.
struct ObserverEffects : ASTVisitor<ObserverEffects, VisitFlags::AllGood> {
  bool readOnly = true;
  bool requiresCapture = false;
  void checkCapture(const ValueExpressionBase &e) {
    if (auto *v = e.symbol.as_if<VariableSymbol>())
      requiresCapture |= v->lifetime == VariableLifetime::Automatic ||
                         v->flags.has(VariableFlags::Const);
  }
  void handle(const NamedValueExpression &e) { checkCapture(e); }
  void handle(const HierarchicalValueExpression &e) { checkCapture(e); }
  void handle(const ConversionExpression &e) {
    requiresCapture |= e.isConstCast;
    visitDefault(e);
  }
  bool diagnosticOnly(const Statement *stmt) {
    return !stmt || allLeaves(*stmt, {}, [&](const Statement &s, std::string_view) {
      auto *action = s.as_if<ExpressionStatement>();
      auto *call = action ? action->expr.as_if<CallExpression>() : nullptr;
      if (!call || !call->isSystemCall())
        return false;
      auto name = call->getSubroutineName();
      if (name != "$error" && name != "$warning" && name != "$info")
        return false;
      // Reporting is inert for RTL, but evaluating a report's arguments may not be.
      visitDefault(*call);
      return readOnly;
    });
  }
  void handle(const AssignmentExpression &e) {
    const auto *symbol = e.left().getSymbolReference();
    readOnly &= symbol && symbol->kind == SymbolKind::LocalAssertionVar;
    visitDefault(e);
  }
  void handle(const UnaryExpression &e) {
    if (e.op == UnaryOperator::Preincrement || e.op == UnaryOperator::Predecrement ||
        e.op == UnaryOperator::Postincrement || e.op == UnaryOperator::Postdecrement) {
      auto *s = e.operand().getSymbolReference();
      readOnly &= s && s->kind == SymbolKind::LocalAssertionVar;
    }
    visitDefault(e);
  }
  void handle(const CallExpression &e) {
    static const std::unordered_set<std::string_view> observers{
        "$past", "$sampled", "$stable", "$changed", "$rose", "$fell", "$onehot",
        "$onehot0", "$isunknown", "$countones", "$countbits", "$bits", "$clog2",
        "$signed", "$unsigned", "$time"};
    readOnly &= integralEnumMethod(e) ||
                (e.isSystemCall() && observers.contains(e.getSubroutineName()));
    visitDefault(e);
  }
  void handle(const AssertionInstanceExpression &e) {
    if (e.isRecursiveProperty) {
      readOnly = false;
      return;
    }
    visitDefault(e); // Includes per-attempt local initializers.
  }
  template <typename T> void handle(const T &node) {
    if constexpr (std::is_base_of_v<Expression, T>) {
      switch (node.kind) {
      case ExpressionKind::NewClass:
      case ExpressionKind::NewCovergroup:
      case ExpressionKind::CopyClass:
        readOnly = false;
        return;
      default: break;
      }
    }
    visitDefault(node);
  }
};

// Follow bound callees, not syntax references from other tops or dead callers.
// A declaration is not a call: descend into its body only once it is needed.
struct FunctionSelection : ASTVisitor<FunctionSelection, VisitFlags::AllGood> {
  std::unordered_set<const SubroutineSymbol *> needed;
  std::unordered_set<const Symbol *> omittedObservers;
  std::unordered_set<std::string> targets;
  bool project = false;

  bool unselected(AssertionKind kind, std::string_view name) const {
    return project && (kind == AssertionKind::CoverProperty ||
                       kind == AssertionKind::CoverSequence ||
                       (kind == AssertionKind::Assert && !targets.empty() &&
                        !targets.contains(std::string(name))));
  }
  // A delay is irrelevant only if the *whole* initial process is an
  // unselected observer. Never strip a delay from an executable sequence.
  bool initialObserversOnly(const Statement &stmt, std::string_view label,
                            bool &sawObserver) const {
    return allLeaves(stmt, label, [&](const Statement &s, std::string_view name) {
      if (auto *t = s.as_if<TimedStatement>()) {
        auto *delay = t->timing.as_if<DelayControl>();
        if (!delay)
          return false;
        ObserverEffects effects;
        delay->expr.visit(effects);
        return effects.readOnly && initialObserversOnly(t->stmt, name, sawObserver);
      }
      auto *a = s.as_if<ImmediateAssertionStatement>();
      if (!a || !unselected(a->assertionKind, name))
        return false;
      ObserverEffects effects;
      a->cond.visit(effects);
      sawObserver = true;
      return effects.readOnly && effects.diagnosticOnly(a->ifTrue) &&
             effects.diagnosticOnly(a->ifFalse);
    });
  }
  void handle(const ProceduralBlockSymbol &block) {
    if (project && block.procedureKind == ProceduralBlockKind::Initial && !targets.empty()) {
      bool sawObserver = false;
      if (initialObserversOnly(block.getBody(), block.name, sawObserver) && sawObserver) {
        omittedObservers.insert(&block);
        return;
      }
    }
    if (project && block.isFromAssertion) {
      auto name = block.name;
      const Statement *stmt = &block.getBody();
      while (true) {
        if (auto *b = stmt->as_if<BlockStatement>()) {
          if (b->blockSymbol && !b->blockSymbol->name.empty())
            name = b->blockSymbol->name;
          stmt = &b->body;
        } else if (auto *l = stmt->as_if<StatementList>(); l && l->list.size() == 1)
          stmt = l->list.front();
        else
          break;
      }
      if (auto *a = stmt->as_if<ConcurrentAssertionStatement>()) {
        if (unselected(a->assertionKind, name)) {
          ObserverEffects effects;
          if (effects.diagnosticOnly(a->ifTrue) && effects.diagnosticOnly(a->ifFalse)) {
            a->propertySpec.visit(effects);
            if (effects.readOnly) {
              omittedObservers.insert(&block);
              return;
            }
          }
        }
      }
    }
    visitDefault(block);
  }

  void include(const SubroutineSymbol &fn) {
    if (needed.insert(&fn).second)
      visitDefault(fn);
  }
  void handle(const CallExpression &call) {
    if (!call.isSystemCall())
      include(*std::get<const SubroutineSymbol *>(call.subroutine));
    visitDefault(call); // Arguments may themselves call functions.
  }
  void handle(const FormalArgumentSymbol &arg) {
    // VIR retains a live function's default even when a caller supplies the argument.
    if (auto *expr = arg.getDefaultValue())
      expr->visit(*this);
  }
  void handle(const SubroutineSymbol &fn) {
    if (fn.subroutineKind != SubroutineKind::Function ||
        fn.flags != MethodFlags::None || !fn.getSyntax() || hasStaticInitializer(fn))
      include(fn);
  }
  void handle(const GenerateBlockSymbol &block) {
    if (!block.isUninstantiated) {
      visitDefaults(block);
      visitDefault(block);
    }
  }
  void handle(const InstanceBodySymbol &body) {
    visitDefaults(body);
    visitDefault(body);
  }
  void handle(const ClockingBlockSymbol &block) {
    block.getEvent().visit(*this);
    visitDefault(block);
  }
  void visitDefaults(const Scope &scope) {
    if (auto *disable = scope.getCompilation().getDefaultDisable(scope))
      disable->visit(*this);
  }
  void collect(const RootSymbol &root) {
    for (auto *top : root.topInstances)
      top->visit(*this);
    // Package storage is global, not an instance. Keep its startup effects,
    // including static local initializers, even without a runtime call.
    for (auto *unit : root.compilationUnits) {
      for (const auto &member : unit->members()) {
        if (auto *pkg = member.as_if<PackageSymbol>()) {
          for (const auto &item : pkg->members()) {
            if (item.kind == SymbolKind::Variable || item.kind == SymbolKind::Subroutine)
              item.visit(*this);
          }
        } else if (member.kind == SymbolKind::Subroutine) {
          member.visit(*this);
        }
      }
    }
  }
  bool omit(const Symbol &member) const {
    auto *fn = member.as_if<SubroutineSymbol>();
    return omittedObservers.contains(&member) || (fn && !needed.contains(fn));
  }
};

struct ParsedState {
  rust::Vec<rust::String> diagnostics;
  driver::Driver driver;
  std::mutex mutex;
  bool parsed = false;

  // Slang normally treats concrete syntax as read-only, but some instance
  // syntax fixups reparent existing children to compilation-arena nodes. A
  // lock alone does not make those links valid for the *next* Compilation.
  std::vector<std::pair<syntax::SyntaxNode *, syntax::SyntaxNode::ParentRef>>
      parents;
  void rememberTree(syntax::SyntaxNode &root) {
    std::vector<syntax::SyntaxNode *> pending{&root};
    while (!pending.empty()) {
      auto *n = pending.back();
      pending.pop_back();
      parents.emplace_back(n, n->parent);
      for (size_t i = 0, count = n->getChildCount(); i < count; ++i) {
        if (auto *child = n->childNode(i))
          pending.push_back(child);
      }
    }
  }
};

struct SlangSession::Impl {
  // Reverse destruction: release all ASTs and handles, roll back temporary
  // source buffers, unlock, and only then allow the parse owner to die.
  std::shared_ptr<ParsedState> owner;
  std::unique_lock<std::mutex> lease;
  ScopeGuard<std::function<void()>> buffers;
  driver::Driver &driver;
  rust::Vec<rust::String> diagnostics;
  explicit Impl(std::shared_ptr<ParsedState> rtl)
      : owner(std::move(rtl)), lease(owner->mutex),
        buffers(owner->driver.sourceManager.checkpointBuffers()),
        driver(owner->driver), diagnostics(owner->diagnostics) {}
  ~Impl() {
    for (auto &[node, parent] : owner->parents)
      node->parent = parent;
  }
  std::optional<ParsedModel> model;
  std::optional<ParsedModel> startup;
  std::optional<ParsedTemporalLemmas> lemmas;
  std::unique_ptr<Compilation> compilation;
  std::unique_ptr<analysis::AnalysisManager> analysis;
  FunctionSelection functions;
  std::unordered_map<const ConcurrentAssertionStatement *,
                     const TimingControl *>
      assertionClocks;
  std::unordered_map<const TimingControl *, std::vector<const ValueSymbol *>>
      implicitSensitivity;
  bool ok = false;
  Handles<Symbol> symbols;
  Handles<Type> types;
  Handles<Expression> expressions;
  Handles<Statement> statements;
  Handles<TimingControl> timings;
  Handles<AssertionExpr> temporals;
  void bindImplicit(const ProceduralBlockSymbol &block) {
    if (!analysis || block.procedureKind != ProceduralBlockKind::Always)
      return;
    auto *stmt = &block.getBody();
    while (true) {
      if (auto *wrapper = stmt->as_if<BlockStatement>())
        stmt = &wrapper->body;
      else if (auto *list = stmt->as_if<StatementList>(); list && list->list.size() == 1)
        stmt = list->list.front();
      else
        break;
    }
    auto *timed = stmt->as_if<TimedStatement>();
    if (!timed || timed->timing.kind != TimingControlKind::ImplicitEvent ||
        implicitSensitivity.contains(&timed->timing))
      return;
    auto remember = [&](const analysis::AnalyzedProcedure &proc) {
      auto controls = proc.getTimingControls();
      auto &list = proc.getSensitivityList();
      if (controls.size() != 1 || controls[0] != timed ||
          (list.kind != analysis::SensitivityList::Kind::Implicit &&
           list.kind != analysis::SensitivityList::Kind::None))
        return;
      auto &symbols = implicitSensitivity[&timed->timing];
      for (auto &read : list.reads) {
        // Default IEEE @* sensitivity covers the whole identifier.
        if (read.bitRange.first != 0 ||
            read.bitRange.second + 1 != read.symbol->getType().getSelectableWidth())
          throw std::runtime_error("partial implicit sensitivity is not supported");
        symbols.push_back(read.symbol);
      }
    };
    if (auto *scope = analysis->getAnalyzedScope(*block.getParentScope())) {
      for (auto &proc : scope->procedures) {
        if (proc.analyzedSymbol == &block) {
          remember(proc);
          return;
        }
      }
    }
    // Slang may analyze only a canonical sibling. Run its same analysis on
    // this bound block rather than importing the sibling's symbol identities.
    analysis::AnalysisContext context(*analysis);
    analysis::DefaultDFA dfa(context, block, true);
    dfa.run();
    if (!dfa.bad && dfa.getAssertions().empty()) {
      analysis::AnalyzedProcedure proc(context, block, nullptr, dfa);
      for (const auto &diag : context.diagnostics) {
        if (diag.isError())
          throw std::runtime_error("Slang analysis rejected the instance's @* procedure");
      }
      remember(proc);
    }
  }
  std::deque<ConstantValue> constants;
  uint32_t value(ConstantValue value) {
    if (!value)
      throw std::runtime_error("Slang did not produce a constant value");
    constants.push_back(std::move(value));
    return uint32_t(constants.size());
  }
  AstSource source(SourceRange range) {
    AstSource result{};
    auto original = driver.sourceManager.getFullyOriginalRange(range);
    if (original.start().valid()) {
      result.file = text(driver.sourceManager.getFileName(original.start()));
      result.start = uint32_t(original.start().offset());
      result.end = original.end().buffer() == original.start().buffer()
                       ? uint32_t(original.end().offset())
                       : result.start;
    }
    return result;
  }
  void members(const Scope &scope, rust::Vec<uint32_t> &output) {
    for (auto &member : scope.members()) {
      if (!functions.omit(member))
        output.push_back(symbols.add(&enumDeclaration(member)));
    }
  }
};

SlangSession::SlangSession(const CompileRequest &request)
    : SlangSession(ParsedRtl(request), "", "", "", "", "") {}

ParsedRtl::ParsedRtl(const CompileRequest &request)
    : state(std::make_shared<ParsedState>()) {
  auto &driver = state->driver;
  driver.diagEngine.setFormatter<const Type *>(
      std::make_shared<TypeArgFormatter>());
  driver.addStandardArgs();
  driver.setTerminalColorsEnabled(false);
  driver.diagEngine.clearClients();
  driver.diagEngine.addClient(
      std::make_shared<CapturedDiagnostics>(state->diagnostics));
  std::vector<std::string> args{"vigil-slang-ffi", "--std", "1800-2023"};
  if (request.allow_hierarchical_const)
    args.emplace_back("--allow-hierarchical-const");
  auto checked = [](const rust::String &value, const char *field) {
    std::string result(value.data(), value.size());
    if (result.find('\0') != std::string::npos)
      throw std::runtime_error(std::string("compile request ") + field +
                               " contains an embedded NUL");
    return result;
  };
  auto append = [&](const char *option, const char *field, const auto &values) {
    for (auto &value : values) {
      args.emplace_back(option);
      args.push_back(checked(value, field));
    }
  };
  append("-I", "include_dirs", request.include_dirs);
  append("-D", "defines", request.defines);
  append("--top", "top_modules", request.top_modules);
  append("-G", "parameters", request.parameters);
  for (auto &file : request.source_files)
    args.push_back(checked(file, "source_files"));
  std::vector<const char *> argv;
  for (auto &arg : args)
    argv.push_back(arg.c_str());
  if (!driver.parseCommandLine(int(argv.size()), argv.data()) ||
      !driver.processOptions()) {
    state->diagnostics.push_back("Slang rejected the compile request.");
    return;
  }
  // Tasks can coexist (e.g. composition leaves); don't pin a machine-sized
  // pool per task. Respect explicit driver settings on compile requests.
  if (!driver.options.numThreads)
    driver.options.numThreads = 4;
  state->parsed =
      driver.parseAllSources() && driver.diagEngine.getNumErrors() == 0;
  if (!state->parsed && state->diagnostics.empty())
    state->diagnostics.push_back("Slang failed to load RTL sources.");
  if (state->parsed) {
    for (const auto &tree : driver.syntaxTrees)
      state->rememberTree(tree->root());
    for (const auto &tree : driver.sourceLoader.getLibraryMaps())
      state->rememberTree(tree->root());
  }
}
std::unique_ptr<ParsedRtl> parse_rtl(const CompileRequest &request) {
  return std::make_unique<ParsedRtl>(request);
}
std::unique_ptr<SlangSession>
open_parsed_session(const ParsedRtl &rtl, rust::Str source, rust::Str path,
                    rust::Str startup, rust::Str lemmasSource,
                    rust::Str lemmasPath) {
  return std::make_unique<SlangSession>(rtl, source, path, startup,
                                        lemmasSource, lemmasPath);
}
SlangSession::SlangSession(const ParsedRtl &rtl, rust::Str modelSource,
                           rust::Str modelPath, rust::Str startupSource,
                           rust::Str lemmasSource, rust::Str lemmasPath)
    : impl(std::make_unique<Impl>(rtl.state)) {
  auto &driver = impl->driver;
  if (!impl->owner->parsed)
    return;
  // Keep the parsed diagnostic mappings, include-stack history, and limits,
  // but never carry a candidate's counters or fatal-error latch forward.
  DiagnosticEngine diagnostics(driver.diagEngine);
  diagnostics.clearClients();
  diagnostics.setFormatter<const Type *>(std::make_shared<TypeArgFormatter>());
  diagnostics.addClient(
      std::make_shared<CapturedDiagnostics>(impl->diagnostics));
  // This is a compilation option, not a preprocessor or parser option.
  auto &genblk = driver.options.compilationFlags.at(
      CompilationFlags::AllowUnnamedGenerate);
  auto saved = genblk;
  ScopeGuard restore([&] { genblk = saved; });
  if (!modelPath.empty() || !lemmasPath.empty())
    genblk = true;
  impl->compilation = driver.createCompilation();
  if (!impl->compilation) {
    impl->diagnostics.push_back("Slang did not create a compilation.");
    return;
  }
  // Bind before diagnostics are cached and before analysis freezes the AST.
  if (!startupSource.empty()) {
    impl->startup =
        parseModel(*impl->compilation, driver.sourceManager,
                   std::string_view(startupSource.data(), startupSource.size()),
                   "case-startup.sva");
    diagnostics.issue(impl->startup->syntax->diagnostics());
  }
  if (!modelPath.empty()) {
    impl->model =
        parseModel(*impl->compilation, driver.sourceManager,
                   std::string_view(modelSource.data(), modelSource.size()),
                   std::string_view(modelPath.data(), modelPath.size()));
    diagnostics.issue(impl->model->syntax->diagnostics());
  }
  if (!lemmasPath.empty()) {
    impl->lemmas = parseTemporalLemmas(
        *impl->compilation, driver.sourceManager,
        std::string_view(lemmasSource.data(), lemmasSource.size()),
        std::string_view(lemmasPath.data(), lemmasPath.size()));
    diagnostics.issue(impl->lemmas->syntax->diagnostics());
  }
  if (diagnostics.getNumErrors() != 0)
    return;
  // Driver::reportCompilation(quiet=true), into the private engine.
  diagnostics.issue(impl->compilation->getAllDiagnostics());
  if (diagnostics.getNumErrors() == 0)
    impl->analysis = driver.runAnalysis(*impl->compilation, diagnostics);
  impl->ok = diagnostics.getNumErrors() == 0;
}
SlangSession::~SlangSession() = default;
AstModel SlangSession::model() { return model_info(false); }
AstModel SlangSession::startup() { return model_info(true); }
rust::Vec<AstTemporalLemma> SlangSession::temporal_lemmas() {
  rust::Vec<AstTemporalLemma> result;
  if (!impl->ok || !impl->lemmas)
    return result;
  for (const auto &entry : impl->lemmas->entries) {
    AstTemporalLemma item{};
    item.name = text(entry.name);
    item.scope = impl->symbols.add(entry.scope);
    item.temporal = impl->temporals.add(entry.temporal);
    item.source = impl->source(entry.source);
    result.push_back(std::move(item));
  }
  return result;
}
AstModel SlangSession::model_info(bool startup) {
  const auto &selected = startup ? impl->startup : impl->model;
  if (!impl->ok || !selected)
    throw std::runtime_error("no valid abstraction model in this session");
  const auto &model = *selected;
  AstModel result{};
  for (auto *fn : model.functions)
    result.functions.push_back(impl->symbols.add(fn));
  for (const auto &ghost : model.ghosts) {
    result.ghosts.push_back(AstGhost{text(ghost.step), impl->symbols.add(ghost.symbol)});
  }
  for (const auto &observation : model.observations) {
    AstObservation item{};
    item.kind = text(observation.kind);
    item.target = text(observation.target);
    item.symbol = impl->symbols.add(observation.symbol);
    result.observations.push_back(std::move(item));
  }
  result.name = text(model.name);
  result.target = text(model.target);
  result.clause = text(model.clause);
  result.prefix_trace = text(model.prefixTrace);
  result.has_prefix_trace = model.hasPrefixTrace;
  result.cycle_trace = text(model.cycleTrace);
  result.prefix = text(model.prefix);
  result.cycle = text(model.cycle);
  result.recurrent = text(model.recurrent);
  result.smt_seconds = model.smtSeconds;
  result.dependencies = text(model.dependencies);
  result.inspect_smt = model.inspectSmt;
  result.scope = impl->symbols.add(model.scope);
  for (const auto &entry : model.entries) {
    AstModelEntry item{};
    item.has_dependencies = entry.hasDependencies;
    item.dependencies = text(entry.dependencies);
    item.implication = entry.implication;
    item.region = text(entry.region);
    item.on = text(entry.on);
    item.name = text(entry.name);
    item.from = text(entry.from);
    item.to = text(entry.to);
    item.transitions = text(entry.transitions);
    item.role = text(entry.role);
    item.initial = entry.initial;
    item.precheck_seconds = entry.precheckSeconds;
    item.expr = impl->expressions.add(entry.expression);
    item.source = impl->source(entry.source);
    result.entries.push_back(std::move(item));
  }
  return result;
}
FrontendResult SlangSession::status() const {
  FrontendResult r{};
  r.ok = impl->ok;
  r.slang_version = VersionInfo::getVersionString();
  r.top_instance_count =
      impl->compilation
          ? uint32_t(impl->compilation->getRoot().topInstances.size())
          : 0;
  for (auto &diagnostic : impl->diagnostics)
    r.diagnostics.push_back(diagnostic);
  return r;
}
rust::Vec<uint32_t> SlangSession::roots(bool project, rust::Slice<const rust::String> targets) {
  if (!impl->ok)
    throw std::runtime_error("cannot lower an invalid Slang compilation");
  rust::Vec<uint32_t> roots;
  const auto &root = impl->compilation->getRoot();
  impl->functions.project = project;
  for (const auto &target : targets) {
    std::string_view spec(target.data(), target.size());
    impl->functions.targets.emplace(spec.substr(spec.rfind('.') + 1));
  }
  impl->functions.collect(root);
  // These expressions are bound in detached scopes, not top instance members.
  for (auto *model : {&impl->startup, &impl->model}) {
    if (*model) {
      for (const auto &entry : (*model)->entries)
        entry.expression->visit(impl->functions);
    }
  }
  // Unit-level storage and default assertion contexts cannot be silently
  // dropped.
  for (auto *unit : impl->compilation->getRoot().compilationUnits) {
    for (auto &entry : unit->members()) {
      auto &member = enumDeclaration(entry);
      if (impl->functions.omit(member))
        continue;
      if (member.kind == SymbolKind::Package || member.kind == SymbolKind::Subroutine ||
          member.kind == SymbolKind::EnumValue ||
          (member.kind == SymbolKind::TypeAlias &&
           (member.as<TypeAliasType>().targetType.getType().isEnum() ||
            isRecord(member.as<TypeAliasType>().targetType.getType())))) {
        roots.push_back(impl->symbols.add(&member));
        continue;
      }
      // Imports affect Slang lookup only; all value/call references below
      // already identify the original declaration, not a copied import.
      if (member.kind != SymbolKind::Definition &&
          member.kind != SymbolKind::Sequence && member.kind != SymbolKind::Property &&
          member.kind != SymbolKind::EmptyMember &&
          member.kind != SymbolKind::ExplicitImport &&
          member.kind != SymbolKind::WildcardImport)
        throw std::runtime_error("unsupported compilation-unit member " +
                                 std::string(toString(member.kind)) + " " +
                                 std::string(member.name));
    }
  }
  for (auto *top : impl->compilation->getRoot().topInstances)
    roots.push_back(impl->symbols.add(top));
  return roots;
}

AstType SlangSession::type_info(uint32_t id) {
  auto &p = *impl;
  const auto &t = p.types.get(id).getCanonicalType();
  AstType r{};
  r.kind = tag(t.kind);
  if (isRecord(t)) {
    if (auto *u = t.as_if<PackedUnionType>(); u && (u->isTagged || u->isSoft))
      throw std::runtime_error("tagged and soft packed unions are not supported");
    const bool unpacked = t.kind == SymbolKind::UnpackedStructType;
    auto remaining = unpacked ? t.getBitstreamWidth() : 0;
    if (unpacked && (!t.isFixedSize() || remaining == 0 || remaining > UINT32_MAX))
      throw std::runtime_error("unpacked struct requires fixed-size bit storage");
    for (auto &f : t.as<Scope>().membersOfType<FieldSymbol>()) {
      AstRecordField field{};
      field.name = text(f.name);
      if (unpacked) {
        if (f.getInitializer())
          throw std::runtime_error("unpacked struct field declaration initializers are not supported");
        const auto size = f.getType().getBitstreamWidth();
        if (!size || size > remaining)
          throw std::runtime_error("unsupported unpacked struct field layout");
        remaining -= size;
        // Private storage encoding, not an SV integral bit offset.
        field.offset = uint32_t(remaining);
      } else {
        field.offset = uint32_t(f.bitOffset);
      }
      field.ty = p.types.add(&f.getType());
      r.fields.push_back(std::move(field));
    }
  } else if (t.kind == SymbolKind::PackedArrayType) {
    auto &a = t.as<PackedArrayType>();
    r.element = p.types.add(&a.elementType);
    r.left = a.range.left;
    r.right = a.range.right;
  } else if (t.kind == SymbolKind::FixedSizeUnpackedArrayType) {
    auto &a = t.as<FixedSizeUnpackedArrayType>();
    r.element = p.types.add(&a.elementType);
    r.left = a.range.left;
    r.right = a.range.right;
  }
  if (t.isIntegral()) {
    r.width = t.getBitWidth();
    r.is_signed = t.isSigned();
    r.four_state = t.isFourState();
  }
  return r;
}

AstConstant SlangSession::constant(uint32_t id) {
  auto &p = *impl;
  if (!id || id > p.constants.size())
    throw std::runtime_error("invalid constant handle");
  const auto &v = p.constants[id - 1];
  AstConstant r{};
  if (v.isInteger()) {
    r.kind = "Integer";
    auto &integer = v.integer();
    r.width = integer.getBitWidth();
    // Slang stores little-endian value words followed (when needed) by an
    // unknown-bit plane: unknown+0 = X, unknown+1 = Z (SVInt::operator[]).
    const auto *words = integer.getRawPtr();
    const auto count = (r.width + 63u) / 64u;
    for (uint32_t i = 0; i < count; ++i) {
      auto mask = i + 1 == count && r.width % 64
                      ? (uint64_t(1) << (r.width % 64)) - 1
                      : UINT64_MAX;
      auto value = words[i] & mask;
      auto unknown = integer.hasUnknown() ? words[count + i] & mask : 0;
      r.value.push_back(value & ~unknown);
      r.x.push_back(~value & unknown);
      r.z.push_back(value & unknown);
    }
  } else if (v.isUnpacked()) {
    r.kind = "Array";
    for (auto &element : v.elements())
      r.elements.push_back(p.value(element));
  } else if (v.isString()) {
    r.kind = "String";
    for (auto byte : v.str())
      r.bytes.push_back(uint8_t(byte));
  } else
    throw std::runtime_error("unsupported Slang constant category");
  return r;
}

AstSymbol SlangSession::symbol(uint32_t id) {
  auto &p = *impl;
  auto &s = p.symbols.get(id);
  AstSymbol r{};
  r.kind = tag(s.kind);
  r.name = text(s.name);
  if (p.analysis) {
    for (auto *assertion : p.analysis->getAnalyzedAssertions(s)) {
      if (auto *statement = std::get_if<const ConcurrentAssertionStatement *>(
              &assertion->astNode)) {
        p.assertionClocks[*statement] = assertion->getSemanticLeadingClock();
      }
    }
  }
  r.source = p.source(SourceRange(s.location, s.location));
  if (auto parent = s.getParentScope())
    r.owner = p.symbols.add(&parent->asSymbol());
  switch (s.kind) {
  case SymbolKind::Package: {
    auto &package = s.as<PackageSymbol>();
    r.automatic = package.defaultLifetime == VariableLifetime::Automatic;
    p.members(package, r.members);
    break;
  }
  case SymbolKind::TypeAlias:
    r.ty = p.types.add(&s.as<TypeAliasType>().targetType.getType());
    break;
  case SymbolKind::TypeParameter: {
    auto &parameter = s.as<TypeParameterSymbol>();
    r.ty = p.types.add(&parameter.targetType.getType());
    r.is_local = parameter.isLocalParam();
    break;
  }
  case SymbolKind::Instance: {
    auto &i = s.as<InstanceSymbol>();
    if (i.getDefinition().definitionKind != DefinitionKind::Module)
      throw std::runtime_error("only module instances are supported");
    r.definition = p.symbols.add(&i.getDefinition());
    r.body = p.symbols.add(&i.body);
    p.members(i.body, r.members);
    for (auto *symbol : i.body.getPortList()) {
      if (symbol->kind != SymbolKind::Port)
        throw std::runtime_error("only simple signal ports are supported");
      auto &port = symbol->as<PortSymbol>();
      AstPort connection{};
      connection.symbol = p.symbols.add(symbol);
      if (i.getParentScope()->asSymbol().kind != SymbolKind::Root) {
        if (port.direction != ArgumentDirection::In &&
            port.direction != ArgumentDirection::Out)
          throw std::runtime_error("inout/ref port connections require resolution semantics");
        auto *bound = i.getPortConnection(port);
        auto *actual = bound ? bound->getExpression() : nullptr;
        if (actual && port.direction == ArgumentDirection::Out) {
          auto *assignment = actual->as_if<AssignmentExpression>();
          if (!assignment || !assignment->isLValueArg() || assignment->op ||
              assignment->timingControl)
            throw std::runtime_error("unsupported output port connection");
          connection.target = p.expressions.add(&assignment->left());
          connection.value = p.expressions.add(&assignment->right());
        } else {
          connection.value = p.expressions.add(actual);
          if (!actual && port.direction == ArgumentDirection::In)
            throw std::runtime_error("unconnected nested input ports are not supported yet");
        }
      }
      r.ports.push_back(connection);
    }
    break;
  }
  case SymbolKind::Definition:
    break;
  case SymbolKind::ClockingBlock: {
    // Empty clocking blocks supply assertion context only. Clocking variables
    // and their sampling / driving skews require separate lowering support.
    auto &block = s.as<ClockingBlockSymbol>();
    if (!block.members().empty())
      throw std::runtime_error("clocking block members are not supported yet");
    break;
  }
  case SymbolKind::GenerateBlock: {
    auto &b = s.as<GenerateBlockSymbol>();
    r.inactive = b.isUninstantiated;
    if (!r.inactive) {
      if (auto *index = b.getArrayIndex()) {
        // VIR flattens the GenerateBlockArray container. Its iteration is
        // one scope segment, indexed by the genvar value (not its ordinal).
        auto &array = b.getParentScope()->asSymbol().as<GenerateBlockArraySymbol>();
        r.name = text(array.getExternalName() + "[" +
                      index->toString(LiteralBase::Decimal, false) + "]");
      } else {
        r.name = text(b.getExternalName());
      }
      p.members(b, r.members);
    }
    break;
  }
  case SymbolKind::GenerateBlockArray:
    for (auto *entry : s.as<GenerateBlockArraySymbol>().entries)
      r.members.push_back(p.symbols.add(entry));
    break;
  case SymbolKind::InstanceArray:
    for (auto *entry : s.as<InstanceArraySymbol>().elements)
      r.members.push_back(p.symbols.add(entry));
    break;
  case SymbolKind::StatementBlock:
    p.members(s.as<StatementBlockSymbol>(), r.members);
    break;
  case SymbolKind::Iterator: {
    auto &iter = s.as<IteratorSymbol>();
    if (!iter.isLoopVariable)
      throw std::runtime_error("only foreach loop iterators are supported");
    r.ty = p.types.add(&iter.getType());
    break;
  }
  case SymbolKind::Variable:
  case SymbolKind::FormalArgument:
  case SymbolKind::LocalAssertionVar: {
    auto &v = s.as<VariableSymbol>();
    r.ty = p.types.add(&v.getType());
    r.initializer = p.expressions.add(v.getInitializer());
    r.automatic = v.lifetime == VariableLifetime::Automatic;
    r.is_const = v.flags.has(VariableFlags::Const);
    if (s.kind == SymbolKind::FormalArgument) {
      auto &f = s.as<FormalArgumentSymbol>();
      r.direction = tag(f.direction);
      r.initializer = p.expressions.add(f.getDefaultValue());
    }
    if (v.flags.has(VariableFlags::CheckerFreeVariable |
                    VariableFlags::RefStatic))
      throw std::runtime_error("unsupported variable flags");
    break;
  }
  case SymbolKind::Net: {
    auto &n = s.as<NetSymbol>();
    r.ty = p.types.add(&n.getType());
    r.net_kind = text(n.netType.name);
    r.initializer = p.expressions.add(n.getInitializer());
    r.timing = p.timings.add(n.getDelay());
    auto strength = n.getDriveStrength();
    if (n.getChargeStrength() || strength.first || strength.second)
      throw std::runtime_error("explicit net strength is not supported yet");
    break;
  }
  case SymbolKind::Parameter: {
    auto &v = s.as<ParameterSymbol>();
    r.ty = p.types.add(&v.getType());
    r.constant = p.value(v.getValue());
    r.is_local = v.isLocalParam();
    break;
  }
  case SymbolKind::EnumValue: {
    auto &v = s.as<EnumValueSymbol>();
    r.ty = p.types.add(&v.getType());
    r.constant = p.value(v.getValue());
    break;
  }
  case SymbolKind::Subroutine: {
    auto &f = s.as<SubroutineSymbol>();
    if (f.subroutineKind != SubroutineKind::Function ||
        f.flags != MethodFlags::None)
      throw std::runtime_error("only ordinary user functions are supported");
    r.ty = p.types.add(&f.getReturnType());
    r.body = p.statements.add(&f.getBody());
    r.automatic = f.defaultLifetime == VariableLifetime::Automatic;
    r.return_variable = p.symbols.add(f.returnValVar);
    p.members(f, r.members);
    for (auto *arg : f.getArguments())
      r.arguments.push_back(p.symbols.add(arg));
    break;
  }
  case SymbolKind::Port: {
    auto &port = s.as<PortSymbol>();
    r.direction = tag(port.direction);
    r.body = p.symbols.add(port.internalSymbol);
    if (!port.internalSymbol || port.hasInitializer())
      throw std::runtime_error(
          "composite or defaulted ports are not supported yet");
    break;
  }
  case SymbolKind::ProceduralBlock: {
    auto &b = s.as<ProceduralBlockSymbol>();
    p.bindImplicit(b);
    r.body = p.statements.add(&b.getBody());
    r.direction = tag(b.procedureKind);
    r.assertion = b.isFromAssertion;
    for (auto *block : b.getBlocks())
      r.members.push_back(p.symbols.add(block));
    break;
  }
  case SymbolKind::ContinuousAssign: {
    auto &d = s.as<ContinuousAssignSymbol>();
    r.initializer = p.expressions.add(&d.getAssignment());
    r.timing = p.timings.add(d.getDelay());
    auto strength = d.getDriveStrength();
    if (strength.first || strength.second)
      throw std::runtime_error("explicit driver strength is not supported yet");
    break;
  }
  default:
    break;
  }
  // Assertion defaults belong to the elaborated lexical scope, not to an
  // entry in the analysis manager (which may cache sibling instances).
  const Scope *scope = s.kind == SymbolKind::Instance
                           ? &s.as<InstanceSymbol>().body
                           : s.as_if<Scope>();
  if (scope && !r.inactive) {
    r.assertion_defaults.disable = p.expressions.add(p.compilation->getDefaultDisable(*scope));
    if (auto *clock = p.compilation->getDefaultClocking(*scope))
      r.assertion_defaults.clock = p.timings.add(&clock->as<ClockingBlockSymbol>().getEvent());
  }
  return r;
}

static void checkInsideItem(const Expression &item) {
  if (item.kind != ExpressionKind::ValueRange && !item.type->isIntegral())
    throw std::runtime_error("inside requires integral set members; array expansion is not supported");
}

AstExpr SlangSession::expression(uint32_t id) {
  auto &p = *impl;
  auto &e = p.expressions.get(id);
  AstExpr r{};
  r.kind = tag(e.kind);
  r.source = p.source(e.sourceRange);
  r.ty = p.types.add(e.type);
  auto expr = [&](const Expression &value) {
    return p.expressions.add(&value);
  };
  switch (e.kind) {
  case ExpressionKind::IntegerLiteral:
  case ExpressionKind::UnbasedUnsizedIntegerLiteral:
  case ExpressionKind::StringLiteral: {
    ASTContext ast(p.compilation->getRoot(), LookupLocation::max);
    EvalContext context(ast);
    r.constant = p.value(e.eval(context));
    break;
  }
  case ExpressionKind::NamedValue:
    r.symbol = p.symbols.add(&e.as<NamedValueExpression>().symbol);
    break;
  case ExpressionKind::HierarchicalValue:
    r.kind = "NamedValue";
    r.symbol = p.symbols.add(&e.as<HierarchicalValueExpression>().symbol);
    break;
  case ExpressionKind::UnaryOp: {
    auto &n = e.as<UnaryExpression>();
    r.op = tag(n.op);
    r.a = expr(n.operand());
    break;
  }
  case ExpressionKind::BinaryOp: {
    auto &n = e.as<BinaryExpression>();
    r.op = tag(n.op);
    r.a = expr(n.left());
    r.b = expr(n.right());
    break;
  }
  case ExpressionKind::Inside: {
    auto &n = e.as<InsideExpression>();
    if (!n.left().type->isIntegral())
      throw std::runtime_error("inside requires an integral subject");
    r.a = expr(n.left());
    for (auto *item : n.rangeList()) {
      checkInsideItem(*item);
      r.args.push_back(expr(*item));
    }
    break;
  }
  case ExpressionKind::ValueRange: {
    auto &n = e.as<ValueRangeExpression>();
    if (n.rangeKind != ValueRangeKind::Simple)
      throw std::runtime_error("inside tolerance ranges are not supported");
    auto bound = [&](const Expression &operand) -> uint32_t {
      if (operand.unwrapImplicitConversions().kind == ExpressionKind::UnboundedLiteral)
        return 0;
      if (!operand.type->isIntegral())
        throw std::runtime_error("inside requires integral range bounds");
      return expr(operand);
    };
    r.a = bound(n.left());
    r.b = bound(n.right());
    break;
  }
  case ExpressionKind::ConditionalOp: {
    auto &n = e.as<ConditionalExpression>();
    if (n.conditions.size() != 1 || n.conditions[0].pattern)
      throw std::runtime_error("conditional patterns are not supported");
    r.a = expr(*n.conditions[0].expr);
    r.b = expr(n.left());
    r.c = expr(n.right());
    break;
  }
  case ExpressionKind::ElementSelect: {
    auto &n = e.as<ElementSelectExpression>();
    r.a = expr(n.value());
    r.b = expr(n.selector());
    break;
  }
  case ExpressionKind::MemberAccess: {
    auto &n = e.as<MemberAccessExpression>();
    if (!isRecord(*n.value().type) || n.member.kind != SymbolKind::Field)
      throw std::runtime_error("member access requires a supported struct or union field");
    r.a = expr(n.value());
    r.field_index = n.member.as<FieldSymbol>().fieldIndex;
    break;
  }
  case ExpressionKind::SimpleAssignmentPattern:
  case ExpressionKind::StructuredAssignmentPattern:
  case ExpressionKind::ReplicatedAssignmentPattern: {
    auto kind = e.type->getCanonicalType().kind;
    if ((kind != SymbolKind::PackedStructType && kind != SymbolKind::UnpackedStructType &&
         kind != SymbolKind::PackedArrayType && kind != SymbolKind::FixedSizeUnpackedArrayType) ||
        (e.kind == ExpressionKind::SimpleAssignmentPattern &&
         e.as<SimpleAssignmentPatternExpression>().isLValue))
      throw std::runtime_error("assignment pattern requires a struct or fixed-size array rvalue");
    // Slang expands keys and defaults in declaration order and inserts assignment conversions.
    r.kind = "AssignmentPattern";
    auto elements = static_cast<const AssignmentPatternExpressionBase &>(e).elements();
    int32_t repeats = 1;
    if (e.kind == ExpressionKind::ReplicatedAssignmentPattern) {
      ASTContext ast(p.compilation->getRoot(), LookupLocation::max);
      repeats = ast.evalInteger(e.as<ReplicatedAssignmentPatternExpression>().count()).value_or(0);
      if (repeats <= 0 || elements.empty() || elements.size() > 65536 / size_t(repeats))
        throw std::runtime_error("replicated assignment pattern exceeds expansion limit");
    }
    for (int32_t i = 0; i < repeats; ++i)
      for (auto *element : elements)
        r.args.push_back(expr(*element));
    break;
  }
  case ExpressionKind::RangeSelect: {
    auto &n = e.as<RangeSelectExpression>();
    r.a = expr(n.value());
    r.b = expr(n.left());
    r.c = expr(n.right());
    r.op = tag(n.getSelectionKind());
    break;
  }
  case ExpressionKind::Concatenation:
    for (auto *n : e.as<ConcatenationExpression>().operands())
      r.args.push_back(expr(*n));
    break;
  case ExpressionKind::Replication: {
    auto &n = e.as<ReplicationExpression>();
    r.a = expr(n.count());
    r.b = expr(n.concat());
    break;
  }
  case ExpressionKind::Streaming: {
    auto &stream = e.as<StreamingConcatenationExpression>();
    if (!stream.isFixedSize())
      throw std::runtime_error("dynamic streaming size is not supported yet");
    r.slice_size = stream.getSliceSize();
    for (auto &item : stream.streams()) {
      AstStream part{};
      part.operand = expr(*item.operand);
      if (item.withExpr) {
        if (item.withExpr->kind == ExpressionKind::ElementSelect) {
          part.selection = "Index";
          part.left =
              expr(item.withExpr->as<ElementSelectExpression>().selector());
        } else if (item.withExpr->kind == ExpressionKind::RangeSelect) {
          auto &select = item.withExpr->as<RangeSelectExpression>();
          part.selection = tag(select.getSelectionKind());
          part.left = expr(select.left());
          part.right = expr(select.right());
        } else
          throw std::runtime_error("unsupported stream selector");
      }
      r.streams.push_back(std::move(part));
    }
    break;
  }
  case ExpressionKind::Conversion: {
    auto &n = e.as<ConversionExpression>();
    r.a = expr(n.operand());
    r.op = tag(n.conversionKind);
    r.flag = n.isConstCast;
    break;
  }
  case ExpressionKind::Assignment: {
    auto &n = e.as<AssignmentExpression>();
    if (n.isLValueArg())
      throw std::runtime_error(
          "output/ref argument assignments are not supported yet");
    r.a = expr(n.left());
    r.b = expr(n.right());
    r.flag = n.isNonBlocking();
    r.timing = p.timings.add(n.timingControl);
    // The bound RHS already contains the operator, the lvalue read and all casts.
    if (n.op)
      r.op = tag(*n.op);
    break;
  }
  case ExpressionKind::Call: {
    auto &n = e.as<CallExpression>();
    if (n.thisClass() || n.hasOutputArgs())
      throw std::runtime_error(
          "method calls and writable actuals are not supported yet");
    r.op = text(n.getSubroutineName());
    r.flag = n.isSystemCall();
    if (integralEnumMethod(n)) {
      auto name = n.getSubroutineName();
      if (name == "first" || name == "last" || name == "num") {
        // These query the bound type, not the value of the receiver.
        ASTContext ast(p.compilation->getRoot(), LookupLocation::max);
        EvalContext context(ast);
        r.constant = p.value(e.eval(context));
        break;
      }
      if (name == "next" || name == "prev") {
        auto &type = n.arguments().front()->type->getCanonicalType().as<EnumType>();
        r.kind = "EnumStep";
        r.a = expr(*n.arguments().front());
        if (n.arguments().size() == 2)
          r.b = expr(*n.arguments()[1]);
        for (auto &member : type.values()) {
          // Slang's constant next/prev uses logical equality for membership;
          // do not give X/Z enumerands a different runtime interpretation.
          if (member.getValue().integer().hasUnknown())
            throw std::runtime_error("enum next/prev with X/Z enumerands is unsupported");
          r.args.push_back(p.value(member.getValue()));
        }
        r.c = p.value(type.getDefaultValue());
        break;
      }
    }
    if (n.isSystemCall() && (r.op == "$low" || r.op == "$high" ||
                             r.op == "$bits" || r.op == "$size")) {
      ASTContext ast(p.compilation->getRoot(), LookupLocation::max);
      EvalContext context(ast);
      r.constant = p.value(e.eval(context));
      break;
    }
    if (!n.isSystemCall() && e.getConstant() && e.getConstant()->isInteger()) {
      r.constant = p.value(*e.getConstant());
      break;
    }
    if (!n.isSystemCall())
      r.symbol =
          p.symbols.add(std::get<const SubroutineSymbol *>(n.subroutine));
    for (auto *arg : n.arguments())
      r.args.push_back(expr(*arg));
    if (n.isSystemCall()) {
      auto &call = std::get<CallExpression::SystemCallInfo>(n.subroutine);
      r.symbol = p.symbols.add(&call.scope->asSymbol());
      if (r.op == "$time") {
        auto scale = call.scope->getTimeScale().value_or(TimeScale{});
        r.time_unit =
            int8_t(-3 * int(scale.base.unit) +
                   (scale.base.magnitude == TimeScaleMagnitude::Hundred ? 2
                    : scale.base.magnitude == TimeScaleMagnitude::Ten   ? 1
                                                                        : 0));
      }
    }
    break;
  }
  case ExpressionKind::EmptyArgument:
    break;
  case ExpressionKind::ClockingEvent:
    r.timing = p.timings.add(&e.as<ClockingEventExpression>().timingControl);
    break;
  default:
    break;
  }
  return r;
}

AstStatement SlangSession::statement(uint32_t id) {
  auto &p = *impl;
  auto &s = p.statements.get(id);
  AstStatement r{};
  r.kind = tag(s.kind);
  r.source = p.source(s.sourceRange);
  switch (s.kind) {
  case StatementKind::Empty:
  case StatementKind::Break:
  case StatementKind::Continue:
    break;
  case StatementKind::List:
    for (auto *child : s.as<StatementList>().list)
      r.items.push_back(p.statements.add(child));
    break;
  case StatementKind::Block: {
    auto &b = s.as<BlockStatement>();
    r.op = tag(b.blockKind);
    r.symbol = p.symbols.add(b.blockSymbol);
    r.body = p.statements.add(&b.body);
    break;
  }
  case StatementKind::ForLoop: {
    auto &loop = s.as<ForLoopStatement>();
    // Header declarations are already VariableDecl statements in Slang's
    // enclosing block. Only expression initializers belong to the loop itself.
    for (auto *init : loop.initializers)
      r.items.push_back(p.expressions.add(init));
    r.expr = p.expressions.add(loop.stopExpr);
    for (auto *step : loop.steps)
      r.steps.push_back(p.expressions.add(step));
    r.body = p.statements.add(&loop.body);
    break;
  }
  case StatementKind::ForeachLoop: {
    auto &loop = s.as<ForeachLoopStatement>();
    // Only a plain named object: specializing its bounds must never drop
    // the evaluation of a selector or function call with side effects.
    if (loop.arrayRef.kind != ExpressionKind::NamedValue ||
        loop.loopDims.size() != 1 || !loop.loopDims.front().range ||
        !loop.loopDims.front().loopVar)
      throw std::runtime_error("foreach requires one fixed dimension of a named array");
    auto &dim = loop.loopDims.front();
    const int64_t left = dim.range->left, right = dim.range->right;
    const int64_t step = left <= right ? 1 : -1;
    if ((right - left) * step >= 4096)
      throw std::runtime_error("procedural foreach exceeds 4096 iterations");
    for (int64_t index = left; index != right + step; index += step)
      r.loop_values.push_back(p.value(SVInt(32, uint64_t(index), true)));
    r.symbol = p.symbols.add(dim.loopVar);
    r.body = p.statements.add(&loop.body);
    break;
  }
  case StatementKind::VariableDeclaration:
    r.symbol = p.symbols.add(&s.as<VariableDeclStatement>().symbol);
    break;
  case StatementKind::ExpressionStatement:
    r.expr = p.expressions.add(&s.as<ExpressionStatement>().expr);
    break;
  case StatementKind::Return:
    r.expr = p.expressions.add(s.as<ReturnStatement>().expr);
    break;
  case StatementKind::Conditional: {
    auto &c = s.as<ConditionalStatement>();
    if (c.conditions.size() != 1 || c.conditions[0].pattern)
      throw std::runtime_error("conditional patterns are not supported");
    r.expr = p.expressions.add(c.conditions[0].expr);
    r.body = p.statements.add(&c.ifTrue);
    r.other = p.statements.add(c.ifFalse);
    r.check = tag(c.check);
    break;
  }
  case StatementKind::Case: {
    auto &c = s.as<CaseStatement>();
    if (c.condition == CaseStatementCondition::Inside && !c.expr.type->isIntegral())
      throw std::runtime_error("case inside requires an integral subject");
    r.expr = p.expressions.add(&c.expr);
    r.op = tag(c.condition);
    r.check = tag(c.check);
    r.other = p.statements.add(c.defaultCase);
    for (auto &item : c.items) {
      AstCaseItem i{};
      i.body = p.statements.add(item.stmt);
      for (auto *match : item.expressions) {
        if (c.condition == CaseStatementCondition::Inside)
          checkInsideItem(*match);
        i.matches.push_back(p.expressions.add(match));
      }
      r.cases.push_back(std::move(i));
    }
    break;
  }
  case StatementKind::Timed: {
    auto &t = s.as<TimedStatement>();
    r.body = p.statements.add(&t.stmt);
    r.timing = p.timings.add(&t.timing);
    break;
  }
  case StatementKind::ImmediateAssertion: {
    auto &a = s.as<ImmediateAssertionStatement>();
    r.op = tag(a.assertionKind);
    r.expr = p.expressions.add(&a.cond);
    r.body = p.statements.add(a.ifTrue);
    r.other = p.statements.add(a.ifFalse);
    r.deferred = a.isDeferred;
    r.final_deferred = a.isFinal;
    break;
  }
  case StatementKind::ConcurrentAssertion: {
    auto &a = s.as<ConcurrentAssertionStatement>();
    auto label = s.syntax && s.syntax->label ? s.syntax->label->name.valueText() : std::string_view{};
    r.assertion_label = text(label);
    ObserverEffects effects;
    a.propertySpec.visit(effects);
    r.requires_capture = effects.requiresCapture;
    r.readonly_observer = effects.readOnly && effects.diagnosticOnly(a.ifTrue) &&
                          effects.diagnosticOnly(a.ifFalse);
    r.omit_observer = r.readonly_observer && p.functions.unselected(a.assertionKind, label);
    if (auto it = p.assertionClocks.find(&a); it != p.assertionClocks.end())
      r.leading_clock = p.timings.add(it->second);
    r.op = tag(a.assertionKind);
    r.temporal = p.temporals.add(&a.propertySpec);
    r.body = p.statements.add(a.ifTrue);
    r.other = p.statements.add(a.ifFalse);
    break;
  }
  default:
    break;
  }
  return r;
}

AstTiming SlangSession::timing(uint32_t id) {
  auto &p = *impl;
  auto &t = p.timings.get(id);
  AstTiming r{};
  r.kind = tag(t.kind);
  r.source = p.source(t.sourceRange);
  switch (t.kind) {
  case TimingControlKind::SignalEvent: {
    auto &e = t.as<SignalEventControl>();
    r.edge = tag(e.edge);
    r.a = p.expressions.add(&e.expr);
    r.b = p.expressions.add(e.iffCondition);
    break;
  }
  case TimingControlKind::EventList:
    for (auto *e : t.as<EventListControl>().events)
      r.items.push_back(p.timings.add(e));
    break;
  case TimingControlKind::ImplicitEvent:
    if (auto it = p.implicitSensitivity.find(&t); it != p.implicitSensitivity.end()) {
      r.sensitivity_known = true;
      for (auto *signal : it->second)
        r.items.push_back(p.symbols.add(signal));
    }
    break;
  default:
    break;
  }
  return r;
}
static AstRange range(const SequenceRange &value) {
  return AstRange{true, value.min, value.max.value_or(0),
                  !value.max.has_value()};
}
AstTemporal SlangSession::temporal(uint32_t id) {
  auto &p = *impl;
  auto &t = p.temporals.get(id);
  AstTemporal r{};
  r.kind = tag(t.kind);
  if (t.syntax)
    r.source = p.source(t.syntax->sourceRange());
  switch (t.kind) {
  case AssertionExprKind::Simple: {
    auto &a = t.as<SimpleAssertionExpr>();
    // isNullExpr denotes a constant-false sequence, not a missing expression.
    // Preserve its ordinary expression and repetition just like any predicate.
    if (a.expr.bad()) {
      r.kind = "invalid bound assertion operand";
      break;
    }
    if (a.expr.kind == ExpressionKind::AssertionInstance) {
      const auto &inst = a.expr.as<AssertionInstanceExpression>();
      if (inst.isRecursiveProperty) {
        r.kind = "recursive property instance";
        break;
      }
      if (std::any_of(inst.arguments.begin(), inst.arguments.end(),
                      [](const auto &arg) { return std::get<0>(arg)->isLocalVar(); })) {
        r.kind = "assertion instance with local state";
        break;
      }
      for (const auto *lv : inst.localVars)
        r.local_vars.push_back(p.symbols.add(lv));
      // Includes temporal actuals bound to a formal assertion port.
      r.kind = a.expr.type->isSequenceType() ? "BoundSequence" : "BoundProperty";
      r.a = p.temporals.add(&inst.body);
    } else {
      r.expr = p.expressions.add(&a.expr);
    }
    if (a.repetition) {
      r.range = range(a.repetition->range);
      switch (a.repetition->kind) {
      case SequenceRepetition::Consecutive:
        r.repetition = "Consecutive";
        break;
      case SequenceRepetition::Nonconsecutive:
        r.repetition = "NonConsecutive";
        break;
      case SequenceRepetition::GoTo:
        r.repetition = "GoTo";
        break;
      }
    }
    break;
  }
  case AssertionExprKind::SequenceConcat:
    for (auto &e : t.as<SequenceConcatExpr>().elements)
      r.elements.push_back(
          AstSequenceElement{range(e.delay), p.temporals.add(e.sequence)});
    break;
  case AssertionExprKind::SequenceWithMatch: {
    auto &a = t.as<SequenceWithMatchExpr>();
    r.a = p.temporals.add(&a.expr);
    if (a.repetition) {
      r.range = range(a.repetition->range);
      switch (a.repetition->kind) {
      case SequenceRepetition::Consecutive:
        r.repetition = "Consecutive";
        break;
      case SequenceRepetition::Nonconsecutive:
        r.repetition = "NonConsecutive";
        break;
      case SequenceRepetition::GoTo:
        r.repetition = "GoTo";
        break;
      }
    }
    for (const auto *item : a.matchItems)
      r.match_items.push_back(p.expressions.add(item));
    break;
  }
  case AssertionExprKind::Unary: {
    auto &a = t.as<UnaryAssertionExpr>();
    r.op = tag(a.op);
    r.a = p.temporals.add(&a.expr);
    if (a.range)
      r.range = range(*a.range);
    break;
  }
  case AssertionExprKind::Binary: {
    auto &a = t.as<BinaryAssertionExpr>();
    r.op = tag(a.op);
    r.a = p.temporals.add(&a.left);
    r.b = p.temporals.add(&a.right);
    break;
  }
  case AssertionExprKind::Clocking: {
    auto &a = t.as<ClockingAssertionExpr>();
    r.a = p.temporals.add(&a.expr);
    r.timing = p.timings.add(&a.clocking);
    break;
  }
  case AssertionExprKind::DisableIff: {
    auto &a = t.as<DisableIffAssertionExpr>();
    r.a = p.temporals.add(&a.expr);
    r.expr = p.expressions.add(&a.condition);
    break;
  }
  case AssertionExprKind::StrongWeak: {
    auto &a = t.as<StrongWeakAssertionExpr>();
    r.a = p.temporals.add(&a.expr);
    r.op = a.strength == StrongWeakAssertionExpr::Strong ? "Strong" : "Weak";
    break;
  }
  default:
    break;
  }
  return r;
}
} // namespace vigil::frontend
