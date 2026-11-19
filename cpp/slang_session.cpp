#include "slang_session.h"
#include "slang_model.h"
#include "slang/analysis/AnalysisManager.h"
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
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/driver/Driver.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/util/VersionInfo.h"
#include "vigil/src/ffi.rs.h"
#include <algorithm>
#include <deque>
#include <stdexcept>
#include <unordered_map>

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
  std::unordered_map<const T *, uint32_t> ids;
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

// Lookup resolves a hoisted enumerator to its original declaration. Use that
// same handle when walking declarations; other transparent members are not
// necessarily constants (e.g. an inherited class member).
static const Symbol &enumDeclaration(const Symbol &member) {
  if (auto *alias = member.as_if<TransparentMemberSymbol>();
      alias && alias->wrapped.kind == SymbolKind::EnumValue)
    return alias->wrapped;
  return member;
}

struct SlangSession::Impl {
  rust::Vec<rust::String> diagnostics;
  driver::Driver driver;
  std::optional<ParsedModel> model;
  std::optional<ParsedModel> startup;
  std::unique_ptr<Compilation> compilation;
  std::unique_ptr<analysis::AnalysisManager> analysis;
  std::unordered_map<const ConcurrentAssertionStatement *,
                     const TimingControl *>
      assertionClocks;
  std::unordered_map<const ConcurrentAssertionStatement *, const Expression *>
      assertionDisables;
  bool ok = false;
  Handles<Symbol> symbols;
  Handles<Type> types;
  Handles<Expression> expressions;
  Handles<Statement> statements;
  Handles<TimingControl> timings;
  Handles<AssertionExpr> temporals;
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
    for (auto &member : scope.members())
      output.push_back(symbols.add(&enumDeclaration(member)));
  }
};

SlangSession::SlangSession(const CompileRequest &request)
    : SlangSession(request, "", "") {}

SlangSession::SlangSession(const CompileRequest &request, rust::Str modelSource,
                          rust::Str modelPath)
    : SlangSession(request, modelSource, modelPath, "") {}

SlangSession::SlangSession(const CompileRequest &request, rust::Str modelSource,
                          rust::Str modelPath, rust::Str startupSource)
    : impl(std::make_unique<Impl>()) {
  auto &driver = impl->driver;
  driver.addStandardArgs();
  driver.setTerminalColorsEnabled(false);
  driver.diagEngine.clearClients();
  driver.diagEngine.addClient(
      std::make_shared<CapturedDiagnostics>(impl->diagnostics));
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
    impl->diagnostics.push_back("Slang rejected the compile request.");
    return;
  }
  bool parsed = driver.parseAllSources();
  impl->compilation = driver.createCompilation();
  if (!impl->compilation) {
    impl->diagnostics.push_back("Slang did not create a compilation.");
    return;
  }
  // Bind before diagnostics are cached and before analysis freezes the AST.
  if (parsed && !startupSource.empty()) {
    impl->startup = parseModel(
        *impl->compilation, driver.sourceManager,
        std::string_view(startupSource.data(), startupSource.size()),
        "case-startup.sva");
    driver.diagEngine.issue(impl->startup->syntax->diagnostics());
  }
  if (parsed && !modelPath.empty()) {
    impl->model = parseModel(
        *impl->compilation, driver.sourceManager,
        std::string_view(modelSource.data(), modelSource.size()),
        std::string_view(modelPath.data(), modelPath.size()));
    driver.diagEngine.issue(impl->model->syntax->diagnostics());
  }
  driver.reportCompilation(*impl->compilation, true);
  if (parsed && driver.diagEngine.getNumErrors() == 0)
    impl->analysis = driver.runAnalysis(*impl->compilation);
  impl->ok = parsed && driver.diagEngine.getNumErrors() == 0;
}
SlangSession::~SlangSession() = default;
std::unique_ptr<SlangSession> open_session(const CompileRequest &request) {
  return std::make_unique<SlangSession>(request);
}
std::unique_ptr<SlangSession> open_model_session(const CompileRequest &request,
                                               rust::Str source, rust::Str path) {
  if (path.empty())
    throw std::runtime_error("model source name cannot be empty");
  return std::make_unique<SlangSession>(request, source, path);
}

AstModel SlangSession::model() {
  return model_info(false);
}
AstModel SlangSession::startup() {
  return model_info(true);
}
std::unique_ptr<SlangSession>
open_startup_session(const CompileRequest &request, rust::Str source,
                     rust::Str path, rust::Str startup) {
  return std::make_unique<SlangSession>(request, source, path, startup);
}
AstModel SlangSession::model_info(bool startup) {
  const auto &selected = startup ? impl->startup : impl->model;
  if (!impl->ok || !selected)
    throw std::runtime_error("no valid abstraction model in this session");
  const auto &model = *selected;
  AstModel result{};
  for (auto *fn : model.functions)
    result.functions.push_back(impl->symbols.add(fn));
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
  result.prefix = text(model.prefix);
  result.cycle = text(model.cycle);
  result.recurrent = text(model.recurrent);
  result.scope = impl->symbols.add(model.scope);
  for (const auto &entry : model.entries) {
    AstModelEntry item{};
    item.region = text(entry.region);
    item.on = text(entry.on);
    item.name = text(entry.name);
    item.from = text(entry.from);
    item.to = text(entry.to);
    item.transitions = text(entry.transitions);
    item.role = text(entry.role);
    item.initial = entry.initial;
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
rust::Vec<uint32_t> SlangSession::roots() {
  if (!impl->ok)
    throw std::runtime_error("cannot lower an invalid Slang compilation");
  rust::Vec<uint32_t> roots;
  // Unit-level storage and default assertion contexts cannot be silently
  // dropped.
  for (auto *unit : impl->compilation->getRoot().compilationUnits) {
    for (auto &entry : unit->members()) {
      auto &member = enumDeclaration(entry);
      if (member.kind == SymbolKind::Package ||
          member.kind == SymbolKind::EnumValue ||
          (member.kind == SymbolKind::TypeAlias &&
           (member.as<TypeAliasType>().targetType.getType().isEnum() ||
            member.as<TypeAliasType>().targetType.getType().getCanonicalType().kind ==
                SymbolKind::PackedStructType))) {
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
  if (t.kind == SymbolKind::PackedStructType) {
    for (auto &f : t.as<PackedStructType>().membersOfType<FieldSymbol>()) {
      AstPackedField field{};
      field.name = text(f.name);
      field.offset = uint32_t(f.bitOffset); // bounded by the packed type's bit width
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
    for (uint32_t base = 0; base < r.width; base += 64) {
      uint64_t value = 0, x = 0, z = 0;
      for (uint32_t bit = 0; bit < 64 && base + bit < r.width; bit++) {
        auto digit = integer[int32_t(base + bit)];
        // logic_t::operator== implements SV equality (X == X is X).
        // Inspect exact encodings here, not the language-level operator.
        if (exactlyEqual(digit, logic_t::x))
          x |= uint64_t(1) << bit;
        else if (exactlyEqual(digit, logic_t::z))
          z |= uint64_t(1) << bit;
        else if (bool(digit))
          value |= uint64_t(1) << bit;
      }
      r.value.push_back(value);
      r.x.push_back(x);
      r.z.push_back(z);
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
        if (auto *scope = assertion->containingSymbol->getParentScope())
          p.assertionDisables[*statement] = p.compilation->getDefaultDisable(*scope);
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
    if (!r.inactive)
      p.members(b, r.members);
    break;
  }
  case SymbolKind::GenerateBlockArray:
    for (auto *entry : s.as<GenerateBlockArraySymbol>().entries)
      r.members.push_back(p.symbols.add(entry));
    break;
  case SymbolKind::StatementBlock:
    p.members(s.as<StatementBlockSymbol>(), r.members);
    break;
  case SymbolKind::Variable:
  case SymbolKind::FormalArgument: {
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
  return r;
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
    if (n.value().type->getCanonicalType().kind != SymbolKind::PackedStructType ||
        n.member.kind != SymbolKind::Field)
      throw std::runtime_error("member access requires a packed struct field");
    r.a = expr(n.value());
    r.field_index = n.member.as<FieldSymbol>().fieldIndex;
    break;
  }
  case ExpressionKind::SimpleAssignmentPattern:
  case ExpressionKind::StructuredAssignmentPattern: {
    if (e.type->getCanonicalType().kind != SymbolKind::PackedStructType ||
        (e.kind == ExpressionKind::SimpleAssignmentPattern &&
         e.as<SimpleAssignmentPatternExpression>().isLValue))
      throw std::runtime_error("only packed struct rvalue assignment patterns are supported");
    // Slang has expanded keys / defaults, ordered the elements by field, and
    // inserted the assignment conversions. Its integral evaluator concatenates them.
    r.kind = "PackedPattern";
    auto elements = e.kind == ExpressionKind::SimpleAssignmentPattern
                        ? e.as<SimpleAssignmentPatternExpression>().elements()
                        : e.as<StructuredAssignmentPatternExpression>().elements();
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
    if (n.op) {
      // Slang binds compound RHS as lhs-reference OP rhs, including casts.
      // Collapse only the same-type direct form; never discard conversions.
      if (n.right().kind != ExpressionKind::BinaryOp)
        throw std::runtime_error(
            "compound assignment with result conversion is not supported yet");
      auto &binary = n.right().as<BinaryExpression>();
      if (binary.op != *n.op ||
          binary.left().kind != ExpressionKind::LValueReference ||
          !binary.type->isEquivalent(*n.left().type) ||
          !binary.left().type->isEquivalent(*n.left().type) ||
          !binary.right().type->isEquivalent(*n.left().type))
        throw std::runtime_error(
            "compound assignment with promoted operands is not supported yet");
      r.op = tag(*n.op);
      r.b = expr(binary.right());
    }
    break;
  }
  case ExpressionKind::Call: {
    auto &n = e.as<CallExpression>();
    if (n.thisClass() || n.hasOutputArgs())
      throw std::runtime_error(
          "method calls and writable actuals are not supported yet");
    r.op = text(n.getSubroutineName());
    r.flag = n.isSystemCall();
    if (n.isSystemCall() && (r.op == "$low" || r.op == "$high" ||
                             r.op == "$bits" || r.op == "$size")) {
      ASTContext ast(p.compilation->getRoot(), LookupLocation::max);
      EvalContext context(ast);
      r.constant = p.value(e.eval(context));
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
    r.expr = p.expressions.add(&c.expr);
    r.op = tag(c.condition);
    r.check = tag(c.check);
    r.other = p.statements.add(c.defaultCase);
    for (auto &item : c.items) {
      AstCaseItem i{};
      i.body = p.statements.add(item.stmt);
      for (auto *match : item.expressions)
        i.matches.push_back(p.expressions.add(match));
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
    if (auto it = p.assertionClocks.find(&a); it != p.assertionClocks.end())
      r.leading_clock = p.timings.add(it->second);
    if (auto it = p.assertionDisables.find(&a); it != p.assertionDisables.end())
      r.default_disable = p.expressions.add(it->second);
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
      if (!inst.localVars.empty() ||
          std::any_of(inst.arguments.begin(), inst.arguments.end(),
                      [](const auto &arg) { return std::get<0>(arg)->isLocalVar(); })) {
        r.kind = "assertion instance with local state";
        break;
      }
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
