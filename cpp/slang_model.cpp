#include "slang_model.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/TypePrinter.h"
#include "slang/diagnostics/TextDiagnosticClient.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/syntax/AllSyntax.h"
#include <algorithm>
#include <map>
#include <stdexcept>
#include <set>

namespace vigil::frontend {
using namespace slang;
using namespace slang::ast;
using namespace slang::syntax;

bool integralEnumMethod(const CallExpression &call) {
  if (!call.isSystemCall() || call.arguments().empty() ||
      !call.arguments().front()->type->isEnum())
    return false;
  auto name = call.getSubroutineName();
  return name == "first" || name == "last" || name == "num" || name == "next" ||
         name == "prev";
}

namespace {
using Attributes = std::map<std::string, const AttributeSpecSyntax *>;

// Slang's default TypeArgFormatter carries mutable per-message state. Do not
// share it between tasks that happen to diagnose different candidates at once.
std::string renderDiagnostics(const SourceManager &sources,
                              std::span<const Diagnostic> diags) {
  DiagnosticEngine engine(sources);
  engine.setFormatter<const Type *>(std::make_shared<TypeArgFormatter>());
  auto client = std::make_shared<TextDiagnosticClient>();
  engine.addClient(client);
  for (const auto &diag : diags)
    engine.issue(diag);
  return client->getString();
}

struct BindingDiagnostics {
  Compilation &compilation;
  const SyntaxTree &syntax;

  void check(Compilation::DiagnosticCapture &capture,
             const std::string &subject, bool bad = false) const {
    // ASTContext and Scope send diagnostics directly to Compilation, even
    // for the detached helper scope. Do not finalize or cache RTL diagnostics.
    const auto &sources = syntax.sourceManager();
    const auto buffers = syntax.getSourceBufferIds();
    Diagnostics errors, other;
    for (auto &diag : capture.finish()) {
      const auto buffer = sources.getFullyExpandedLoc(diag.location).buffer();
      if (diag.isError() &&
          std::find(buffers.begin(), buffers.end(), buffer) != buffers.end())
        errors.push_back(std::move(diag));
      else
        other.push_back(std::move(diag));
    }
    // Keep warnings and any diagnostics from lazily elaborated RTL for the
    // normal compilation report, not this candidate binding error.
    compilation.addDiagnostics(other);
    if (!errors.empty())
      throw std::runtime_error(subject + " failed to bind:\n" +
                               renderDiagnostics(sources, errors));
    if (bad)
      throw std::runtime_error(subject + " failed to bind (invalid Slang AST)");
  }
};

struct BadAstVisitor
    : ASTVisitor<BadAstVisitor, VisitFlags::AllGood | VisitFlags::Bad> {
  bool bad = false;

  template <typename T> void handle(const T &node) {
    if constexpr (requires { node.bad(); })
      bad |= node.bad(); // For expressions this includes ErrorType.
    if (!bad)
      visitDefault(node);
  }
};

template <typename T> bool hasBadAst(const T &node) {
  BadAstVisitor visitor;
  node.visit(visitor);
  return visitor.bad;
}

std::string describeType(const Type &type) {
  if (!type.isIntegral())
    return "non-integral type '" + type.toString() + "'";
  return std::to_string(type.getBitWidth()) + "-bit " +
         (type.isSigned() ? "signed" : "unsigned") + " type '" +
         type.toString() + "'";
}

Attributes attributes(const MemberSyntax &member,
                      std::initializer_list<std::string_view> allowed) {
  Attributes result;
  for (auto *list : member.attributes) {
    for (auto *attr : list->specs) {
      std::string key(attr->name.valueText());
      if (std::find(allowed.begin(), allowed.end(), key) == allowed.end())
        throw std::runtime_error("unsupported model attribute: " + key);
      if (!result.emplace(key, attr).second)
        throw std::runtime_error("duplicate model attribute: " + key);
    }
  }
  return result;
}

std::string stringAttributeAllowEmpty(const Attributes &attrs, const char *name) {
  auto it = attrs.find(name);
  if (it == attrs.end() || !it->second->value ||
      it->second->value->expr->kind != SyntaxKind::StringLiteralExpression)
    throw std::runtime_error(std::string(name) + " requires a string literal");
  auto value = it->second->value->expr->as<LiteralExpressionSyntax>()
                   .literal.valueText();
  if (value.find('\0') != std::string_view::npos)
    throw std::runtime_error(std::string(name) + " contains an embedded NUL");
  return std::string(value);
}

std::string stringAttribute(const Attributes &attrs, const char *name) {
  auto value = stringAttributeAllowEmpty(attrs, name);
  if (value.empty())
    throw std::runtime_error(std::string(name) + " requires a nonempty name");
  return value;
}

bool flagAttribute(const Attributes &attrs, const char *name) {
  auto it = attrs.find(name);
  if (it == attrs.end())
    return false;
  if (!it->second->value)
    return true;
  const auto &expr = *it->second->value->expr;
  if (expr.kind == SyntaxKind::IntegerLiteralExpression) {
    auto value =
        expr.as<LiteralExpressionSyntax>().literal.intValue().as<int>();
    if (value && (*value == 0 || *value == 1))
      return *value == 1;
  }
  throw std::runtime_error(std::string(name) + " requires 0 or 1");
}

unsigned secondsAttribute(const Attributes &attrs, const char *name, unsigned fallback,
                          unsigned maxSeconds) {
  auto it = attrs.find(name);
  if (it == attrs.end())
    return fallback;
  auto *value = it->second->value;
  if (value && value->expr->kind == SyntaxKind::IntegerLiteralExpression) {
    auto seconds = value->expr->as<LiteralExpressionSyntax>().literal.intValue().as<unsigned>();
    if (seconds && *seconds >= 5 && *seconds <= maxSeconds)
      return *seconds;
  }
  throw std::runtime_error(std::string(name) + " requires an integer from 5 to " +
                           std::to_string(maxSeconds));
}

bool boundedStorage(const Type &type) {
  auto *leaf = &type.getCanonicalType();
  uint64_t count = 1;
  while (leaf->kind == SymbolKind::FixedSizeUnpackedArrayType) {
    const auto &array = leaf->as<FixedSizeUnpackedArrayType>();
    count *= array.range.fullWidth();
    if (count > 256)
      return false;
    leaf = &array.elementType.getCanonicalType();
  }
  return leaf->isIntegral() && count * leaf->getBitWidth() <= 4096;
}

bool updateOp(UnaryOperator op) {
  return op == UnaryOperator::Preincrement ||
         op == UnaryOperator::Predecrement ||
         op == UnaryOperator::Postincrement ||
         op == UnaryOperator::Postdecrement;
}

// Validate before lowering / constant folding, including unevaluated branches.
// Model helpers may mutate only private automatic storage. Bodies are checked
// even when a call or an enclosing branch can be constant folded.
struct StateExpressionVisitor
    : ASTVisitor<StateExpressionVisitor, VisitFlags::AllGood> {
  const std::set<const SubroutineSymbol *> &helpers;
  std::set<const SubroutineSymbol *> &active;
  const BindingDiagnostics &binding;
  const SubroutineSymbol *current = nullptr;
  // Only standalone local updates (including for headers) are statements.
  // Return expressions, tests, selectors and call arguments remain pure.
  std::set<const Expression *> mutationSites;

  StateExpressionVisitor(const std::set<const SubroutineSymbol *> &helpers,
                         std::set<const SubroutineSymbol *> &active,
                         const BindingDiagnostics &binding,
                         const SubroutineSymbol *current = nullptr)
      : helpers(helpers), active(active), binding(binding), current(current) {}

  bool owns(const Symbol *s) const {
    if (!current || !s ||
        (s->kind != SymbolKind::FormalArgument &&
         (s->kind != SymbolKind::Variable ||
          s->as<VariableSymbol>().lifetime != VariableLifetime::Automatic)))
      return false;
    for (auto *scope = s->getParentScope(); scope;
         scope = scope->asSymbol().getParentScope())
      if (scope == current)
        return true;
    return false;
  }

  void localDeclaration(const VariableSymbol &v) {
    if (!owns(&v))
      throw std::runtime_error("helper variables must be automatic locals");
    Compilation::DiagnosticCapture capture(binding.compilation);
    const auto *init = v.getInitializer();
    binding.check(capture, "model helper local " + std::string(v.name),
                  v.getType().isError() || (init && hasBadAst(*init)));
    if (init)
      init->visit(*this);
  }

  bool localTarget(const Expression &lhs) const {
    if (auto e = lhs.as_if<MemberAccessExpression>())
      return localTarget(e->value());
    if (auto e = lhs.as_if<ElementSelectExpression>())
      return localTarget(e->value());
    if (auto e = lhs.as_if<RangeSelectExpression>())
      return localTarget(e->value());
    return owns(lhs.getSymbolReference());
  }

  void function(const SubroutineSymbol &fn) {
    if (!helpers.contains(&fn))
      throw std::runtime_error(
          "state expressions may call only model helper functions");
    if (!active.insert(&fn).second || active.size() > 32)
      throw std::runtime_error("recursive or excessively nested model helper call");
    Compilation::DiagnosticCapture capture(binding.compilation);
    const auto &returnType = fn.getReturnType();
    bool bad = returnType.isError();
    bool validArgs = true;
    for (auto *arg : fn.getArguments()) {
      const auto &type = arg->getType();
      const auto *defaultValue = arg->getDefaultValue();
      bad |= type.isError() || (defaultValue && defaultValue->bad());
      validArgs &= arg->direction == ArgumentDirection::In &&
                   boundedStorage(type) && !defaultValue;
    }
    const auto &body = fn.getBody();
    binding.check(capture, "model helper " + std::string(fn.name),
                  bad || hasBadAst(body));
    if (fn.subroutineKind != SubroutineKind::Function ||
        fn.defaultLifetime != VariableLifetime::Automatic ||
        !boundedStorage(returnType))
      throw std::runtime_error("model helpers require automatic integral functions");
    if (!validArgs)
      throw std::runtime_error("model helpers require integral input arguments without defaults");
    StateExpressionVisitor visitor(helpers, active, binding, &fn);
    body.visit(visitor);
    active.erase(&fn);
  }

  template <typename T> void handle(const T &expr) {
    if constexpr (std::is_base_of_v<Statement, T>) {
      switch (expr.kind) {
      case StatementKind::List:
      case StatementKind::Block:
      case StatementKind::Empty:
      case StatementKind::VariableDeclaration:
      case StatementKind::ExpressionStatement:
      case StatementKind::ForLoop:
      case StatementKind::Return:
      case StatementKind::Conditional:
      case StatementKind::Case:
        break;
      default:
        throw std::runtime_error(
            "unsupported statement in a pure model helper");
      }
    }
    if constexpr (std::is_same_v<T, VariableDeclStatement>)
      localDeclaration(expr.symbol);
    if constexpr (std::is_same_v<T, ForLoopStatement>) {
      mutationSites.insert(expr.initializers.begin(), expr.initializers.end());
      mutationSites.insert(expr.steps.begin(), expr.steps.end());
      for (auto *v : expr.loopVars)
        localDeclaration(*v);
      if (!expr.stopExpr || expr.steps.empty())
        throw std::runtime_error("model helper requires a bounded for loop");
    }
    if constexpr (std::is_same_v<T, ExpressionStatement>) {
      mutationSites.insert(&expr.expr);
      if (expr.expr.kind != ExpressionKind::Assignment &&
          !(expr.expr.kind == ExpressionKind::UnaryOp &&
            updateOp(expr.expr.template as<UnaryExpression>().op)))
        throw std::runtime_error("helper expression statements require local "
                                 "assignments or increments");
    }
    if constexpr (std::is_base_of_v<Expression, T>) {
      switch (expr.kind) {
      case ExpressionKind::IntegerLiteral:
      case ExpressionKind::UnbasedUnsizedIntegerLiteral:
      case ExpressionKind::Assignment:
      case ExpressionKind::LValueReference:
      case ExpressionKind::NamedValue:
      case ExpressionKind::HierarchicalValue:
      case ExpressionKind::UnaryOp:
      case ExpressionKind::BinaryOp:
      case ExpressionKind::Inside:
      case ExpressionKind::ValueRange:
      case ExpressionKind::UnboundedLiteral:
      case ExpressionKind::ConditionalOp:
      case ExpressionKind::ElementSelect:
      case ExpressionKind::RangeSelect:
      case ExpressionKind::MemberAccess:
      case ExpressionKind::StringLiteral:
      case ExpressionKind::SimpleAssignmentPattern:
      case ExpressionKind::StructuredAssignmentPattern:
      case ExpressionKind::ReplicatedAssignmentPattern:
      case ExpressionKind::Streaming:
      case ExpressionKind::Concatenation:
      case ExpressionKind::Replication:
      case ExpressionKind::Conversion:
      case ExpressionKind::Call:
      case ExpressionKind::EmptyArgument:
      case ExpressionKind::ClockingEvent:
        break;
      default:
        throw std::runtime_error("unsupported state expression: " +
                                 std::string(toString(expr.kind)));
      }
      if constexpr (std::is_same_v<T, MemberAccessExpression>) {
        // visitDefault checks the base; the RTL lowerer supplies the field layout.
        if (expr.member.kind != SymbolKind::Field)
          throw std::runtime_error("state expressions may select only record fields");
      }
      if constexpr (std::is_same_v<T, NamedValueExpression> ||
                    std::is_same_v<T, HierarchicalValueExpression>) {
        if (current && !owns(&expr.symbol))
          throw std::runtime_error("model helper state dependencies must be passed as arguments");
      }
      if constexpr (std::is_same_v<T, UnaryExpression>) {
        if (updateOp(expr.op) && (!mutationSites.contains(&expr) || !localTarget(expr.operand())))
          throw std::runtime_error("state expressions cannot modify storage");
      }
      if constexpr (std::is_same_v<T, AssignmentExpression>) {
        if (expr.isNonBlocking() || expr.timingControl ||
            !mutationSites.contains(&expr) || !localTarget(expr.left()))
          throw std::runtime_error(
              "model assignments require an automatic local target");
      }
      if constexpr (std::is_same_v<T, CallExpression>) {
        auto name = expr.getSubroutineName();
        if (!expr.isSystemCall()) {
          function(*std::get<const SubroutineSymbol *>(expr.subroutine));
        } else if (!integralEnumMethod(expr) &&
                   !(name == "$past" && !current) && name != "$unsigned" &&
                   name != "$signed" && name != "$isunknown" &&
                   name != "$countones" && name != "$onehot" &&
                   name != "$onehot0" && name != "$clog2")
          throw std::runtime_error("unsupported state-expression call: " +
                                   std::string(name));
      }
    }
    visitDefault(expr);
  }
};

// Check the bound AST before constant folding (including helper arguments).
struct ProofReferenceVisitor
    : ASTVisitor<ProofReferenceVisitor, VisitFlags::AllGood> {
  const std::set<const Symbol *> &aliases;
  const std::set<const Symbol *> &ghosts;
  const Symbol *initializing;
  bool sampled = false;
  bool allowed;
  ProofReferenceVisitor(const std::set<const Symbol *> &aliases,
                             const std::set<const Symbol *> &ghosts, bool edge,
                             const Symbol *initializing = nullptr)
      : aliases(aliases), ghosts(ghosts), initializing(initializing), allowed(edge) {}

  template <typename T> void handle(const T &node) {
    if constexpr (std::is_same_v<T, NamedValueExpression> ||
                  std::is_same_v<T, HierarchicalValueExpression>) {
      if (ghosts.contains(&node.symbol)) {
        if (sampled)
          throw std::runtime_error("$past cannot sample a proof ghost");
        // Sibling symbol indices follow declaration order. Check before VIR
        // lowering can fold away a syntactically forbidden dependency.
        if (initializing && node.symbol.getIndex() >= initializing->getIndex())
          throw std::runtime_error("vig_ghost_init for " + std::string(initializing->name) +
                                   " may reference only earlier ghosts");
      }
      if (!allowed && aliases.contains(&node.symbol))
        throw std::runtime_error(
            "schedule_before is only valid in a current-step vig_edge guard");
    }
    if constexpr (std::is_same_v<T, CallExpression>) {
      if (node.isSystemCall() && node.getSubroutineName() == "$past") {
        ProofReferenceVisitor operand(aliases, ghosts, false);
        operand.sampled = true;
        operand.visitDefault(node);
        return;
      }
    }
    visitDefault(node);
  }
};

struct InstanceFinder : ASTVisitor<InstanceFinder> {
  std::string_view path;
  const InstanceBodySymbol *found = nullptr;
  explicit InstanceFinder(std::string_view path) : path(path) {}
  void handle(const InstanceSymbol &instance) {
    const auto here = instance.getHierarchicalPath();
    // Instance descendants have this hierarchical path as a prefix. Still
    // descend on equality: an unnamed child must not hide an ambiguity.
    if (!path.starts_with(here))
      return;
    if (here == path) {
      if (found)
        throw std::runtime_error("ambiguous model scope");
      found = &instance.body;
    }
    visitDefault(instance);
  }
};
} // namespace

ParsedModel parseModel(Compilation &compilation, SourceManager &sources,
                       std::string_view source, std::string_view path) {
  if (source.find('\0') != std::string_view::npos ||
      path.find('\0') != std::string_view::npos)
    throw std::runtime_error("model input contains an embedded NUL");
  ParsedModel result;
  result.syntax = SyntaxTree::fromFileInMemory(source, sources, path, path);
  if (std::any_of(result.syntax->diagnostics().begin(),
                  result.syntax->diagnostics().end(),
                  [](const Diagnostic &diag) { return diag.isError(); }))
    throw std::runtime_error(
        renderDiagnostics(sources, result.syntax->diagnostics()));
  const auto &unit = result.syntax->root().as<CompilationUnitSyntax>();
  if (unit.members.size() != 1 ||
      unit.members[0]->kind != SyntaxKind::ModuleDeclaration)
    throw std::runtime_error(
        "an abstraction model requires exactly one module wrapper");
  const auto &module = unit.members[0]->as<ModuleDeclarationSyntax>();
  if (module.header->parameters || module.header->ports ||
      !module.header->imports.empty() || module.header->lifetime)
    throw std::runtime_error("model wrappers cannot declare ports, parameters, "
                             "imports, or lifetimes");
  result.name = module.header->name.valueText();
  auto attrs = attributes(module, {"vig_scope", "vig_target", "vig_clause",
                                   "vig_prefix", "vig_cycle", "vig_recurrent",
                                   "vig_prefix_trace", "vig_cycle_trace",
                                   "vig_smt_seconds", "vig_inspect_smt", "vig_using"});
  if (attrs.contains("vig_using"))
    result.dependencies = stringAttributeAllowEmpty(attrs, "vig_using");
  result.smtSeconds = secondsAttribute(attrs, "vig_smt_seconds", 10, 45);
  result.inspectSmt = flagAttribute(attrs, "vig_inspect_smt");
  if (attrs.contains("vig_target"))
    result.target = stringAttribute(attrs, "vig_target");
  if (attrs.contains("vig_cycle") || attrs.contains("vig_cycle_trace")) {
    if (attrs.contains("vig_cycle_trace") &&
        (attrs.contains("vig_cycle") || attrs.contains("vig_recurrent")))
      throw std::runtime_error(
          "vig_cycle_trace excludes vig_cycle and vig_recurrent");
    if (attrs.contains("vig_prefix_trace") && attrs.contains("vig_prefix"))
      throw std::runtime_error("vig_prefix_trace excludes vig_prefix");
    if (attrs.contains("vig_prefix_trace")) {
      result.hasPrefixTrace = true;
      result.prefixTrace = stringAttributeAllowEmpty(attrs, "vig_prefix_trace");
    }
    if (attrs.contains("vig_using"))
      throw std::runtime_error("state lemmas are not witness constraints");
    if (attrs.contains("vig_cycle_trace"))
      result.cycleTrace = stringAttribute(attrs, "vig_cycle_trace");
    else
      result.cycle = stringAttribute(attrs, "vig_cycle");
    result.clause = stringAttribute(attrs, "vig_clause");
    if (attrs.contains("vig_prefix"))
      result.prefix = stringAttributeAllowEmpty(attrs, "vig_prefix");
    if (attrs.contains("vig_recurrent"))
      result.recurrent = stringAttribute(attrs, "vig_recurrent");
  } else if (attrs.contains("vig_prefix_trace") || attrs.contains("vig_clause") ||
             attrs.contains("vig_prefix") || attrs.contains("vig_recurrent")) {
    throw std::runtime_error("witness route attributes require vig_cycle or vig_cycle_trace");
  }
  const auto &root = compilation.getRoot();
  if (attrs.contains("vig_scope")) {
    auto scope = stringAttribute(attrs, "vig_scope");
    InstanceFinder finder(scope);
    root.visit(finder);
    result.scope = finder.found;
  } else if (root.topInstances.size() == 1) {
    result.scope = &root.topInstances[0]->body;
  }
  if (!result.scope)
    throw std::runtime_error("vig_scope must select an elaborated instance "
                             "(required with multiple tops)");
  // This scope is not a member of the RTL instance: helpers cannot add hardware
  // or change the original instance's lookup / elaboration.
  auto &helperScope = *compilation.emplace<StatementBlockSymbol>(
      compilation, "", module.header->name.location(),
      StatementBlockKind::Sequential, VariableLifetime::Static);
  // LookupLocation::after adds one to the symbol index when walking outward.
  helperScope.setTemporaryParent(*result.scope, SymbolIndex(UINT32_MAX - 1));
  BindingDiagnostics binding{compilation, *result.syntax};
  Compilation::DiagnosticCapture declarations(compilation);
  for (auto *member : module.members) {
    if (member->kind == SyntaxKind::TypedefDeclaration ||
        member->kind == SyntaxKind::FunctionDeclaration ||
        member->kind == SyntaxKind::LetDeclaration) {
      attributes(*member, {});
      helperScope.addMembers(*member);
    } else if (member->kind == SyntaxKind::DataDeclaration) {
      const auto &decl = member->as<DataDeclarationSyntax>();
      auto attrs = attributes(
          *member, {"vig_observe", "vig_of", "vig_ghost", "vig_step"});
      if (attrs.contains("vig_ghost")) {
        if (!flagAttribute(attrs, "vig_ghost") ||
            attrs.contains("vig_observe") || attrs.contains("vig_of") ||
            !decl.modifiers.empty() || decl.declarators.size() != 1 ||
            decl.declarators[0]->initializer)
          throw std::runtime_error(
              "vig_ghost requires one uninitialized ghost variable");
        helperScope.addMembers(*member);
        continue;
      }
      if (attrs.contains("vig_step") || !attrs.contains("vig_observe") || !attrs.contains("vig_of"))
        throw std::runtime_error("model members must be annotated property declarations, observation aliases or pure automatic functions");
      stringAttribute(attrs, "vig_observe");
      stringAttribute(attrs, "vig_of");
      if (!decl.modifiers.empty() || decl.declarators.size() != 1 ||
          decl.declarators[0]->initializer || !decl.declarators[0]->dimensions.empty())
        throw std::runtime_error("observation aliases require one uninitialized packed variable");
      helperScope.addMembers(*member);
    } else if (member->kind != SyntaxKind::PropertyDeclaration) {
      throw std::runtime_error("model members must be annotated property declarations or pure automatic functions");
    }
  }
  auto members = helperScope.members();
  binding.check(declarations, "model declarations");
  std::set<const SubroutineSymbol *> helpers;
  std::set<std::string_view> helperNames;
  for (auto &member : members) {
    if (!helperNames.insert(member.name).second || result.scope->find(member.name))
      throw std::runtime_error("duplicate model helper or collision with an RTL declaration");
    if (member.kind == SymbolKind::TypeAlias || member.kind == SymbolKind::LetDecl)
      continue; // Slang expands a let at use; validate the expanded expression.
    if (member.kind == SymbolKind::Variable) {
      const auto &variable = member.as<VariableSymbol>();
      Compilation::DiagnosticCapture capture(compilation);
      const auto &type = variable.getType();
      binding.check(capture, "model variable " + std::string(variable.name),
                    type.isError());
      continue;
    }
    if (member.kind != SymbolKind::Subroutine)
      throw std::runtime_error("unsupported proof declaration");
    auto &fn = member.as<SubroutineSymbol>();
    helpers.insert(&fn);
    result.functions.push_back(&fn);
  }
  std::map<std::string, const VariableSymbol *> ghosts;
  std::set<std::pair<std::string, std::string>> definitions;
  std::set<const Symbol *> scheduleAliases, ghostSymbols;
  for (auto *member : module.members) {
    if (member->kind != SyntaxKind::DataDeclaration)
      continue;
    const auto &decl = member->as<DataDeclarationSyntax>();
    auto attrs =
        attributes(*member, {"vig_observe", "vig_of", "vig_ghost", "vig_step"});
    const auto *symbol =
        helperScope.find(decl.declarators[0]->name.valueText());
    if (!symbol || symbol->kind != SymbolKind::Variable)
      throw std::runtime_error("invalid observation alias");
    const auto &var = symbol->as<VariableSymbol>();
    if (attrs.contains("vig_ghost")) {
      auto step = attrs.contains("vig_step")
                      ? stringAttribute(attrs, "vig_step")
                      : "sample";
      if (step != "sample" && step != "global")
        throw std::runtime_error("unknown vig_step: " + step);
      if (!boundedStorage(var.getType()))
        throw std::runtime_error("unsupported or oversized vig_ghost type");
      ghosts.emplace(var.name, &var);
      ghostSymbols.insert(&var);
      result.ghosts.push_back({step, &var});
      continue;
    }
    if (!var.getType().isIntegral())
      throw std::runtime_error(
          "observation aliases require integral types (got '" +
          var.getType().toString() + "')");
    if (stringAttribute(attrs, "vig_observe") == "schedule_before")
      scheduleAliases.insert(symbol);
    result.observations.push_back({stringAttribute(attrs, "vig_observe"),
                                   stringAttribute(attrs, "vig_of"),
                                   &symbol->as<VariableSymbol>()});
  }
  std::set<const SubroutineSymbol *> active;
  StateExpressionVisitor validator(helpers, active, binding);
  for (auto *fn : result.functions)
    validator.function(*fn);
  ASTContext context(helperScope, LookupLocation::max);
  for (auto *member : module.members) {
    if (member->kind == SyntaxKind::TypedefDeclaration ||
        member->kind == SyntaxKind::FunctionDeclaration ||
        member->kind == SyntaxKind::LetDeclaration ||
        member->kind == SyntaxKind::DataDeclaration)
      continue;
    if (member->kind != SyntaxKind::PropertyDeclaration)
      throw std::runtime_error(
          "model members must be annotated property declarations");
    const auto &prop = member->as<PropertyDeclarationSyntax>();
    if (prop.portList || !prop.variables.empty())
      throw std::runtime_error(
          "model properties cannot declare arguments or local variables");
    auto props = attributes(prop, {"vig_node", "vig_initial", "vig_edge",
                                   "vig_from", "vig_to", "vig_require", "vig_transitions",
                                   "vig_rank", "vig_rank_part", "vig_region", "vig_invariant", "vig_activation", "vig_on",
                                   "vig_precheck", "vig_precheck_seconds", "vig_precheck_support",
                                   "vig_ghost_init", "vig_ghost_next", "vig_lemma", "vig_using", "vig_rule"});
    ModelEntry entry;
    entry.name = prop.name.valueText();
    if (helperNames.contains(entry.name))
      throw std::runtime_error("model property collides with a helper name");
    for (auto role : {"vig_node", "vig_edge", "vig_require", "vig_rank", "vig_rank_part", "vig_invariant", "vig_activation", "vig_precheck_support", "vig_lemma", "vig_ghost_init", "vig_ghost_next"}) {
      if (props.contains(role)) {
        if (!flagAttribute(props, role) || !entry.role.empty())
          throw std::runtime_error(
              "each model property must select exactly one active role");
        entry.role = role;
      }
    }
    if (entry.role.empty())
      throw std::runtime_error(
          "each model property must select exactly one active role");
    if (props.contains("vig_using")) {
      if (entry.role != "vig_lemma" && entry.role != "vig_node" &&
          entry.role != "vig_edge" && entry.role != "vig_rank")
        throw std::runtime_error("vig_using is not allowed on " + entry.role);
      entry.hasDependencies = true;
      entry.dependencies = stringAttributeAllowEmpty(props, "vig_using");
    }
    if (props.contains("vig_rule")) {
      if (entry.role != "vig_lemma")
        throw std::runtime_error("vig_rule requires a state lemma");
      if (stringAttribute(props, "vig_rule") != "implication")
        throw std::runtime_error("unknown state lemma rule");
      entry.implication = true;
    }
    if (props.contains("vig_precheck")) {
      if (entry.role != "vig_node" ||
          stringAttribute(props, "vig_precheck") != "control_first")
        throw std::runtime_error("vig_precheck requires a node and \"control_first\"");
      entry.precheckSeconds = secondsAttribute(props, "vig_precheck_seconds",
                                               std::min(result.smtSeconds, 15u), 15);
    }
    if (props.contains("vig_precheck_seconds") && !entry.precheckSeconds)
      throw std::runtime_error("vig_precheck_seconds requires a node precheck");
    bool ghostDefinition = entry.role == "vig_ghost_init" || entry.role == "vig_ghost_next";
    if (ghostDefinition || entry.role == "vig_invariant" || entry.role == "vig_activation" ||
        entry.role == "vig_rank_part" || entry.role == "vig_precheck_support") {
      entry.on = stringAttribute(props, "vig_on");
    } else if (props.contains("vig_on")) {
      throw std::runtime_error("vig_on requires an invariant, rank part, rank activation, or precheck support");
    }
    if (entry.role == "vig_rank") {
      entry.region = stringAttribute(props, "vig_region");
    } else if (props.contains("vig_region")) {
      throw std::runtime_error("only rank properties may bind a region");
    }
    if (entry.role == "vig_node") {
      if (props.contains("vig_from") || props.contains("vig_to") ||
          props.contains("vig_edge") || props.contains("vig_transitions"))
        throw std::runtime_error(
            "node properties cannot carry edge attributes");
      entry.initial = flagAttribute(props, "vig_initial");
    } else if (entry.role == "vig_edge") {
      if (props.contains("vig_initial") || props.contains("vig_node"))
        throw std::runtime_error(
            "edge properties cannot carry node attributes");
      entry.from = stringAttribute(props, "vig_from");
      entry.to = stringAttribute(props, "vig_to");
      if (props.contains("vig_transitions"))
        entry.transitions = stringAttribute(props, "vig_transitions");
    } else if (props.contains("vig_initial") || props.contains("vig_from") ||
               props.contains("vig_to") || props.contains("vig_transitions")) {
      throw std::runtime_error(
          "contract properties cannot carry node or edge attributes");
    }
    if (prop.propertySpec->clocking || prop.propertySpec->disable)
      throw std::runtime_error(
          "state predicates cannot contain clocking or disable iff");
    const auto subject = "model property " + entry.name;
    Compilation::DiagnosticCapture capture(compilation);
    if (ghostDefinition) {
      auto it = ghosts.find(entry.on);
      if (it == ghosts.end())
        throw std::runtime_error("unknown vig_ghost: " + entry.on);
      if (!definitions.emplace(entry.on, entry.role).second)
        throw std::runtime_error("duplicate " + entry.role + " for " +
                                 entry.on);
      auto *simple = prop.propertySpec->expr->as_if<SimplePropertyExprSyntax>();
      auto *seq =
          simple ? simple->expr->as_if<SimpleSequenceExprSyntax>() : nullptr;
      if (!seq || seq->repetition)
        throw std::runtime_error(subject +
                                 " requires a current-state expression");
      const auto &rhs = Expression::bindRValue(
          it->second->getType(), *seq->expr, prop.sourceRange(), context);
      binding.check(capture, subject, rhs.bad() || hasBadAst(rhs));
      ProofReferenceVisitor references(scheduleAliases, ghostSymbols, false,
                                      entry.role == "vig_ghost_init" ? it->second : nullptr);
      rhs.visit(references);
      rhs.visit(validator);
      entry.expression = &rhs;
      entry.source = prop.sourceRange();
      result.entries.push_back(std::move(entry));
      continue;
    }
    const auto &bound = AssertionExpr::bind(*prop.propertySpec, context);
    binding.check(capture, subject, hasBadAst(bound));
    if (bound.kind != AssertionExprKind::Simple)
      throw std::runtime_error(subject + " must be a current-state expression");
    const auto &simple = bound.as<SimpleAssertionExpr>();
    if (simple.repetition)
      throw std::runtime_error("state predicates cannot contain repetition");
    if (!scheduleAliases.empty() || !ghostSymbols.empty()) {
      ProofReferenceVisitor visitor(scheduleAliases, ghostSymbols, entry.role == "vig_edge");
      simple.expr.visit(visitor);
    }
    if (entry.role == "vig_require") {
      Compilation::DiagnosticCapture evalCapture(compilation);
      auto value = context.eval(simple.expr);
      binding.check(evalCapture, subject);
      if (!value || !value.isInteger() ||
          value.integer().as<uint64_t>().value_or(0) != 1)
        throw std::runtime_error("model configuration requirement failed: " +
                                 entry.name);
    }
    const auto &type = *simple.expr.type;
    if (entry.role == "vig_rank" || entry.role == "vig_rank_part") {
      // SVA permits integral expressions here. Preserve the numeric AST operand,
      // not the property's truth value; no assert directive is synthesized.
      if (!type.isIntegral() || type.isSigned())
        throw std::runtime_error("rank properties require an unsigned integral expression (got " +
                                 describeType(type) + ")");
    } else if (entry.role == "vig_precheck_support") {
      if (!type.isIntegral())
        throw std::runtime_error("precheck support requires an integral expression (got " +
                                 describeType(type) + ")");
    } else if (!type.isIntegral() || type.getBitWidth() != 1) {
      throw std::runtime_error(subject + " must have a one-bit integral result (got " +
                               describeType(type) +
                               (type.isIntegral()
                                    ? "; use 1'b0/1'b1, != 0, or logical &&/||)"
                                    : ")"));
    }
    if (entry.role != "vig_require")
      simple.expr.visit(validator);
    entry.expression = &simple.expr;
    entry.source = prop.sourceRange();
    result.entries.push_back(std::move(entry));
  }
  for (const auto &[name, _] : ghosts)
    for (auto role : {"vig_ghost_init", "vig_ghost_next"})
      if (!definitions.contains({name, role}))
        throw std::runtime_error("missing " + std::string(role) + " for " + name);
  return result;
}

namespace {
struct PureAssertionVisitor
    : ASTVisitor<PureAssertionVisitor, VisitFlags::AllGood> {
  void handle(const AssignmentExpression &) {
    throw std::runtime_error("temporal lemmas cannot modify RTL state");
  }
  void handle(const UnaryExpression &expr) {
    if (expr.op == UnaryOperator::Preincrement ||
        expr.op == UnaryOperator::Predecrement ||
        expr.op == UnaryOperator::Postincrement ||
        expr.op == UnaryOperator::Postdecrement)
      throw std::runtime_error("temporal lemmas cannot modify RTL state");
    visitDefault(expr);
  }
};
} // namespace

ParsedTemporalLemmas parseTemporalLemmas(Compilation &compilation,
                                         SourceManager &sources,
                                         std::string_view source,
                                         std::string_view path) {
  if (source.find('\0') != std::string_view::npos ||
      path.find('\0') != std::string_view::npos)
    throw std::runtime_error("temporal lemma input contains an embedded NUL");
  ParsedTemporalLemmas result;
  result.syntax = SyntaxTree::fromFileInMemory(source, sources, path, path);
  if (std::any_of(result.syntax->diagnostics().begin(),
                  result.syntax->diagnostics().end(),
                  [](const Diagnostic &diag) { return diag.isError(); }))
    throw std::runtime_error(
        renderDiagnostics(sources, result.syntax->diagnostics()));
  const auto &unit = result.syntax->root().as<CompilationUnitSyntax>();
  if (unit.members.empty())
    throw std::runtime_error(
        "temporal lemma file requires at least one module wrapper");
  const auto &root = compilation.getRoot();
  BindingDiagnostics binding{compilation, *result.syntax};
  std::set<std::string> seenNames;
  for (auto *topMember : unit.members) {
    if (topMember->kind != SyntaxKind::ModuleDeclaration)
      throw std::runtime_error(
          "temporal lemma files may contain only module wrappers");
    const auto &module = topMember->as<ModuleDeclarationSyntax>();
    if (module.header->parameters || module.header->ports ||
        !module.header->imports.empty() || module.header->lifetime)
      throw std::runtime_error("temporal lemma wrappers cannot declare ports, "
                               "parameters, imports, or lifetimes");
    auto attrs = attributes(module, {"vig_scope"});
    const InstanceBodySymbol *scope = nullptr;
    if (attrs.contains("vig_scope")) {
      auto targetScope = stringAttribute(attrs, "vig_scope");
      InstanceFinder finder(targetScope);
      root.visit(finder);
      scope = finder.found;
    } else if (root.topInstances.size() == 1) {
      scope = &root.topInstances[0]->body;
    }
    if (!scope)
      throw std::runtime_error(
          "vig_scope must select an elaborated instance in temporal lemma wrapper");
    ASTContext context(*scope, LookupLocation::max);
    for (auto *member : module.members) {
      if (member->kind != SyntaxKind::PropertyDeclaration)
        throw std::runtime_error(
            "temporal lemma wrappers may contain only vig_temporal_lemma property declarations");
      const auto &prop = member->as<PropertyDeclarationSyntax>();
      if (prop.portList || !prop.variables.empty())
        throw std::runtime_error(
            "temporal lemma properties cannot declare arguments or local variables");
      auto props = attributes(prop, {"vig_temporal_lemma"});
      if (!props.contains("vig_temporal_lemma") ||
          !flagAttribute(props, "vig_temporal_lemma"))
        throw std::runtime_error(
            "temporal lemma properties must carry vig_temporal_lemma");
      std::string name(prop.name.valueText());
      if (name.empty() || !seenNames.insert(name).second)
        throw std::runtime_error("duplicate or empty temporal lemma name: " +
                                 name);
      Compilation::DiagnosticCapture capture(compilation);
      const auto &bound = AssertionExpr::bind(*prop.propertySpec, context);
      binding.check(capture, "temporal lemma " + name, hasBadAst(bound));
      PureAssertionVisitor validator;
      bound.visit(validator);
      TemporalLemmaEntry entry;
      entry.name = std::move(name);
      entry.scope = scope;
      entry.temporal = &bound;
      entry.source = prop.sourceRange();
      result.entries.push_back(std::move(entry));
    }
  }
  if (result.entries.empty())
    throw std::runtime_error(
        "temporal lemma file must declare at least one vig_temporal_lemma property");
  return result;
}
} // namespace vigil::frontend
