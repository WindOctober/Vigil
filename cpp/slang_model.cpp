#include "slang_model.h"
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/SubroutineSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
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

namespace {
using Attributes = std::map<std::string, const AttributeSpecSyntax *>;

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

std::string stringAttribute(const Attributes &attrs, const char *name) {
  auto it = attrs.find(name);
  if (it == attrs.end() || !it->second->value ||
      it->second->value->expr->kind != SyntaxKind::StringLiteralExpression)
    throw std::runtime_error(std::string(name) + " requires a string literal");
  auto value = it->second->value->expr->as<LiteralExpressionSyntax>()
                   .literal.valueText();
  if (value.empty() || value.find('\0') != std::string_view::npos)
    throw std::runtime_error(std::string(name) + " requires a nonempty name");
  return std::string(value);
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

// Validate before lowering / constant folding, including unevaluated branches.
// Model helpers are automatic, input-only return trees. Their bodies are checked
// even when a call or an enclosing branch can be constant folded.
struct StateExpressionVisitor
    : ASTVisitor<StateExpressionVisitor, VisitFlags::AllGood> {
  const std::set<const SubroutineSymbol *> &helpers;
  std::set<const SubroutineSymbol *> &active;
  const SubroutineSymbol *current = nullptr;

  StateExpressionVisitor(const std::set<const SubroutineSymbol *> &helpers,
                         std::set<const SubroutineSymbol *> &active,
                         const SubroutineSymbol *current = nullptr)
      : helpers(helpers), active(active), current(current) {}

  void function(const SubroutineSymbol &fn) {
    if (!helpers.contains(&fn))
      throw std::runtime_error("state expressions may call only model helper functions");
    if (!active.insert(&fn).second || active.size() > 32)
      throw std::runtime_error("recursive or excessively nested model helper call");
    if (fn.subroutineKind != SubroutineKind::Function ||
        fn.defaultLifetime != VariableLifetime::Automatic ||
        !fn.getReturnType().isIntegral())
      throw std::runtime_error("model helpers require automatic integral functions");
    for (auto *arg : fn.getArguments()) {
      if (arg->direction != ArgumentDirection::In || !arg->getType().isIntegral() ||
          arg->getDefaultValue())
        throw std::runtime_error("model helpers require integral input arguments without defaults");
    }
    const auto &body = fn.getBody();
    if (body.bad())
      throw std::runtime_error("invalid model helper body");
    StateExpressionVisitor visitor(helpers, active, &fn);
    body.visit(visitor);
    active.erase(&fn);
  }

  template <typename T> void handle(const T &expr) {
    if constexpr (std::is_base_of_v<Statement, T>) {
      switch (expr.kind) {
      case StatementKind::List:
      case StatementKind::Block:
      case StatementKind::Empty:
      case StatementKind::Return:
      case StatementKind::Conditional:
      case StatementKind::Case:
        break;
      default:
        throw std::runtime_error("model helpers permit only return, if/else, and case statements");
      }
    }
    if constexpr (std::is_base_of_v<Expression, T>) {
      switch (expr.kind) {
      case ExpressionKind::IntegerLiteral:
      case ExpressionKind::UnbasedUnsizedIntegerLiteral:
      case ExpressionKind::NamedValue:
      case ExpressionKind::HierarchicalValue:
      case ExpressionKind::UnaryOp:
      case ExpressionKind::BinaryOp:
      case ExpressionKind::ConditionalOp:
      case ExpressionKind::ElementSelect:
      case ExpressionKind::RangeSelect:
      case ExpressionKind::Concatenation:
      case ExpressionKind::Replication:
      case ExpressionKind::Conversion:
      case ExpressionKind::Call:
        break;
      default:
        throw std::runtime_error("unsupported state expression: " +
                                 std::string(toString(expr.kind)));
      }
      if constexpr (std::is_same_v<T, NamedValueExpression> ||
                    std::is_same_v<T, HierarchicalValueExpression>) {
        if (current && (expr.symbol.kind != SymbolKind::FormalArgument ||
                        expr.symbol.getParentScope() != current))
          throw std::runtime_error("model helper state dependencies must be passed as arguments");
      }
      if constexpr (std::is_same_v<T, UnaryExpression>) {
        if (expr.op == UnaryOperator::Preincrement ||
            expr.op == UnaryOperator::Predecrement ||
            expr.op == UnaryOperator::Postincrement ||
            expr.op == UnaryOperator::Postdecrement)
          throw std::runtime_error("state expressions cannot modify storage");
      }
      if constexpr (std::is_same_v<T, CallExpression>) {
        auto name = expr.getSubroutineName();
        if (!expr.isSystemCall()) {
          function(*std::get<const SubroutineSymbol *>(expr.subroutine));
        } else if (name != "$isunknown" && name != "$countones" &&
             name != "$onehot" && name != "$onehot0" && name != "$clog2")
          throw std::runtime_error("unsupported state-expression call: " +
                                   std::string(name));
      }
    }
    visitDefault(expr);
  }
};

struct InstanceFinder : ASTVisitor<InstanceFinder> {
  std::string_view path;
  const InstanceBodySymbol *found = nullptr;
  explicit InstanceFinder(std::string_view path) : path(path) {}
  void handle(const InstanceSymbol &instance) {
    if (instance.getHierarchicalPath() == path) {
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
        DiagnosticEngine::reportAll(sources, result.syntax->diagnostics()));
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
                                   "vig_prefix", "vig_cycle", "vig_recurrent"});
  if (attrs.contains("vig_target"))
    result.target = stringAttribute(attrs, "vig_target");
  if (attrs.contains("vig_cycle")) {
    result.cycle = stringAttribute(attrs, "vig_cycle");
    result.clause = stringAttribute(attrs, "vig_clause");
    if (attrs.contains("vig_prefix"))
      result.prefix = stringAttribute(attrs, "vig_prefix");
    if (attrs.contains("vig_recurrent"))
      result.recurrent = stringAttribute(attrs, "vig_recurrent");
  } else if (attrs.contains("vig_clause") || attrs.contains("vig_prefix") ||
             attrs.contains("vig_recurrent")) {
    throw std::runtime_error("witness route attributes require vig_cycle");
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
  for (auto *member : module.members) {
    if (member->kind == SyntaxKind::FunctionDeclaration) {
      attributes(*member, {});
      helperScope.addMembers(*member);
    } else if (member->kind == SyntaxKind::DataDeclaration) {
      const auto &decl = member->as<DataDeclarationSyntax>();
      auto attrs = attributes(*member, {"vig_observe", "vig_of"});
      if (!attrs.contains("vig_observe") || !attrs.contains("vig_of"))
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
  std::set<const SubroutineSymbol *> helpers;
  std::set<std::string_view> helperNames;
  for (auto &member : helperScope.members()) {
    if (!helperNames.insert(member.name).second || result.scope->find(member.name))
      throw std::runtime_error("duplicate model helper or collision with an RTL declaration");
    if (member.kind == SymbolKind::Variable) {
      const auto &variable = member.as<VariableSymbol>();
      if (!variable.getType().isIntegral() || variable.getType().isSigned())
        throw std::runtime_error("observation aliases require unsigned integral types");
      continue;
    }
    if (member.kind != SymbolKind::Subroutine)
      throw std::runtime_error("unsupported proof declaration");
    auto &fn = member.as<SubroutineSymbol>();
    helpers.insert(&fn);
    result.functions.push_back(&fn);
  }
  for (auto *member : module.members) {
    if (member->kind != SyntaxKind::DataDeclaration) continue;
    const auto &decl = member->as<DataDeclarationSyntax>();
    auto attrs = attributes(*member, {"vig_observe", "vig_of"});
    const auto *symbol = helperScope.find(decl.declarators[0]->name.valueText());
    if (!symbol || symbol->kind != SymbolKind::Variable)
      throw std::runtime_error("invalid observation alias");
    result.observations.push_back({stringAttribute(attrs, "vig_observe"),
                                   stringAttribute(attrs, "vig_of"),
                                   &symbol->as<VariableSymbol>()});
  }
  std::set<const SubroutineSymbol *> active;
  StateExpressionVisitor validator(helpers, active);
  for (auto *fn : result.functions)
    validator.function(*fn);
  ASTContext context(helperScope, LookupLocation::max);
  for (auto *member : module.members) {
    if (member->kind == SyntaxKind::FunctionDeclaration ||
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
                                   "vig_rank", "vig_region", "vig_invariant", "vig_on"});
    ModelEntry entry;
    entry.name = prop.name.valueText();
    if (helperNames.contains(entry.name))
      throw std::runtime_error("model property collides with a helper name");
    for (auto role : {"vig_node", "vig_edge", "vig_require", "vig_rank", "vig_invariant"}) {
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
    if (entry.role == "vig_invariant") {
      entry.on = stringAttribute(props, "vig_on");
    } else if (props.contains("vig_on")) {
      throw std::runtime_error("node bindings require vig_invariant");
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
    const auto &bound = AssertionExpr::bind(*prop.propertySpec, context);
    if (bound.kind != AssertionExprKind::Simple)
      throw std::runtime_error("model property " + entry.name +
                               " must be a current-state expression");
    const auto &simple = bound.as<SimpleAssertionExpr>();
    if (simple.repetition)
      throw std::runtime_error("state predicates cannot contain repetition");
    if (entry.role == "vig_require") {
      auto value = context.eval(simple.expr);
      if (!value || !value.isInteger() ||
          value.integer().as<uint64_t>().value_or(0) != 1)
        throw std::runtime_error("model configuration requirement failed: " +
                                 entry.name);
    } else {
      StateExpressionVisitor visitor(helpers, active);
      simple.expr.visit(visitor);
    }
    if (entry.role == "vig_rank") {
      // SVA permits integral expressions here. Preserve the numeric AST operand,
      // not the property's truth value; no assert directive is synthesized.
      if (!simple.expr.type->isIntegral() || simple.expr.type->isSigned())
        throw std::runtime_error("rank properties require an unsigned integral expression");
    } else if (!simple.expr.type->isIntegral() || simple.expr.type->getBitWidth() != 1)
      throw std::runtime_error("model property " + entry.name +
                               " must have a one-bit integral result");
    entry.expression = &simple.expr;
    entry.source = prop.sourceRange();
    result.entries.push_back(std::move(entry));
  }
  return result;
}
} // namespace vigil::frontend
