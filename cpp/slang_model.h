#pragma once
#include "slang/syntax/SyntaxTree.h"
#include <string>
#include <vector>

namespace slang::ast {
class AssertionExpr;
class Compilation;
class CallExpression;
class InstanceBodySymbol;
class Expression;
class SubroutineSymbol;
class VariableSymbol;
} // namespace slang::ast

namespace vigil::frontend {
bool integralEnumMethod(const slang::ast::CallExpression &);
struct ModelEntry {
  bool hasDependencies = false;
  std::string dependencies;
  bool implication = false;
  std::string region;
  std::string on;
  std::string transitions;
  std::string name;
  std::string from;
  std::string to;
  std::string role;
  bool initial = false;
  unsigned precheckSeconds = 0;
  const slang::ast::Expression *expression = nullptr;
  slang::SourceRange source;
};

struct ModelGhost {
  std::string step;
  const slang::ast::VariableSymbol *symbol;
};

struct ModelObservation {
  std::string kind;
  std::string target;
  const slang::ast::VariableSymbol *symbol = nullptr;
};

// The syntax tree must outlive the bound expressions' syntax references.
struct ParsedModel {
  std::string dependencies;
  unsigned smtSeconds = 10;
  bool inspectSmt = false;
  std::shared_ptr<slang::syntax::SyntaxTree> syntax;
  std::string name;
  std::string target;
  const slang::ast::InstanceBodySymbol *scope = nullptr;
  std::string clause, prefix, cycle, recurrent, prefixTrace, cycleTrace;
  bool hasPrefixTrace = false;
  std::vector<ModelEntry> entries;
  std::vector<ModelGhost> ghosts;
  std::vector<ModelObservation> observations;
  std::vector<const slang::ast::SubroutineSymbol *> functions;
};

ParsedModel parseModel(slang::ast::Compilation &, slang::SourceManager &,
                       std::string_view source, std::string_view path);

struct TemporalLemmaEntry {
  std::string name;
  const slang::ast::InstanceBodySymbol *scope = nullptr;
  const slang::ast::AssertionExpr *temporal = nullptr;
  slang::SourceRange source;
};

struct ParsedTemporalLemmas {
  std::shared_ptr<slang::syntax::SyntaxTree> syntax;
  std::vector<TemporalLemmaEntry> entries;
};

ParsedTemporalLemmas parseTemporalLemmas(slang::ast::Compilation &,
                                         slang::SourceManager &,
                                         std::string_view source,
                                         std::string_view path);
} // namespace vigil::frontend
