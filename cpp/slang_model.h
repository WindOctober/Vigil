#pragma once
#include "slang/syntax/SyntaxTree.h"
#include <string>
#include <vector>

namespace slang::ast {
class Compilation;
class InstanceBodySymbol;
class Expression;
class SubroutineSymbol;
} // namespace slang::ast

namespace vigil::frontend {
struct ModelEntry {
  std::string region;
  std::string transitions;
  std::string name;
  std::string from;
  std::string to;
  std::string role;
  bool initial = false;
  const slang::ast::Expression *expression = nullptr;
  slang::SourceRange source;
};

// The syntax tree must outlive the bound expressions' syntax references.
struct ParsedModel {
  std::shared_ptr<slang::syntax::SyntaxTree> syntax;
  std::string name;
  std::string target;
  bool clockProgress = false;
  const slang::ast::InstanceBodySymbol *scope = nullptr;
  std::vector<ModelEntry> entries;
  std::vector<const slang::ast::SubroutineSymbol *> functions;
};

ParsedModel parseModel(slang::ast::Compilation &, slang::SourceManager &,
                       std::string_view source, std::string_view path);
} // namespace vigil::frontend
