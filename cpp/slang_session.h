#pragma once
#ifdef SLANG_DEBUG
#error "Vigil requires the Release Slang ABI; SLANG_DEBUG must not be defined"
#endif
#include "rust/cxx.h"
#include <cstdint>
#include <memory>

namespace vigil::frontend {
struct CompileRequest;
struct FrontendResult;
struct AstSymbol;
struct AstType;
struct AstConstant;
struct AstExpr;
struct AstStatement;
struct AstTiming;
struct AstTemporal;
struct AstModel;

// Owns both Driver (including source buffers) and Compilation. No AST pointer
// crosses CXX; handles are checked against per-category registries.
class SlangSession {
public:
  explicit SlangSession(const CompileRequest &);
  SlangSession(const CompileRequest &, rust::Str source, rust::Str path);
  SlangSession(const CompileRequest &, rust::Str source, rust::Str path,
               rust::Str startup);
  ~SlangSession();
  FrontendResult status() const;
  rust::Vec<uint32_t> roots();
  AstSymbol symbol(uint32_t);
  AstType type_info(uint32_t);
  AstConstant constant(uint32_t);
  AstExpr expression(uint32_t);
  AstStatement statement(uint32_t);
  AstTiming timing(uint32_t);
  AstTemporal temporal(uint32_t);
  AstModel model();
  AstModel startup();

private:
  struct Impl;
  std::unique_ptr<Impl> impl;
  AstModel model_info(bool startup);
};
std::unique_ptr<SlangSession> open_session(const CompileRequest &);
std::unique_ptr<SlangSession> open_model_session(const CompileRequest &,
                                               rust::Str source, rust::Str path);
std::unique_ptr<SlangSession> open_startup_session(const CompileRequest &,
                                                 rust::Str source,
                                                 rust::Str path,
                                                 rust::Str startup);
} // namespace vigil::frontend
