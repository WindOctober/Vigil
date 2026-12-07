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
struct AstTemporalLemma;

// Trees retain references into their Driver (source buffers and libraries).
// Sessions lease the entire parse, not just the vector of shared_ptrs.
struct ParsedState;
class ParsedRtl {
public:
  explicit ParsedRtl(const CompileRequest &);

private:
  friend class SlangSession;
  std::shared_ptr<ParsedState> state;
};
std::unique_ptr<ParsedRtl> parse_rtl(const CompileRequest &);

// Owns both Driver (including source buffers) and Compilation. No AST pointer
// crosses CXX; handles are checked against per-category registries.
class SlangSession {
public:
  explicit SlangSession(const CompileRequest &);
  SlangSession(const ParsedRtl &, rust::Str source, rust::Str path,
               rust::Str startup, rust::Str lemmasSource, rust::Str lemmasPath);
  ~SlangSession();
  FrontendResult status() const;
  rust::Vec<uint32_t> roots(bool project, rust::Slice<const rust::String> targets);
  AstSymbol symbol(uint32_t);
  AstType type_info(uint32_t);
  AstConstant constant(uint32_t);
  AstExpr expression(uint32_t);
  AstStatement statement(uint32_t);
  AstTiming timing(uint32_t);
  AstTemporal temporal(uint32_t);
  AstModel model();
  AstModel startup();
  rust::Vec<AstTemporalLemma> temporal_lemmas();

private:
  struct Impl;
  std::unique_ptr<Impl> impl;
  AstModel model_info(bool startup);
};
std::unique_ptr<SlangSession> open_parsed_session(const ParsedRtl &, rust::Str source,
    rust::Str path, rust::Str startup, rust::Str lemmasSource, rust::Str lemmasPath);
} // namespace vigil::frontend
