#pragma once

namespace vigil::frontend {

struct CompileRequest;
struct FrontendResult;

FrontendResult compile(const CompileRequest& request);

} // namespace vigil::frontend
