#include "slang_session.h"
#include "vigil/src/ffi.rs.h"

namespace vigil::frontend {
FrontendResult compile(const CompileRequest &request) {
  return SlangSession(request).status();
}
} // namespace vigil::frontend
