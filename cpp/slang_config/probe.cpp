// A consumer context for CMake's transitive Slang usage requirements.
#include <slang/text/SourceLocation.h>
#ifdef SLANG_DEBUG
#error "Vigil requires the Release Slang ABI"
#endif
