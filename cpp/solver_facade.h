#pragma once
#include "rust/cxx.h"
#include <cstdint>

namespace vigil::solver {
struct Node;
struct Answer;
Answer native_solve(std::uint8_t backend, rust::Slice<const Node> nodes,
                    rust::Slice<const std::uint32_t> assertions,
                    rust::Slice<const std::uint32_t> observations,
                    std::uint64_t timeout_ms);
}
