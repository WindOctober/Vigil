#include "solver_facade.h"
#include "vigil/src/solver/native.rs.h"
#include <bitwuzla/cpp/bitwuzla.h>
#include <cvc5/cvc5.h>
#include <z3++.h>
#include <algorithm>
#include <limits>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <vector>

namespace vigil::solver {
namespace {
// Only this finite operator set crosses the FFI; no solver parses formula text.
#define OPERATORS(M) \
  M(Not, NOT, NOT) M(And, AND, AND) M(Or, OR, OR) \
  M(Select, ARRAY_SELECT, SELECT) M(Store, ARRAY_STORE, STORE) \
  M(Equal, EQUAL, EQUAL) M(Ite, ITE, ITE) \
  M(BvNot, BV_NOT, BITVECTOR_NOT) M(BvNeg, BV_NEG, BITVECTOR_NEG) \
  M(BvAnd, BV_AND, BITVECTOR_AND) M(BvOr, BV_OR, BITVECTOR_OR) \
  M(BvXor, BV_XOR, BITVECTOR_XOR) M(Add, BV_ADD, BITVECTOR_ADD) \
  M(Sub, BV_SUB, BITVECTOR_SUB) M(Mul, BV_MUL, BITVECTOR_MULT) \
  M(Udiv, BV_UDIV, BITVECTOR_UDIV) M(Sdiv, BV_SDIV, BITVECTOR_SDIV) \
  M(Urem, BV_UREM, BITVECTOR_UREM) M(Srem, BV_SREM, BITVECTOR_SREM) \
  M(Shl, BV_SHL, BITVECTOR_SHL) M(Lshr, BV_SHR, BITVECTOR_LSHR) \
  M(Ashr, BV_ASHR, BITVECTOR_ASHR) M(Ult, BV_ULT, BITVECTOR_ULT) \
  M(Ule, BV_ULE, BITVECTOR_ULE) M(Ugt, BV_UGT, BITVECTOR_UGT) \
  M(Uge, BV_UGE, BITVECTOR_UGE) M(Slt, BV_SLT, BITVECTOR_SLT) \
  M(Sle, BV_SLE, BITVECTOR_SLE) M(Sgt, BV_SGT, BITVECTOR_SGT) \
  M(Sge, BV_SGE, BITVECTOR_SGE) M(Extract, BV_EXTRACT, BITVECTOR_EXTRACT) \
  M(ZeroExtend, BV_ZERO_EXTEND, BITVECTOR_ZERO_EXTEND) \
  M(SignExtend, BV_SIGN_EXTEND, BITVECTOR_SIGN_EXTEND) \
  M(Concat, BV_CONCAT, BITVECTOR_CONCAT)

bitwuzla::Kind bw_kind(Op op) {
  switch (op) {
#define MAP(op, bw, cv) case Op::op: return bitwuzla::Kind::bw;
    OPERATORS(MAP)
#undef MAP
    default: throw std::runtime_error("unsupported Bitwuzla operator");
  }
}
cvc5::Kind cv_kind(Op op) {
  switch (op) {
#define MAP(op, bw, cv) case Op::op: return cvc5::Kind::cv;
    OPERATORS(MAP)
#undef MAP
    default: throw std::runtime_error("unsupported cvc5 operator");
  }
}
#undef OPERATORS

Answer bitwuzla_solve(rust::Slice<const Node> nodes,
                     rust::Slice<const std::uint32_t> assertions,
                     rust::Slice<const std::uint32_t> observations,
                     std::uint64_t timeout) {
  bitwuzla::TermManager tm;
  bitwuzla::Options options;
  options.set(bitwuzla::Option::PRODUCE_MODELS, true);
  options.set(bitwuzla::Option::TIME_LIMIT_PER, timeout);
  bitwuzla::Bitwuzla solver(tm, options);
  std::vector<bitwuzla::Term> terms;
  terms.reserve(nodes.size());
  for (const auto &n : nodes) {
    auto sort = n.width ? tm.mk_bv_sort(n.width) : tm.mk_bool_sort();
    if (n.index_width) sort = tm.mk_array_sort(tm.mk_bv_sort(n.index_width), sort);
    if (n.op == Op::ConstArray) terms.push_back(tm.mk_const_array(
        sort, tm.mk_bv_value(tm.mk_bv_sort(n.width), std::string(n.text), 2)));
    else if (n.op == Op::Input) terms.push_back(tm.mk_const(sort, std::string(n.text)));
    else if (n.op == Op::Forall) {
      std::unordered_map<bitwuzla::Term, bitwuzla::Term> replacements;
      std::vector<bitwuzla::Term> args;
      for (size_t i = 1; i < n.args.size(); ++i) {
        auto key = terms.at(n.args[i]);
        args.push_back(tm.mk_var(key.sort()));
        replacements.emplace(key, args.back());
      }
      args.push_back(tm.substitute_term(terms.at(n.args[0]), replacements));
      terms.push_back(tm.mk_term(bitwuzla::Kind::FORALL, args));
    }
    else if (n.op == Op::Bool) terms.push_back(n.text == "true" ? tm.mk_true() : tm.mk_false());
    else if (n.op == Op::Bits) terms.push_back(tm.mk_bv_value(sort, std::string(n.text), 2));
    else {
      std::vector<bitwuzla::Term> args;
      for (auto id : n.args) args.push_back(terms.at(id));
      std::vector<std::uint64_t> indices(n.indices.begin(), n.indices.end());
      terms.push_back(tm.mk_term(bw_kind(n.op), args, indices));
    }
  }
  for (auto id : assertions) solver.assert_formula(terms.at(id));
  auto result = solver.check_sat();
  Answer answer{};
  answer.version = bitwuzla::version();
  answer.status = result == bitwuzla::Result::SAT ? 1 : result == bitwuzla::Result::UNSAT ? 2 : 0;
  if (answer.status == 1) {
    for (auto id : observations) {
      auto value = solver.get_value(terms.at(id));
      answer.values.push_back(nodes[id].width ? value.value<std::string>(2) : value.value<bool>() ? "true" : "false");
    }
  }
  if (answer.status == 0) answer.reason = "Bitwuzla returned unknown (including its resource limit)";
  return answer;
}

const char *logic(rust::Slice<const Node> nodes) {
  const bool quantified = std::any_of(nodes.begin(), nodes.end(), [](const Node &n){ return n.op == Op::Forall; });
  const bool arrays = std::any_of(nodes.begin(), nodes.end(), [](const Node &n){ return n.index_width != 0; });
  return arrays ? (quantified ? "ABV" : "QF_ABV") : (quantified ? "BV" : "QF_BV");
}

Answer cvc5_solve(rust::Slice<const Node> nodes,
                 rust::Slice<const std::uint32_t> assertions,
                 rust::Slice<const std::uint32_t> observations,
                 std::uint64_t timeout) {
  cvc5::TermManager tm;
  cvc5::Solver solver(tm);

  solver.setLogic(logic(nodes));
  // cvc5 1.4.2 gates STORE_ALL on arrays-exp even in QF_ABV / ABV.
  if (std::any_of(nodes.begin(), nodes.end(), [](const Node &n){ return n.op == Op::ConstArray; }))
    solver.setOption("arrays-exp", "true");
  solver.setOption("produce-models", "true");
  solver.setOption("tlimit-per", std::to_string(timeout));
  std::vector<cvc5::Term> terms;
  terms.reserve(nodes.size());
  for (const auto &n : nodes) {
    auto sort = n.width ? tm.mkBitVectorSort(n.width) : tm.getBooleanSort();
    if (n.index_width) sort = tm.mkArraySort(tm.mkBitVectorSort(n.index_width), sort);
    if (n.op == Op::ConstArray) terms.push_back(tm.mkConstArray(
        sort, tm.mkBitVector(n.width, std::string(n.text), 2)));
    else if (n.op == Op::Input) terms.push_back(tm.mkConst(sort, std::string(n.text)));
    else if (n.op == Op::Forall) {
      std::vector<cvc5::Term> keys, vars;
      for (size_t i = 1; i < n.args.size(); ++i) {
        keys.push_back(terms.at(n.args[i]));
        vars.push_back(tm.mkVar(keys.back().getSort()));
      }
      terms.push_back(tm.mkTerm(cvc5::Kind::FORALL, {tm.mkTerm(cvc5::Kind::VARIABLE_LIST, vars),
          terms.at(n.args[0]).substitute(keys, vars)}));
    }
    else if (n.op == Op::Bool) terms.push_back(tm.mkBoolean(n.text == "true"));
    else if (n.op == Op::Bits) terms.push_back(tm.mkBitVector(n.width, std::string(n.text), 2));
    else {
      std::vector<cvc5::Term> args;
      for (auto id : n.args) args.push_back(terms.at(id));
      if (n.indices.empty()) terms.push_back(tm.mkTerm(cv_kind(n.op), args));
      else {
        std::vector<std::uint32_t> indices(n.indices.begin(), n.indices.end());
        terms.push_back(tm.mkTerm(tm.mkOp(cv_kind(n.op), indices), args));
      }
    }
  }
  for (auto id : assertions) solver.assertFormula(terms.at(id));
  auto result = solver.checkSat();
  Answer answer{};
  answer.version = solver.getVersion();
  answer.status = result.isSat() ? 1 : result.isUnsat() ? 2 : 0;
  if (answer.status == 1) {
    for (auto id : observations) {
      auto value = solver.getValue(terms.at(id));
      answer.values.push_back(nodes[id].width ? value.getBitVectorValue(2) : value.getBooleanValue() ? "true" : "false");
    }
  }
  if (answer.status == 0) answer.reason = "cvc5 returned unknown: " + std::to_string(static_cast<int>(result.getUnknownExplanation()));
  return answer;
}

z3::expr z3_term(z3::context &ctx, const Node &n, const std::vector<z3::expr> &terms) {
  if (n.op == Op::Input) {
    auto name = std::string(n.text);
    if (n.index_width) return ctx.constant(
        name.c_str(), ctx.array_sort(ctx.bv_sort(n.index_width), ctx.bv_sort(n.width)));
    return n.width ? ctx.bv_const(name.c_str(), n.width) : ctx.bool_const(name.c_str());
  }
  if (n.op == Op::Bool) return ctx.bool_val(n.text == "true");
  if (n.op == Op::Forall) {
    z3::expr_vector vars(ctx);
    for (size_t i = 1; i < n.args.size(); ++i) vars.push_back(terms.at(n.args[i]));
    return z3::forall(vars, terms.at(n.args[0]));
  }
  if (n.op == Op::Bits || n.op == Op::ConstArray) {
    // Z3's bool-array constructor takes bits in least-significant-first order.
    auto bits = std::make_unique<bool[]>(n.width);
    for (std::uint32_t i = 0; i < n.width; ++i) bits[i] = n.text.data()[n.width - i - 1] == '1';
    auto value = ctx.bv_val(n.width, bits.get());
    return n.index_width ? z3::const_array(ctx.bv_sort(n.index_width), value) : value;
  }
  const auto &a = terms.at(n.args.at(0));
  switch (n.op) {
    case Op::Not: return !a;
    case Op::BvNot: return ~a;
    case Op::BvNeg: return -a;
    case Op::Extract: return a.extract(n.indices.at(0), n.indices.at(1));
    case Op::ZeroExtend: return z3::zext(a, n.indices.at(0));
    case Op::SignExtend: return z3::sext(a, n.indices.at(0));
    default: break;
  }
  const auto &b = terms.at(n.args.at(1));
  switch (n.op) {
    case Op::Select: return z3::select(a, b);
    case Op::Store: return z3::store(a, b, terms.at(n.args.at(2)));
    case Op::And: return a && b;
    case Op::Or: return a || b;
    case Op::Equal: return a == b;
    case Op::Ite: return z3::ite(a, b, terms.at(n.args.at(2)));
    case Op::BvAnd: return a & b;
    case Op::BvOr: return a | b;
    case Op::BvXor: return a ^ b;
    case Op::Add: return a + b;
    case Op::Sub: return a - b;
    case Op::Mul: return a * b;
    case Op::Udiv: return z3::udiv(a, b);
    case Op::Sdiv: return a / b;
    case Op::Urem: return z3::urem(a, b);
    case Op::Srem: return z3::srem(a, b);
    case Op::Shl: return z3::shl(a, b);
    case Op::Lshr: return z3::lshr(a, b);
    case Op::Ashr: return z3::ashr(a, b);
    case Op::Ult: return z3::ult(a, b);
    case Op::Ule: return z3::ule(a, b);
    case Op::Ugt: return z3::ugt(a, b);
    case Op::Uge: return z3::uge(a, b);
    case Op::Slt: return a < b;
    case Op::Sle: return a <= b;
    case Op::Sgt: return a > b;
    case Op::Sge: return a >= b;
    case Op::Concat: return z3::concat(a, b);
    default: throw std::runtime_error("unsupported Z3 operator");
  }
}

Answer z3_solve(rust::Slice<const Node> nodes,
               rust::Slice<const std::uint32_t> assertions,
               rust::Slice<const std::uint32_t> observations,
               std::uint64_t timeout) {
  z3::context ctx;

  z3::solver solver(ctx, logic(nodes));
  solver.set("timeout", static_cast<unsigned>(std::min<std::uint64_t>(timeout, std::numeric_limits<unsigned>::max())));
  std::vector<z3::expr> terms;
  terms.reserve(nodes.size());
  for (const auto &n : nodes) terms.push_back(z3_term(ctx, n, terms));
  for (auto id : assertions) solver.add(terms.at(id));
  auto result = solver.check();
  Answer answer{};
  answer.version = Z3_get_full_version();
  answer.status = result == z3::sat ? 1 : result == z3::unsat ? 2 : 0;
  if (answer.status == 1) {
    auto model = solver.get_model();
    for (auto id : observations) {
      auto value = model.eval(terms.at(id), true);
      if (!nodes[id].width) {
        if (!value.is_true() && !value.is_false())
          throw std::runtime_error("invalid Z3 Boolean model value");
        answer.values.push_back(value.is_true() ? "true" : "false");
      }
      else {
        std::string binary;
        if (!value.as_binary(binary) || binary.size() > nodes[id].width) throw std::runtime_error("invalid Z3 bit-vector model value");
        binary.insert(0, nodes[id].width - binary.size(), '0');
        answer.values.push_back(binary);
      }
    }
  }
  if (answer.status == 0) answer.reason = solver.reason_unknown();
  return answer;
}
}

Answer native_solve(std::uint8_t backend, rust::Slice<const Node> nodes,
                    rust::Slice<const std::uint32_t> assertions,
                    rust::Slice<const std::uint32_t> observations,
                    std::uint64_t timeout_ms) {
  switch (backend) {
    case 0: return bitwuzla_solve(nodes, assertions, observations, timeout_ms);
    case 1: return cvc5_solve(nodes, assertions, observations, timeout_ms);
    case 2: return z3_solve(nodes, assertions, observations, timeout_ms);
    default: throw std::runtime_error("invalid solver backend");
  }
}
}
