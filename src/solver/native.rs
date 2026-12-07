//! Narrow CXX boundary: typed DAG records, never SMT-LIB or native pointers.

#[cxx::bridge(namespace = "vigil::solver")]
pub(crate) mod ffi {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Op {
        Input,
        Bool,
        Bits,
        ConstArray,
        Select,
        Store,
        Not,
        And,
        Or,
        Equal,
        Ite,
        BvNot,
        BvNeg,
        BvAnd,
        BvOr,
        BvXor,
        Add,
        Sub,
        Mul,
        Udiv,
        Sdiv,
        Urem,
        Srem,
        Shl,
        Lshr,
        Ashr,
        Ult,
        Ule,
        Ugt,
        Uge,
        Slt,
        Sle,
        Sgt,
        Sge,
        Extract,
        ZeroExtend,
        SignExtend,
        Concat,
        Forall,
    }

    struct Node {
        op: Op,
        /// Zero denotes Bool; positive widths denote bit-vectors.
        width: u32,
        index_width: u32,
        text: String,
        args: Vec<u32>,
        indices: Vec<u32>,
    }

    struct Answer {
        /// 0 = unknown, 1 = sat, 2 = unsat. Exceptions become Rust errors.
        status: u8,
        values: Vec<String>,
        reason: String,
        version: String,
    }

    unsafe extern "C++" {
        include!("solver_facade.h");
        fn native_solve(
            backend: u8,
            nodes: &[Node],
            assertions: &[u32],
            observations: &[u32],
            timeout_ms: u64,
        ) -> Result<Answer>;
    }
}
