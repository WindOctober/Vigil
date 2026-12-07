//! Four-state packed values and unpacked arrays of packed leaves.
//! (special, payload): 00 = 0, 01 = 1, 10 = X, 11 = Z.

use super::formula::{BoolTerm, Formula, Node, Term};
use super::{Result, SymbolicError};
use crate::vir::{BinaryOp, BitVector, CaseCondition, UnaryOp, VirType};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Logic {
    pub(crate) payload: Term,
    pub(crate) special: Term,
    pub(crate) width: u32,
    pub(crate) signed: bool,
}

impl Logic {
    pub fn payload(&self) -> Term {
        self.payload.clone()
    }
    pub fn special(&self) -> Term {
        self.special.clone()
    }
    pub fn width(&self) -> u32 {
        self.width
    }
    pub fn signed(&self) -> bool {
        self.signed
    }
}

pub(crate) fn shape(ty: &VirType) -> Result<(u32, bool, bool)> {
    match ty {
        VirType::Integral {
            width,
            signed,
            four_state,
        }
        | VirType::PackedAggregate {
            width,
            signed,
            four_state,
            ..
        } if width.get() > 0 => Ok((width.get(), *signed, *four_state)),
        VirType::PackedArray {
            element,
            range,
            signed,
        } => {
            let (width, _, four) = shape(element)?;
            let length = u64::from(range.left.abs_diff(range.right)) + 1;
            let width = u32::try_from(u64::from(width) * length)
                .map_err(|_| SymbolicError("packed width overflow".into()))?;
            Ok((width, *signed, four))
        }
        _ => Err(SymbolicError(format!(
            "symbolic packed integral type required: {ty:?}"
        ))),
    }
}

impl Formula {
    pub fn logic_input(&mut self, name: &str, width: u32, signed: bool, four_state: bool) -> Logic {
        let payload = self.input(format!("{name}_p"), width);
        let special = if four_state {
            self.input(format!("{name}_s"), width)
        } else {
            self.bits(width, 0)
        };
        Logic {
            payload,
            special,
            width,
            signed,
        }
    }

    pub fn logic_known(&mut self, width: u32, value: u64, signed: bool) -> Logic {
        Logic {
            payload: self.bits(width, value),
            special: self.bits(width, 0),
            width,
            signed,
        }
    }

    pub fn logic_x(&mut self, width: u32, signed: bool) -> Logic {
        Logic {
            payload: self.bits(width, 0),
            special: self.ones(width),
            width,
            signed,
        }
    }

    pub fn logic_z(&mut self, width: u32, signed: bool) -> Logic {
        let ones = self.ones(width);
        Logic {
            payload: ones.clone(),
            special: ones,
            width,
            signed,
        }
    }

    pub fn logic_constant(&mut self, value: &BitVector, ty: &VirType) -> Result<Logic> {
        // Reuse the checked, canonical VIR constant boundary.
        let checked = super::Value::bits(ty, value)?;
        let super::ValueKind::Bits(value) = checked.kind() else {
            unreachable!()
        };
        let (width, signed, _) = shape(ty)?;
        let mut p = String::new();
        let mut s = String::new();
        for bit in (0..width).rev() {
            let i = bit as usize / 64;
            let mask = 1u64 << (bit % 64);
            p.push(if (value.value[i] | value.z_mask[i]) & mask != 0 {
                '1'
            } else {
                '0'
            });
            s.push(if (value.x_mask[i] | value.z_mask[i]) & mask != 0 {
                '1'
            } else {
                '0'
            });
        }
        Ok(Logic {
            payload: self.binary_literal(p),
            special: self.binary_literal(s),
            width,
            signed,
        })
    }

    fn nonzero(&mut self, a: Term, width: u32) -> BoolTerm {
        let zero = self.bits(width, 0);
        let eq = self.eq(a, zero);
        self.not(eq)
    }

    fn known_ones(&mut self, a: Logic) -> Term {
        let known = self.bv_not(a.special);
        self.bv("bvand", a.payload, known)
    }

    fn known_zeros(&mut self, a: Logic) -> Term {
        let either = self.bv("bvor", a.payload, a.special);
        self.bv_not(either)
    }

    pub fn is_known(&mut self, a: Logic) -> BoolTerm {
        let zero = self.bits(a.width, 0);
        self.eq(a.special, zero)
    }

    /// SV procedural truth, not an equality test against the whole vector's 1.
    pub fn is_true(&mut self, a: Logic) -> BoolTerm {
        let ones = self.known_ones(a.clone());
        self.nonzero(ones, a.width)
    }

    pub fn logic_from_bool(&mut self, value: BoolTerm) -> Logic {
        let one = self.bits(1, 1);
        let zero = self.bits(1, 0);
        Logic {
            payload: self.ite(value, one, zero.clone()),
            special: zero,
            width: 1,
            signed: false,
        }
    }

    pub(super) fn truth(&mut self, a: Logic) -> Logic {
        let yes = self.is_true(a.clone());
        let unknown = self.nonzero(a.special, a.width);
        let no_yes = self.not(yes.clone());
        let unknown = self.and(no_yes, unknown);
        let result = self.logic_from_bool(yes);
        let mask = self.logic_from_bool(unknown).payload;
        Logic {
            special: mask,
            ..result
        }
    }

    /// Meta-level identity: suitable for state equations, not SV logical equality.
    pub fn same_value(&mut self, a: Logic, b: Logic) -> BoolTerm {
        assert_eq!(a.width, b.width);
        let p = self.eq(a.payload, b.payload);
        let s = self.eq(a.special, b.special);
        self.and(p, s)
    }

    pub(crate) fn case_label_matches(
        &mut self,
        condition: CaseCondition,
        a: Logic,
        b: Logic,
    ) -> Result<BoolTerm> {
        match condition {
            CaseCondition::Normal => Ok(self.same_value(a, b)),
            CaseCondition::WildcardJustZ => {
                // IEEE 1800 §12.5.1: ignore Z on either side; compare both
                // encoding planes everywhere else, so X matches X but not 0/1.
                let az = self.bv("bvand", a.special.clone(), a.payload.clone());
                let bz = self.bv("bvand", b.special.clone(), b.payload.clone());
                let ignored = self.bv("bvor", az, bz);
                let p = self.bv("bvxor", a.payload, b.payload);
                let s = self.bv("bvxor", a.special, b.special);
                let different = self.bv("bvor", p, s);
                let compared = self.bv_not(ignored);
                let mismatch = self.bv("bvand", different, compared);
                let zero = self.bits(a.width, 0);
                Ok(self.eq(mismatch, zero))
            }
            _ => Err(SymbolicError(
                "expected an ordinary case or casez label".into(),
            )),
        }
    }

    pub fn logic_ite(&mut self, guard: BoolTerm, a: Logic, b: Logic) -> Logic {
        assert_eq!((a.width, a.signed), (b.width, b.signed));
        Logic {
            payload: self.ite(guard.clone(), a.payload, b.payload),
            special: self.ite(guard, a.special, b.special),
            ..a
        }
    }

    /// Integral SV ?: uses the ambiguous-condition table (IEEE 1800, 11.4.11).
    /// Only matching known 0/1 bits survive; Z/Z also produces X.
    pub fn conditional(&mut self, condition: Logic, a: Logic, b: Logic) -> Logic {
        assert_eq!((a.width, a.signed), (b.width, b.signed));
        let c = self.truth(condition);
        let yes = self.is_true(c.clone());
        let dp = self.bv("bvxor", a.payload.clone(), b.payload.clone());
        let unknown = self.bv("bvor", a.special.clone(), b.special.clone());
        let special = self.bv("bvor", unknown, dp);
        let known = self.bv_not(special.clone());
        let payload = self.bv("bvand", a.payload.clone(), known);
        let merge = Logic {
            payload,
            special,
            ..a
        };
        let known_result = self.logic_ite(yes, a, b);
        let condition_known = self.is_known(c);
        self.logic_ite(condition_known, known_result, merge)
    }

    pub fn cast_logic(&mut self, a: Logic, ty: &VirType) -> Result<Logic> {
        if !matches!(a.payload.sort(), super::formula::Sort::Bits(_)) {
            return Err(SymbolicError("integral operand required".into()));
        }

        let (width, signed, four) = shape(ty)?;
        let mut payload = self.resize(a.payload, width, a.signed);
        let special = self.resize(a.special, width, a.signed);
        let special = if four {
            special
        } else {
            let known = self.bv_not(special);
            payload = self.bv("bvand", payload, known);
            self.bits(width, 0)
        };
        Ok(Logic {
            payload,
            special,
            width,
            signed,
        })
    }

    pub fn logic_extract(&mut self, a: Logic, high: u32, low: u32) -> Logic {
        Logic {
            payload: self.extract(a.payload, high, low),
            special: self.extract(a.special, high, low),
            width: high - low + 1,
            signed: false,
        }
    }

    pub fn logic_concat(&mut self, a: Logic, b: Logic) -> Logic {
        Logic {
            payload: self.concat(a.payload, b.payload),
            special: self.concat(a.special, b.special),
            width: a.width + b.width,
            signed: false,
        }
    }

    fn bitwise(&mut self, op: BinaryOp, a: Logic, b: Logic) -> Logic {
        // IEEE 1800-2023 11.4.8: either unsigned operand makes the result unsigned.
        let signed = a.signed && b.signed;
        let a1 = self.known_ones(a.clone());
        let b1 = self.known_ones(b.clone());
        let a0 = self.known_zeros(a.clone());
        let b0 = self.known_zeros(b.clone());
        let (ones, zeros) = match op {
            BinaryOp::BitAnd => (self.bv("bvand", a1, b1), self.bv("bvor", a0, b0)),
            BinaryOp::BitOr => (self.bv("bvor", a1, b1), self.bv("bvand", a0, b0)),
            _ => {
                let special = self.bv("bvor", a.special, b.special);
                let known = self.bv_not(special.clone());
                let mut payload = self.bv("bvxor", a.payload, b.payload);
                if op == BinaryOp::BitXnor {
                    payload = self.bv_not(payload);
                }
                let payload = self.bv("bvand", payload, known);
                return Logic {
                    payload,
                    special,
                    signed,
                    ..a
                };
            }
        };
        let known = self.bv("bvor", ones.clone(), zeros);
        Logic {
            payload: ones,
            special: self.bv_not(known),
            signed,
            ..a
        }
    }

    fn unknown_unless(&mut self, known: BoolTerm, value: Logic) -> Logic {
        let x = self.logic_x(value.width, value.signed);
        self.logic_ite(known, value, x)
    }

    pub fn unary_logic(&mut self, op: UnaryOp, a: Logic) -> Result<Logic> {
        if !matches!(a.payload.sort(), super::formula::Sort::Bits(_)) {
            return Err(SymbolicError("integral operand required".into()));
        }

        use UnaryOp::*;
        Ok(match op {
            Plus => a,
            BitwiseNot => {
                let known = self.bv_not(a.special.clone());
                let not = self.bv_not(a.payload);
                Logic {
                    payload: self.bv("bvand", not, known),
                    ..a
                }
            }
            Not => {
                let t = self.truth(a);
                self.unary_logic(BitwiseNot, t)?
            }
            Negate => {
                let known = self.is_known(a.clone());
                let zero = self.bits(a.width, 0);
                let payload = self.bv("bvsub", zero, a.payload);
                let value = Logic {
                    payload,
                    special: self.bits(a.width, 0),
                    ..a
                };
                self.unknown_unless(known, value)
            }
            ReduceOr | ReduceNor => {
                let t = self.truth(a);
                if op == ReduceNor {
                    self.unary_logic(Not, t)?
                } else {
                    t
                }
            }
            ReduceAnd | ReduceNand => {
                let zeros = self.known_zeros(a.clone());
                let has_zero = self.nonzero(zeros, a.width);
                let known = self.is_known(a);
                let one = self.logic_known(1, 1, false);
                let zero = self.logic_known(1, 0, false);
                let x = self.logic_x(1, false);
                let other = self.logic_ite(known, one, x);
                let t = self.logic_ite(has_zero, zero, other);
                if op == ReduceNand {
                    self.unary_logic(Not, t)?
                } else {
                    t
                }
            }
            ReduceXor | ReduceXnor => {
                let mut bit = self.extract(a.payload.clone(), 0, 0);
                for i in 1..a.width {
                    let next = self.extract(a.payload.clone(), i, i);
                    bit = self.bv("bvxor", bit, next);
                }
                if op == ReduceXnor {
                    bit = self.bv_not(bit);
                }
                let value = Logic {
                    payload: bit,
                    special: self.bits(1, 0),
                    width: 1,
                    signed: false,
                };
                let known = self.is_known(a);
                self.unknown_unless(known, value)
            }
        })
    }

    /// IEEE 1800-2023 §11.4.3: the exponent is self-determined; only
    /// the resolved base type determines the result width and signedness.
    fn integral_power(&mut self, base: Logic, exponent: Logic) -> Result<Logic> {
        use num_bigint::BigUint;
        let (width, signed) = (base.width, base.signed);
        if [&base, &exponent]
            .iter()
            .any(|v| matches!(v.special.node(), Node::Bits(mask) if mask.contains('1')))
        {
            return Ok(self.logic_x(width, signed));
        }
        let (Node::Bits(a), Node::Bits(b), Node::Bits(_), Node::Bits(_)) = (
            base.payload.node(),
            exponent.payload.node(),
            base.special.node(),
            exponent.special.node(),
        ) else {
            return Err(SymbolicError(
                "symbolic operands of integral power are not supported".into(),
            ));
        };
        if exponent.signed && b.starts_with('1') {
            // Integer reciprocals truncate to zero except for ±1; 0**(-n) is X.
            if !a.contains('1') {
                return Ok(self.logic_x(width, signed));
            }
            if signed && !a.contains('0') {
                return Ok(if b.ends_with('1') {
                    base
                } else {
                    self.logic_known(width, 1, signed)
                });
            }
            return Ok(self.logic_known(
                width,
                u64::from(a.trim_start_matches('0') == "1"),
                signed,
            ));
        }
        let a = BigUint::parse_bytes(a.as_bytes(), 2).unwrap();
        let b = BigUint::parse_bytes(b.as_bytes(), 2).unwrap();
        let value = a.modpow(&b, &(BigUint::from(1u8) << width));
        Ok(Logic {
            payload: self.binary_literal(format!("{value:0w$b}", w = width as usize)),
            ..base
        })
    }

    pub fn binary_logic(&mut self, op: BinaryOp, a: Logic, b: Logic) -> Result<Logic> {
        if !matches!(a.payload.sort(), super::formula::Sort::Bits(_))
            || !matches!(b.payload.sort(), super::formula::Sort::Bits(_))
        {
            return Err(SymbolicError("integral operand required".into()));
        }

        use BinaryOp::*;
        if op == Power {
            return self.integral_power(a, b);
        }
        if matches!(
            op,
            LogicalAnd | LogicalOr | LogicalImplication | LogicalEquivalence
        ) {
            let mut a = self.truth(a);
            let b = self.truth(b);
            if op == LogicalImplication {
                a = self.unary_logic(UnaryOp::Not, a)?;
            }
            return Ok(self.bitwise(
                match op {
                    LogicalAnd => BitAnd,
                    LogicalOr | LogicalImplication => BitOr,
                    _ => BitXnor,
                },
                a,
                b,
            ));
        }
        if matches!(
            op,
            LogicalShiftLeft | LogicalShiftRight | ArithmeticShiftLeft | ArithmeticShiftRight
        ) {
            let width = a.width.max(b.width);
            let signed = op == ArithmeticShiftRight && a.signed;
            let p = self.resize(a.payload, width, signed);
            let s = self.resize(a.special, width, signed);
            let count = self.resize(b.payload.clone(), width, false);
            let shift = match op {
                LogicalShiftLeft | ArithmeticShiftLeft => "bvshl",
                ArithmeticShiftRight if signed => "bvashr",
                _ => "bvlshr",
            };
            let p = self.bv(shift, p, count.clone());
            let s = self.bv(shift, s, count);
            let result = Logic {
                payload: self.resize(p, a.width, false),
                special: self.resize(s, a.width, false),
                ..a
            };
            let known = self.is_known(b);
            return Ok(self.unknown_unless(known, result));
        }
        if a.width != b.width {
            return Err(SymbolicError(format!(
                "unresolved operand widths for {op:?}"
            )));
        }
        if matches!(op, BitAnd | BitOr | BitXor | BitXnor) {
            return Ok(self.bitwise(op, a, b));
        }
        let ak = self.is_known(a.clone());
        let bk = self.is_known(b.clone());
        let known = self.and(ak, bk);
        if matches!(op, CaseEqual | CaseNotEqual) {
            let mut same = self.same_value(a, b);
            if op == CaseNotEqual {
                same = self.not(same);
            }
            return Ok(self.logic_from_bool(same));
        }
        if matches!(op, Equal | NotEqual | WildcardEqual | WildcardNotEqual) {
            let unknowns = self.bv("bvor", a.special.clone(), b.special.clone());
            let known_bits = self.bv_not(unknowns);
            let diff = self.bv("bvxor", a.payload, b.payload);
            let diff = self.bv("bvand", diff, known_bits);
            let mismatch = self.nonzero(diff, a.width);
            let fully_known = if matches!(op, WildcardEqual | WildcardNotEqual) {
                let cared = self.bv_not(b.special);
                let uncertain = self.bv("bvand", a.special, cared);
                let zero = self.bits(a.width, 0);
                self.eq(uncertain, zero)
            } else {
                known
            };
            let zero = self.logic_known(1, 0, false);
            let one = self.logic_known(1, 1, false);
            let x = self.logic_x(1, false);
            let maybe = self.logic_ite(fully_known, one, x);
            let result = self.logic_ite(mismatch, zero, maybe);
            return if matches!(op, NotEqual | WildcardNotEqual) {
                self.unary_logic(UnaryOp::Not, result)
            } else {
                Ok(result)
            };
        }
        let signed = a.signed && b.signed;
        if matches!(op, Less | LessEqual | Greater | GreaterEqual) {
            let cmp = match (op, signed) {
                (Less, true) => "bvslt",
                (Less, false) => "bvult",
                (LessEqual, true) => "bvsle",
                (LessEqual, false) => "bvule",
                (Greater, true) => "bvsgt",
                (Greater, false) => "bvugt",
                (GreaterEqual, true) => "bvsge",
                _ => "bvuge",
            };
            let cmp = self.bv_compare(cmp, a.payload, b.payload);
            let value = self.logic_from_bool(cmp);
            return Ok(self.unknown_unless(known, value));
        }
        let smt = match op {
            Add => "bvadd",
            Subtract => "bvsub",
            Multiply => "bvmul",
            Divide if signed => "bvsdiv",
            Divide => "bvudiv",
            Modulo if signed => "bvsrem",
            Modulo => "bvurem",
            _ => {
                return Err(SymbolicError(format!(
                    "unsupported symbolic operator {op:?}"
                )));
            }
        };
        let known = if matches!(op, Divide | Modulo) {
            let nonzero = self.nonzero(b.payload.clone(), b.width);
            self.and(known, nonzero)
        } else {
            known
        };
        let value = Logic {
            payload: self.bv(smt, a.payload, b.payload),
            special: self.bits(a.width, 0),
            // Preserve the result type as well as the operator choice (11.8.1).
            signed,
            ..a
        };
        Ok(self.unknown_unless(known, value))
    }
}
