use super::{Formula, Predicate};

impl Predicate {
    fn or(items: Vec<Self>) -> Self {
        Self::boolean(items, false)
    }

    fn and(items: Vec<Self>) -> Self {
        Self::boolean(items, true)
    }

    fn boolean(items: Vec<Self>, conjunction: bool) -> Self {
        let mut out = Vec::new();
        for item in items {
            match item {
                Self::Or(items) if !conjunction => out.extend(items),
                Self::And(items) if conjunction => out.extend(items),
                item => out.push(item),
            }
        }
        if out.len() == 1 {
            out.pop().unwrap()
        } else if conjunction {
            Self::And(out)
        } else {
            Self::Or(out)
        }
    }

    pub fn negated(&self) -> Self {
        match self {
            Self::Source {
                expression,
                negated,
            } => Self::Source {
                expression: *expression,
                negated: !negated,
            },
            Self::And(items) => Self::Or(items.iter().map(Self::negated).collect()),
            Self::Or(items) => Self::And(items.iter().map(Self::negated).collect()),
            Self::Next { cycles, operand } => Self::Next {
                cycles: *cycles,
                operand: Box::new(operand.negated()),
            },
        }
    }
}

impl Formula {
    /// Whether no prefix-sensitive temporal structure remains.
    pub fn is_acceptance(&self) -> bool {
        match self {
            Self::InfinitelyOften(_) | Self::EventuallyAlways(_) => true,
            Self::And(items) | Self::Or(items) => items.iter().all(Self::is_acceptance),
            _ => false,
        }
    }

    /// Complement a normalized infinite-trace formula, e.g. to describe bad runs.
    /// This does not negate the property's external cancellation envelope.
    pub fn negated(&self) -> Self {
        match self {
            Self::Finite(p) => Self::Finite(p.negated()),
            Self::And(items) => Self::or(items.iter().map(Self::negated).collect()),
            Self::Or(items) => Self::and(items.iter().map(Self::negated).collect()),
            Self::InfinitelyOften(p) => Self::EventuallyAlways(p.negated()),
            Self::EventuallyAlways(p) => Self::InfinitelyOften(p.negated()),
            Self::Eventually(p) => Self::always(p.negated()),
            Self::Always(p) => Self::eventually(p.negated()),
            Self::Next { cycles, operand } => Self::next(*cycles, operand.negated()),
        }
    }

    pub(super) fn and(items: Vec<Self>) -> Self {
        Self::boolean(items, true)
    }
    pub(super) fn or(items: Vec<Self>) -> Self {
        Self::boolean(items, false)
    }

    fn boolean(items: Vec<Self>, conjunction: bool) -> Self {
        let mut out = Vec::new();
        for item in items {
            match item {
                Self::And(items) if conjunction => out.extend(items),
                Self::Or(items) if !conjunction => out.extend(items),
                item => out.push(item),
            }
        }
        if out.len() == 1 {
            return out.pop().unwrap();
        }
        if out.iter().all(|f| matches!(f, Self::Finite(_))) {
            let predicates = out
                .into_iter()
                .map(|f| {
                    let Self::Finite(p) = f else { unreachable!() };
                    p
                })
                .collect();
            return Self::Finite(if conjunction {
                Predicate::And(predicates)
            } else {
                Predicate::Or(predicates)
            });
        }
        // GF a | GF b = GF(a | b); dually FG a & FG b = FG(a & b).
        // Do not merge GF conjunctions or FG disjunctions: their witnesses
        // need not coincide or settle on one disjunct, respectively.
        let mut grouped = Vec::new();
        let mut rest = Vec::new();
        for item in out {
            match item {
                Self::InfinitelyOften(p) if !conjunction => grouped.push(p),
                Self::EventuallyAlways(p) if conjunction => grouped.push(p),
                item => rest.push(item),
            }
        }
        if !grouped.is_empty() {
            rest.push(if conjunction {
                Self::EventuallyAlways(Predicate::and(grouped))
            } else {
                Self::InfinitelyOften(Predicate::or(grouped))
            });
        }
        if rest.len() == 1 {
            rest.pop().unwrap()
        } else if conjunction {
            Self::And(rest)
        } else {
            Self::Or(rest)
        }
    }

    pub(super) fn next(cycles: u32, operand: Self) -> Self {
        if cycles == 0 || operand.is_acceptance() {
            return operand;
        }
        match operand {
            Self::Finite(p) => Self::Finite(Predicate::Next {
                cycles,
                operand: Box::new(p),
            }),
            // X commutes with F/G on infinite sampling traces, not with aborts.
            Self::Eventually(p) => Self::eventually(Self::next(cycles, *p)),
            Self::Always(p) => Self::always(Self::next(cycles, *p)),
            p => Self::Next {
                cycles,
                operand: Box::new(p),
            },
        }
    }

    pub(super) fn eventually(operand: Self) -> Self {
        if operand.is_acceptance() {
            return operand;
        }
        match operand {
            Self::Eventually(p) => Self::Eventually(p),
            Self::Always(p) => Self::limit(*p, false),
            Self::Or(items) => Self::or(items.into_iter().map(Self::eventually).collect()),
            p => Self::Eventually(Box::new(p)),
        }
    }

    pub(super) fn always(operand: Self) -> Self {
        if operand.is_acceptance() {
            return operand;
        }
        match operand {
            Self::Always(p) => Self::Always(p),
            Self::Eventually(p) => Self::limit(*p, true),
            Self::And(items) => Self::and(items.into_iter().map(Self::always).collect()),
            p => Self::Always(Box::new(p)),
        }
    }

    /// Normalize GF (recurrence) or its FG dual without distributing a general
    /// Boolean product. In particular, GF(p & q) is NOT GF p & GF q.
    fn limit(operand: Self, recurrence: bool) -> Self {
        if operand.is_acceptance() {
            return operand;
        }
        match operand {
            p @ (Self::InfinitelyOften(_) | Self::EventuallyAlways(_)) => p,
            Self::Finite(p) => Self::finite_limit(p, recurrence),
            Self::Eventually(p) => Self::limit(*p, true),
            Self::Always(p) => Self::limit(*p, false),
            Self::Next { operand, .. } => Self::limit(*operand, recurrence),
            Self::And(items) if !recurrence => {
                Self::and(items.into_iter().map(|p| Self::limit(p, false)).collect())
            }
            Self::Or(items) if recurrence => {
                Self::or(items.into_iter().map(|p| Self::limit(p, true)).collect())
            }
            Self::And(items) | Self::Or(items) => {
                // GF(a & F b) = GF a & GF b; GF(a & G b) = GF a & FG b.
                // The dual identities handle FG(a | G b) and FG(a | F b).
                let mut pulled = Vec::new();
                let mut rest = Vec::new();
                for item in items {
                    match item {
                        Self::Eventually(p) => pulled.push(Self::limit(*p, true)),
                        Self::Always(p) => pulled.push(Self::limit(*p, false)),
                        p if p.is_acceptance() => pulled.push(p),
                        p => rest.push(p),
                    }
                }
                if !rest.is_empty() {
                    let rest = Self::boolean(rest, recurrence);
                    pulled.push(match rest {
                        Self::Finite(p) => Self::finite_limit(p, recurrence),
                        p => Self::residual_limit(p, recurrence),
                    });
                }
                Self::boolean(pulled, recurrence)
            }
        }
    }

    fn finite_limit(predicate: Predicate, recurrence: bool) -> Self {
        match predicate {
            Predicate::Next { operand, .. } => Self::finite_limit(*operand, recurrence),
            Predicate::Or(items) if recurrence => Self::or(
                items
                    .into_iter()
                    .map(|p| Self::finite_limit(p, true))
                    .collect(),
            ),
            Predicate::And(items) if !recurrence => Self::and(
                items
                    .into_iter()
                    .map(|p| Self::finite_limit(p, false))
                    .collect(),
            ),
            p if recurrence => Self::InfinitelyOften(p),
            p => Self::EventuallyAlways(p),
        }
    }

    fn residual_limit(operand: Self, recurrence: bool) -> Self {
        if recurrence {
            Self::Always(Box::new(Self::Eventually(Box::new(operand))))
        } else {
            Self::Eventually(Box::new(Self::Always(Box::new(operand))))
        }
    }
}
