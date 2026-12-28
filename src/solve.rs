//! A small prover for linear integer arithmetic.
//!
//! It looks for a contradiction between the known facts and the opposite of
//! the goal: split on `or`, then eliminate variables (Fourier-Motzkin with
//! integer rounding). Any doubt (overflow, too many cases) counts as "not proved".

use std::collections::{BTreeMap, BTreeSet, HashMap};

/// `sum(coefficient * variable) + k`
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default, PartialOrd, Ord)]
pub struct Lin {
    pub c: BTreeMap<usize, i128>,
    pub k: i128,
}

/// Give up long before the 128-bit limit, so later negations are safe.
fn small(x: Option<i128>) -> Option<i128> {
    x.filter(|x| x.unsigned_abs() < 1 << 120)
}

impl Lin {
    pub fn num(k: i128) -> Lin {
        Lin { c: BTreeMap::new(), k }
    }
    pub fn var(v: usize) -> Lin {
        Lin { c: BTreeMap::from([(v, 1)]), k: 0 }
    }
    pub fn scale(&self, m: i128) -> Option<Lin> {
        let mut c = BTreeMap::new();
        if m != 0 {
            for (v, x) in &self.c {
                c.insert(*v, small(x.checked_mul(m))?);
            }
        }
        Some(Lin { c, k: small(self.k.checked_mul(m))? })
    }
    pub fn add(&self, o: &Lin) -> Option<Lin> {
        let mut r = self.clone();
        r.k = small(r.k.checked_add(o.k))?;
        for (v, x) in &o.c {
            let n = small(r.c.get(v).copied().unwrap_or(0).checked_add(*x))?;
            if n == 0 {
                r.c.remove(v);
            } else {
                r.c.insert(*v, n);
            }
        }
        Some(r)
    }
    pub fn sub(&self, o: &Lin) -> Option<Lin> {
        self.add(&o.scale(-1)?)
    }
    /// The same `self <= 0`, divided by what the coefficients share.
    fn tight(mut self) -> Lin {
        let g = self.c.values().fold(0, |a, b| gcd(a, b.unsigned_abs()));
        if g > 1 {
            let g = g as i128;
            self.c.values_mut().for_each(|x| *x /= g);
            // sum + k <= 0 with sum a multiple of g: round k up.
            self.k = -((-self.k).div_euclid(g));
        }
        self
    }
}

fn gcd(a: u128, b: u128) -> u128 {
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum F {
    True,
    False,
    /// `lin <= 0`
    Le(Lin),
    /// A bool that is known only by name.
    B(usize, bool),
    And(Vec<F>),
    Or(Vec<F>),
    /// Nothing is known, not even that it equals itself.
    Unknown,
}

impl F {
    pub fn not(&self) -> F {
        match self {
            F::True => F::False,
            F::False => F::True,
            // not (l <= 0)  is  1 - l <= 0
            F::Le(l) => l.scale(-1).and_then(|l| l.add(&Lin::num(1))).map_or(F::Unknown, F::Le),
            F::B(v, p) => F::B(*v, !p),
            F::And(v) => F::Or(v.iter().map(F::not).collect()),
            F::Or(v) => F::And(v.iter().map(F::not).collect()),
            F::Unknown => F::Unknown,
        }
    }
    pub fn le(a: &Lin, b: &Lin) -> F {
        a.sub(b).map_or(F::Unknown, F::Le)
    }
    pub fn lt(a: &Lin, b: &Lin) -> F {
        a.add(&Lin::num(1)).map_or(F::Unknown, |a| F::le(&a, b))
    }
    pub fn eq(a: &Lin, b: &Lin) -> F {
        F::And(vec![F::le(a, b), F::le(b, a)])
    }
}

pub struct Solver {
    /// Range of each variable, if it has one.
    pub bounds: Vec<Option<(i128, i128)>>,
    fuel: usize,
}

impl Solver {
    pub fn new() -> Solver {
        Solver { bounds: vec![], fuel: 0 }
    }
    pub fn fresh(&mut self, b: Option<(i128, i128)>) -> usize {
        self.bounds.push(b);
        self.bounds.len() - 1
    }

    pub fn proves(&mut self, facts: &[F], goal: &F) -> bool {
        match goal {
            F::True => return true,
            F::And(v) => return v.iter().all(|g| self.proves(facts, g)),
            _ => {}
        }
        self.fuel = 300;
        // The newest facts are the most likely to matter, so they are split first.
        let mut todo: Vec<F> = facts.to_vec();
        todo.push(goal.not());
        self.refute(todo, vec![], vec![], BTreeMap::new())
    }

    /// Whether `todo`, `ors`, `le` and `bools` contradict each other.
    fn refute(&mut self, mut todo: Vec<F>, mut ors: Vec<Vec<F>>, mut le: Vec<Lin>, mut bools: BTreeMap<usize, bool>) -> bool {
        if self.fuel == 0 {
            return false;
        }
        self.fuel -= 1;
        while let Some(f) = todo.pop() {
            match f {
                // Leaving a fact out can only make a proof harder.
                F::True | F::Unknown => {}
                F::False => return true,
                F::Le(l) => le.push(l),
                F::B(v, p) => {
                    if *bools.entry(v).or_insert(p) != p {
                        return true;
                    }
                }
                F::And(v) => todo.extend(v),
                F::Or(v) if v.len() == 1 => todo.extend(v),
                F::Or(v) => ors.push(v),
            }
        }
        if self.no_solution(&le) {
            return true;
        }
        if ors.is_empty() {
            return false;
        }
        let split = ors.remove(0);
        split.into_iter().all(|f| self.refute(vec![f], ors.clone(), le.clone(), bools.clone()))
    }

    fn no_solution(&self, le: &[Lin]) -> bool {
        self.eliminate(le).unwrap_or(false)
    }

    /// `Some(true)`: no integers satisfy all `l <= 0`. `None`: gave up.
    fn eliminate(&self, le: &[Lin]) -> Option<bool> {
        let vars: BTreeSet<usize> = le.iter().flat_map(|l| l.c.keys().copied()).collect();
        let mut rows: HashMap<BTreeMap<usize, i128>, i128> = HashMap::new();
        // Keep the strongest row for each left side; `true` on contradiction.
        fn put(rows: &mut HashMap<BTreeMap<usize, i128>, i128>, l: Lin) -> bool {
            let l = l.tight();
            if l.c.is_empty() {
                return l.k > 0;
            }
            let k = rows.entry(l.c).or_insert(l.k);
            *k = (*k).max(l.k);
            false
        }
        for v in &vars {
            if let Some((lo, hi)) = self.bounds[*v] {
                let x = Lin::var(*v);
                put(&mut rows, x.add(&Lin::num(-hi))?);
                put(&mut rows, x.scale(-1)?.add(&Lin::num(lo))?);
            }
        }
        for l in le {
            if put(&mut rows, l.clone()) {
                return Some(true);
            }
        }
        let mut left = vars;
        while !left.is_empty() {
            // An equality with a coefficient of 1 removes its variable exactly.
            let eq = rows.iter().find_map(|(c, k)| {
                let v = c.iter().find(|(_, x)| x.abs() == 1).map(|(v, _)| *v)?;
                let neg: BTreeMap<_, _> = c.iter().map(|(v, x)| (*v, -x)).collect();
                (rows.get(&neg) == Some(&k.checked_neg()?)).then(|| (v, Lin { c: c.clone(), k: *k }))
            });
            if let Some((v, e)) = eq {
                left.remove(&v);
                let mut next = HashMap::new();
                for (c, k) in rows {
                    let l = Lin { c, k };
                    let l = match l.c.get(&v) {
                        Some(x) => l.sub(&e.scale(x.checked_mul(e.c[&v])?)?)?,
                        None => l,
                    };
                    if put(&mut next, l) {
                        return Some(true);
                    }
                }
                rows = next;
                continue;
            }
            let cost = |v: usize| {
                let (p, n) = rows.keys().filter_map(|c| c.get(&v)).fold((0usize, 0usize), |(p, n), x| if *x > 0 { (p + 1, n) } else { (p, n + 1) });
                p * n
            };
            let v = left.iter().copied().min_by_key(|v| cost(*v))?;
            left.remove(&v);
            let (mut pos, mut neg, mut next) = (vec![], vec![], HashMap::new());
            for (c, k) in rows {
                match c.get(&v).copied() {
                    None => {
                        next.insert(c, k);
                    }
                    Some(x) if x > 0 => pos.push((x, Lin { c, k })),
                    Some(x) => neg.push((-x, Lin { c, k })),
                }
            }
            if next.len() + pos.len() * neg.len() > 600 {
                return None;
            }
            for (a, p) in &pos {
                for (b, n) in &neg {
                    if put(&mut next, p.scale(*b)?.add(&n.scale(*a)?)?) {
                        return Some(true);
                    }
                }
            }
            rows = next;
        }
        Some(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Compare the prover with trying every value in a small box.
    #[test]
    fn never_proves_something_false() {
        let mut seed = 7u64;
        let mut rnd = |n: u64| {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 33) % n
        };
        let (mut proved, mut wrong) = (0, 0);
        for _ in 0..4000 {
            let mut s = Solver::new();
            (0..3).for_each(|_| {
                s.fresh(Some((-4, 4)));
            });
            let mut atom = || {
                let mut l = Lin::num(rnd(13) as i128 - 6);
                for v in 0..3 {
                    l = l.add(&Lin::var(v).scale(rnd(7) as i128 - 3).unwrap()).unwrap();
                }
                F::Le(l)
            };
            let facts = vec![atom(), F::Or(vec![atom(), atom()]), F::Or(vec![F::And(vec![atom(), atom()]), atom()])];
            let goal = F::Or(vec![atom(), atom()]);
            fn holds(f: &F, x: &[i128]) -> bool {
                match f {
                    F::Le(l) => l.c.iter().map(|(v, c)| c * x[*v]).sum::<i128>() + l.k <= 0,
                    F::And(v) => v.iter().all(|f| holds(f, x)),
                    F::Or(v) => v.iter().any(|f| holds(f, x)),
                    _ => unreachable!(),
                }
            }
            let truth = (0..729).all(|n| {
                let x = [n % 9 - 4, n / 9 % 9 - 4, n / 81 - 4];
                !facts.iter().all(|f| holds(f, &x)) || holds(&goal, &x)
            });
            if s.proves(&facts, &goal) {
                proved += 1;
                wrong += usize::from(!truth);
            }
        }
        assert_eq!(wrong, 0);
        assert!(proved > 200, "the test should exercise real proofs, got {proved}");
    }

    #[test]
    fn overflow_is_not_a_proof() {
        let mut s = Solver::new();
        let (v, w) = (s.fresh(None), s.fresh(None));
        let big = Lin { c: BTreeMap::from([(v, i128::MAX), (w, i128::MAX - 1)]), k: i128::MAX };
        // Does not follow (w may be negative), and must not wrap into a yes.
        assert!(!s.proves(&[F::Le(big.clone())], &F::Le(Lin::var(v))));
        assert_eq!(big.scale(3), None);
    }
}
