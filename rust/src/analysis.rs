//! Analysis of the PheroHash permutation (not part of the specification).
//!
//! * **Diffusion**: structural (which cells can depend on which, ignoring
//!   cancellation) and empirical (avalanche), forwards and backwards.
//! * **Trail search**: a beam search for light differential and linear
//!   trails. It finds trails, so its weights are upper bounds on the
//!   lightest trail; the proven lower bounds are in [`crate::wide`]. A found
//!   trail lighter than the proven bound would mean a bug.
//!
//! κ acts on 8-cell columns, so one round's nonlinear layer splits into 64
//! independent columns with exact difference and correlation tables.

use crate::{
    MIX_INV, ROWS, State, kappa_ring, mix, mix_with, round, round_inverse, shift, shift_inverse,
    wide,
};
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::prelude::rust_2024::*;
use std::{cmp::Reverse, vec};

/// Trail weight at which a trail is useless to an attacker: the state width.
pub const TRAIL_TARGET: f64 = 512.0;

/// The linear layer: shift then mix.
pub fn linear(s: &mut State) {
    shift(s);
    mix(s);
}

/// Inverse of [`linear`].
pub fn linear_inv(s: &mut State) {
    mix_with(s, &MIX_INV);
    shift_inverse(s);
}

/// Transpose of [`linear`]: `<u, L x> = <L^T u, x>`. Linear masks travel
/// backwards through a round by this map.
pub fn linear_t(s: &mut State) {
    wide::apply(&wide::mats().tr, s);
}

/// xorshift64, so tests and sampling need no dependencies.
pub fn next_rand(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

fn all_full(deps: &[[u64; 8]]) -> bool {
    deps.iter().all(|d| d.iter().all(|&w| w == u64::MAX))
}

fn or(x: &[u64; 8], y: &[u64; 8]) -> [u64; 8] {
    core::array::from_fn(|w| x[w] | y[w])
}

/// Propagate dependency sets through a matrix: output `o` depends on the
/// union of the sets of the inputs in row `o`.
fn through(m: &wide::Matrix, deps: &[[u64; 8]]) -> Vec<[u64; 8]> {
    m.iter()
        .map(|row| {
            let mut acc = [0u64; 8];
            for k in 0..512 {
                if (row[k / 64] >> (k % 64)) & 1 == 1 {
                    acc = or(&acc, &deps[k]);
                }
            }
            acc
        })
        .collect()
}

/// Through κ: a cell reads 5 cells of its column (κ⁻¹ reads all 8).
fn through_kappa(deps: &[[u64; 8]], inverse: bool) -> Vec<[u64; 8]> {
    (0..512)
        .map(|c| {
            let (i, j) = (c / 64, c % 64);
            let reach = if inverse { 8 } else { 5 };
            (0..reach).fold([0u64; 8], |acc, d| {
                or(&acc, &deps[((i + d) % ROWS) * 64 + j])
            })
        })
        .collect()
}

fn unit_deps() -> Vec<[u64; 8]> {
    (0..512)
        .map(|c| {
            let mut d = [0u64; 8];
            d[c / 64] = 1 << (c % 64);
            d
        })
        .collect()
}

/// Rounds until every output cell may depend on every input cell, forwards.
pub fn diffusion_rounds(max: usize) -> Option<usize> {
    let mut deps = unit_deps();
    for r in 0..max {
        deps = through(&wide::mats().fwd, &through_kappa(&deps, false));
        if all_full(&deps) {
            return Some(r + 1);
        }
    }
    None
}

/// The same through P⁻¹.
pub fn diffusion_rounds_inv(max: usize) -> Option<usize> {
    let mut deps = unit_deps();
    for r in 0..max {
        deps = through_kappa(&through(&wide::mats().inv, &deps), true);
        if all_full(&deps) {
            return Some(r + 1);
        }
    }
    None
}

/// Count, over `samples` random states, how often flipping input cell `i`
/// flips output cell `o` after `run`; entry `i * 512 + o`.
fn flip_counts(samples: usize, seed: &mut u64, run: impl Fn(State) -> State) -> Vec<u32> {
    let mut count = vec![0u32; 512 * 512];
    for _ in 0..samples {
        let x: State = core::array::from_fn(|_| next_rand(seed));
        let y = run(x);
        for i in 0..512 {
            let mut x2 = x;
            x2[i / 64] ^= 1 << (i % 64);
            let y2 = run(x2);
            for row in 0..ROWS {
                let mut d = y[row] ^ y2[row];
                while d != 0 {
                    count[i * 512 + row * 64 + d.trailing_zeros() as usize] += 1;
                    d &= d - 1;
                }
            }
        }
    }
    count
}

fn balanced(c: &[u32], samples: usize) -> bool {
    let (lo, hi) = (samples as u32 / 4, 3 * samples as u32 / 4);
    c.iter().all(|&x| (lo..=hi).contains(&x))
}

/// Strict avalanche, forwards: the fewest rounds after which, over
/// `samples` random states, flipping any input bit flips every output bit
/// with frequency in [0.25, 0.75].
pub fn avalanche_rounds(max: usize, samples: usize, seed: u64) -> Option<usize> {
    let mut seed = seed | 1;
    (1..=max).find(|&r| {
        let c = flip_counts(samples, &mut seed, |mut s| {
            (0..r).for_each(|t| round(&mut s, t));
            s
        });
        balanced(&c, samples)
    })
}

/// The same backwards, through the last `r` rounds of P⁻¹.
pub fn avalanche_rounds_inv(max: usize, samples: usize, seed: u64) -> Option<usize> {
    let mut seed = seed | 1;
    (1..=max).find(|&r| {
        let c = flip_counts(samples, &mut seed, |mut s| {
            (crate::ROUNDS - r..crate::ROUNDS)
                .rev()
                .for_each(|t| round_inverse(&mut s, t));
            s
        });
        balanced(&c, samples)
    })
}

// ---------------------------------------------------------------------------
// Trail search.
// ---------------------------------------------------------------------------

/// Entries kept per active column.
const PER_COLUMN: usize = 12;

/// One active column's options: whole-state masks with their weights.
type Segment = Vec<(State, f64)>;

/// Exact κ tables for one 8-cell column, as (other side, weight) lists
/// sorted lightest first, and a beam search over them.
pub struct Searcher {
    /// Differential: input difference → output differences, weight `-log2 p`.
    ddt: Vec<Vec<(u8, f64)>>,
    /// Linear: output mask → input masks, weight `-2 log2 |c|`.
    lat: Vec<Vec<(u8, f64)>>,
}

impl Default for Searcher {
    fn default() -> Self {
        Self::new()
    }
}

impl Searcher {
    pub fn new() -> Self {
        let sort = |mut v: Vec<(u8, f64)>| {
            v.sort_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)));
            v
        };
        let mut ddt = vec![Vec::new(); 256];
        let mut lat = vec![Vec::new(); 256];
        for a in 1..256u64 {
            let mut count = [0u32; 256];
            for x in 0..256u64 {
                count[(kappa_ring(x, 8) ^ kappa_ring(x ^ a, 8)) as usize] += 1;
            }
            ddt[a as usize] = sort(
                (0..256)
                    .filter(|&o| count[o] > 0)
                    .map(|o| (o as u8, 8.0 - (count[o] as f64).log2()))
                    .collect(),
            );
            // Here `a` is an output mask; correlations with every input mask.
            lat[a as usize] = sort(
                (0..256u64)
                    .filter_map(|m| {
                        let c: i32 = (0..256u64)
                            .map(|x| {
                                if ((m & x) ^ (a & kappa_ring(x, 8))).count_ones() % 2 == 0 {
                                    1
                                } else {
                                    -1
                                }
                            })
                            .sum();
                        (c != 0).then(|| (m as u8, 2.0 * (8.0 - (c.unsigned_abs() as f64).log2())))
                    })
                    .collect(),
            );
        }
        Searcher { ddt, lat }
    }

    /// One segment per active column of `s`, from `table`.
    fn segments(table: &[Vec<(u8, f64)>], s: &State) -> Vec<Segment> {
        (0..64)
            .filter_map(|j| {
                let a = (0..ROWS).fold(0u8, |acc, i| acc | ((((s[i] >> j) & 1) as u8) << i));
                (a != 0).then(|| {
                    table[a as usize]
                        .iter()
                        .take(PER_COLUMN)
                        .map(|&(o, w)| (core::array::from_fn(|i| (((o >> i) & 1) as u64) << j), w))
                        .collect()
                })
            })
            .collect()
    }

    /// Beam search. Differential trails run forwards from sparse κ input
    /// differences; linear trails run backwards from sparse κ output masks.
    /// Returns the lightest weight found for 1, 2, ..., `rounds` rounds.
    pub fn trails(
        &self,
        linear_trails: bool,
        rounds: usize,
        beam: usize,
        branch: usize,
    ) -> Vec<f64> {
        let table = if linear_trails { &self.lat } else { &self.ddt };
        let mut level = seeds();
        let mut best = Vec::new();
        for _ in 0..rounds {
            let mut next: HashMap<State, f64> = HashMap::new();
            let mut lightest = f64::INFINITY;
            for (s, w) in &level {
                for (mut o, dw) in combine(Self::segments(table, s), branch) {
                    let w = w + dw;
                    lightest = lightest.min(w);
                    if linear_trails {
                        linear_t(&mut o)
                    } else {
                        linear(&mut o)
                    }
                    let e = next.entry(canonical(&o)).or_insert(f64::INFINITY);
                    *e = e.min(w);
                }
            }
            best.push(lightest);
            level = prune(next, beam);
        }
        best
    }
}

/// Up to `k` lightest ways to pick one entry from each segment.
fn combine(segs: Vec<Segment>, k: usize) -> Vec<(State, f64)> {
    let cost = |idx: &[usize]| idx.iter().zip(&segs).map(|(&t, s)| s[t].1).sum::<f64>();
    let key = |w: f64| (w * 1e6) as u64;
    let mut heap = BinaryHeap::new();
    let mut seen = HashSet::new();
    let first = vec![0usize; segs.len()];
    heap.push(Reverse((key(cost(&first)), first.clone())));
    seen.insert(first);
    let mut out = Vec::new();
    while let Some(Reverse((_, idx))) = heap.pop() {
        let mut m = [0u64; ROWS];
        for (&t, s) in idx.iter().zip(&segs) {
            for i in 0..ROWS {
                m[i] |= s[t].0[i];
            }
        }
        out.push((m, cost(&idx)));
        if out.len() == k {
            break;
        }
        for p in 0..idx.len() {
            if idx[p] + 1 < segs[p].len() {
                let mut n = idx.clone();
                n[p] += 1;
                if seen.insert(n.clone()) {
                    heap.push(Reverse((key(cost(&n)), n)));
                }
            }
        }
    }
    out
}

/// Every one- and two-bit state, up to symmetry, at weight 0.
fn seeds() -> HashMap<State, f64> {
    let mut level = HashMap::new();
    for c in 0..512 {
        let mut s = [0u64; ROWS];
        s[c / 64] = 1 << (c % 64);
        level.insert(canonical(&s), 0.0);
        for c2 in c + 1..512 {
            let mut t = s;
            t[c2 / 64] |= 1 << (c2 % 64);
            level.insert(canonical(&t), 0.0);
        }
    }
    level
}

/// The `beam` lightest states.
fn prune(next: HashMap<State, f64>, beam: usize) -> HashMap<State, f64> {
    let mut v: Vec<(State, f64)> = next.into_iter().collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)));
    v.truncate(beam);
    v.into_iter().collect()
}

/// Smallest of the 8 rotations of all rows by a multiple of 8 columns: the
/// only rotations that every step except the round constants commutes with.
fn canonical(s: &State) -> State {
    (0..8)
        .map(|k| core::array::from_fn(|i| s[i].rotate_right(8 * k)))
        .min()
        .unwrap()
}

/// Whether rotating every row by `k` commutes with the linear layer.
pub fn rotation_symmetry(k: u32) -> bool {
    let mut seed = 99;
    (0..20).all(|_| {
        let x: State = core::array::from_fn(|_| next_rand(&mut seed));
        let (mut a, mut b) = (x, x.map(|w| w.rotate_right(k)));
        linear(&mut a);
        linear(&mut b);
        a.map(|w| w.rotate_right(k)) == b
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bounds::{COLUMN_DIFF_BITS, COLUMN_LIN_BITS};

    /// [`canonical`] is sound only for rotations by multiples of 8.
    #[test]
    fn symmetry_is_rotation_by_8() {
        assert!(rotation_symmetry(8));
        assert!(!rotation_symmetry(1));
    }

    #[test]
    fn linear_inverse_and_transpose() {
        let mut seed = 5;
        let dot = |a: &State, b: &State| {
            a.iter()
                .zip(b)
                .map(|(x, y)| (x & y).count_ones())
                .sum::<u32>()
                % 2
        };
        for _ in 0..50 {
            let x: State = core::array::from_fn(|_| next_rand(&mut seed));
            let u: State = core::array::from_fn(|_| next_rand(&mut seed));
            let mut lx = x;
            linear(&mut lx);
            let mut back = lx;
            linear_inv(&mut back);
            assert_eq!(back, x);
            let mut ltu = u;
            linear_t(&mut ltu);
            assert_eq!(dot(&u, &lx), dot(&ltu, &x));
        }
    }

    #[test]
    fn column_tables_have_the_known_extremes() {
        let s = Searcher::new();
        let min_diff = (1..256)
            .map(|a| s.ddt[a][0].1)
            .fold(f64::INFINITY, f64::min);
        let min_lin = (1..256)
            .map(|a| s.lat[a][0].1)
            .fold(f64::INFINITY, f64::min);
        assert!((min_diff - COLUMN_DIFF_BITS).abs() < 1e-9);
        assert!((min_lin - COLUMN_LIN_BITS).abs() < 1e-9);
    }

    /// Nothing the search finds may beat the proven bound.
    #[test]
    fn search_respects_proven_bounds() {
        let s = Searcher::new();
        for (lin, bits) in [(false, COLUMN_DIFF_BITS), (true, COLUMN_LIN_BITS)] {
            for (r, w) in s.trails(lin, 3, 50, 8).iter().enumerate() {
                assert!(
                    *w + 1e-9 >= wide::min_active(r + 1) as f64 * bits,
                    "round {} weight {w}",
                    r + 1
                );
            }
        }
    }
}
