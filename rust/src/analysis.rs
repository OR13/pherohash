//! Design-space analysis used by the hill-climb (`examples/score.rs`).
//!
//! Nothing here is part of the specification. It scores a variant of the
//! permutation, described by [`Params`], on three things:
//!
//! * **diffusion**: the number of rounds until every output bit can depend on
//!   every input bit (a structural upper bound that ignores cancellation);
//! * **differential trails**: the lightest trails a beam search finds over
//!   1 to `max_rounds` rounds. Each round's weight through κ is exact for the
//!   differences it handles, but the search is not exhaustive, so the result
//!   is an *upper* bound on the lightest trail, not a proof;
//! * an **objective** that turns those into a recommended round count.
//!
//! Round constants do not affect differences, so they play no part here.

use crate::{
    kappa_columns, kappa_columns_inverse, kappa_ring, kappa_ring_inverse, kappa_row, rot, State, RC, ROWS,
};

/// Leak offsets of the first design (v0, before the wide-trail layer).
pub const LEAK: [(i32, i32); ROWS] =
    [(1, -3), (3, -7), (7, -15), (15, -2), (2, -5), (5, -11), (11, -23), (23, -1)];
/// Spread offsets of the first design (v0).
pub const SPREAD: [(i32, i32); ROWS] = [(1, 4), (2, 11), (5, 19), (7, 30), (9, 23), (13, 41), (17, 50), (3, 29)];
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::prelude::rust_2024::*;
use std::{cmp::Reverse, format, vec};

/// Trail weight at which a differential trail is useless to an attacker: the
/// state width. No 512-bit permutation has more than 2^512 input pairs.
pub const TRAIL_TARGET: f64 = 512.0;

/// The tunable part of the permutation. `Params::default()` is the spec
/// (wide-trail: κ on the columns every round, shift and MDS mix);
/// [`Params::v0`] is the first design (alternating κ, leak and spread).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Params {
    /// Leak offsets `(a, b)` for rows 0 to 7.
    pub leak: [(i32, i32); ROWS],
    /// Spread offsets `(s, t)` for rows 0 to 7.
    pub spread: [(i32, i32); ROWS],
    /// Run κ across the columns in every round (a wide-trail design)
    /// instead of alternating with κ along the rows (the spec).
    pub columns_only: bool,
    /// Replace leak and spread by the wide-trail layer of [`crate::wide`]
    /// (the offsets are then unused).
    pub mds: bool,
}

impl Default for Params {
    fn default() -> Self {
        Params { columns_only: true, mds: true, ..Params::v0() }
    }
}

impl Params {
    /// The first design: κ alternating across columns and along rows, with
    /// leak and spread as the linear layer.
    pub fn v0() -> Self {
        Params { leak: LEAK, spread: SPREAD, columns_only: false, mds: false }
    }

    /// Whether round `r`'s κ runs across the columns (else along the rows).
    pub fn columns(&self, r: usize) -> bool {
        self.columns_only || r % 2 == 0
    }

    /// Leak then spread: the linear layer of one round.
    pub fn linear(&self, s: &mut State) {
        if self.mds {
            return crate::wide::apply(&crate::wide::mats().fwd, s);
        }
        for k in 0..ROWS {
            let (a, b) = self.leak[k];
            s[(k + 1) % ROWS] ^= rot(s[k], a) ^ rot(s[k], b);
        }
        for i in 0..ROWS {
            let (a, b) = self.spread[i];
            s[i] ^= rot(s[i], a) ^ rot(s[i], b);
        }
    }

    /// Inverse of [`Params::linear`]. Spread has order dividing 64 for any
    /// offsets ((1 + z^a + z^b)^64 = 1 in GF(2)[z]/(z^64 - 1)), so 63
    /// applications undo it; each leak step is an involution.
    pub fn linear_inv(&self, s: &mut State) {
        if self.mds {
            return crate::wide::apply(&crate::wide::mats().inv, s);
        }
        for _ in 0..63 {
            for i in 0..ROWS {
                let (a, b) = self.spread[i];
                s[i] ^= rot(s[i], a) ^ rot(s[i], b);
            }
        }
        for k in (0..ROWS).rev() {
            let (a, b) = self.leak[k];
            s[(k + 1) % ROWS] ^= rot(s[k], a) ^ rot(s[k], b);
        }
    }

    /// Round `r` of the permutation with these offsets (spec constants).
    pub fn round(&self, s: &mut State, r: usize) {
        if self.columns(r) {
            kappa_columns(s);
        } else {
            for row in s.iter_mut() {
                *row = kappa_row(*row);
            }
        }
        self.linear(s);
        for i in 0..ROWS {
            s[i] ^= RC[r][i];
        }
    }

    /// Inverse of [`Params::round`].
    pub fn round_inv(&self, s: &mut State, r: usize) {
        for i in 0..ROWS {
            s[i] ^= RC[r][i];
        }
        self.linear_inv(s);
        if self.columns(r) {
            kappa_columns_inverse(s);
        } else {
            for row in s.iter_mut() {
                *row = kappa_ring_inverse(*row, 64);
            }
        }
    }

    /// Transpose of [`Params::linear`]: `<u, L x> = <L^T u, x>`. Linear masks
    /// travel backwards through a round by this map.
    pub fn linear_t(&self, s: &mut State) {
        if self.mds {
            return crate::wide::apply(&crate::wide::mats().tr, s);
        }
        for i in 0..ROWS {
            let (a, b) = self.spread[i];
            s[i] ^= rot(s[i], -a) ^ rot(s[i], -b);
        }
        for k in (0..ROWS).rev() {
            let (a, b) = self.leak[k];
            let src = s[(k + 1) % ROWS];
            s[k] ^= rot(src, -a) ^ rot(src, -b);
        }
    }

    /// `leak=1:-3,3:-7,... spread=1:4,...`
    pub fn encode(&self) -> String {
        let f = |v: &[(i32, i32); ROWS]| {
            v.iter().map(|(a, b)| format!("{a}:{b}")).collect::<Vec<_>>().join(",")
        };
        let kappa = if self.columns_only { " kappa=columns" } else { "" };
        let layer = if self.mds { " layer=mds" } else { "" };
        format!("leak={} spread={}{kappa}{layer}", f(&self.leak), f(&self.spread))
    }

    /// Inverse of [`Params::encode`].
    pub fn decode(text: &str) -> Result<Self, String> {
        // Flags not given mean the v0 design, so old log lines still parse.
        let mut p = Params::v0();
        let mut seen = 0;
        for field in text.split_whitespace() {
            let (key, val) = field.split_once('=').ok_or(format!("bad field {field}"))?;
            if key == "layer" {
                p.mds = match val {
                    "mds" => true,
                    "rot" => false,
                    _ => return Err(format!("layer={val}: want mds or rot")),
                };
                continue;
            }
            if key == "kappa" {
                p.columns_only = match val {
                    "columns" => true,
                    "alternate" => false,
                    _ => return Err(format!("kappa={val}: want columns or alternate")),
                };
                continue;
            }
            let pairs: Vec<(i32, i32)> = val
                .split(',')
                .map(|pair| {
                    let (a, b) = pair.split_once(':').ok_or(format!("bad pair {pair}"))?;
                    Ok((a.parse().map_err(|_| format!("bad {a}"))?, b.parse().map_err(|_| format!("bad {b}"))?))
                })
                .collect::<Result<_, String>>()?;
            let arr: [(i32, i32); ROWS] = pairs.try_into().map_err(|_| format!("{key} needs {ROWS} pairs"))?;
            match key {
                "leak" => p.leak = arr,
                "spread" => p.spread = arr,
                _ => return Err(format!("unknown key {key}")),
            }
            seen += 1;
        }
        if seen != 2 {
            return Err("need leak= and spread=".into());
        }
        p.validate()?;
        Ok(p)
    }

    /// Reject offsets that make a step degenerate: an offset of 0 or two
    /// equal offsets cancel. (Any other choice keeps every step invertible:
    /// leak is triangular and spread has an odd number of terms.)
    pub fn validate(&self) -> Result<(), String> {
        for (name, v) in [("leak", &self.leak), ("spread", &self.spread)] {
            for (i, &(a, b)) in v.iter().enumerate() {
                let (a, b) = (a.rem_euclid(64), b.rem_euclid(64));
                if a == 0 || b == 0 || a == b {
                    return Err(format!("{name}[{i}] is degenerate"));
                }
            }
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Diffusion.
// ---------------------------------------------------------------------------

/// Rounds, starting at a round of the given parity (0 = columns first), until
/// every output bit may depend on every input bit. `None` if not within `max`.
pub fn diffusion_rounds(p: &Params, parity: usize, max: usize) -> Option<usize> {
    // deps[cell] is the set of input cells (512 bits) cell may depend on.
    let cell = |i: usize, j: usize| i * 64 + j;
    let mut deps = vec![[0u64; 8]; 512];
    for c in 0..512 {
        deps[c][c / 64] = 1 << (c % 64);
    }
    let or = |x: &[u64; 8], y: &[u64; 8]| core::array::from_fn::<u64, 8, _>(|w| x[w] | y[w]);
    for r in 0..max {
        let old = deps.clone();
        for i in 0..ROWS {
            for j in 0..64 {
                let mut acc = [0u64; 8];
                for d in 0..5 {
                    let src = if p.columns(r + parity) { cell((i + d) % ROWS, j) } else { cell(i, (j + d) % 64) };
                    acc = or(&acc, &old[src]);
                }
                deps[cell(i, j)] = acc;
            }
        }
        let at = |j: i32, a: i32| (j + a).rem_euclid(64) as usize;
        for k in 0..ROWS {
            let (a, b) = p.leak[k];
            let src: Vec<[u64; 8]> = (0..64).map(|j| or(&deps[cell(k, at(j, a))], &deps[cell(k, at(j, b))])).collect();
            for j in 0..64 {
                let t = cell((k + 1) % ROWS, j);
                deps[t] = or(&deps[t], &src[j]);
            }
        }
        for i in 0..ROWS {
            let (a, b) = p.spread[i];
            let row: Vec<[u64; 8]> = (0..64).map(|j| deps[cell(i, j)]).collect();
            for j in 0..64i32 {
                deps[cell(i, j as usize)] = or(&or(&row[j as usize], &row[at(j, a)]), &row[at(j, b)]);
            }
        }
        if deps.iter().all(|d| d.iter().all(|&w| w == u64::MAX)) {
            return Some(r + 1);
        }
    }
    None
}

/// [`diffusion_rounds`] for P⁻¹: rounds, going backwards from the end of a
/// round of `parity`, until every input bit may depend on every output bit.
/// κ⁻¹ is dense (degree n/2 + 1), so each input cell of a κ layer is taken
/// to depend on its whole ring; linear steps use the exact support of the
/// inverse matrix.
pub fn diffusion_rounds_inv(p: &Params, parity: usize, max: usize) -> Option<usize> {
    let or = |x: &[u64; 8], y: &[u64; 8]| core::array::from_fn::<u64, 8, _>(|w| x[w] | y[w]);
    // Column k of the inverse linear layer, as a list of cells.
    let cols: Vec<Vec<usize>> = (0..512)
        .map(|k| {
            let mut e = [0u64; ROWS];
            e[k / 64] = 1 << (k % 64);
            p.linear_inv(&mut e);
            (0..512).filter(|&c| (e[c / 64] >> (c % 64)) & 1 == 1).collect()
        })
        .collect();
    let mut deps = vec![[0u64; 8]; 512];
    for c in 0..512 {
        deps[c][c / 64] = 1 << (c % 64);
    }
    for r in 0..max {
        let mut lin = vec![[0u64; 8]; 512];
        for k in 0..512 {
            for &c in &cols[k] {
                lin[c] = or(&lin[c], &deps[k]);
            }
        }
        let columns = p.columns(parity + r);
        for i in 0..ROWS {
            for j in 0..64 {
                let ring: Vec<usize> =
                    if columns { (0..ROWS).map(|t| t * 64 + j).collect() } else { (0..64).map(|t| i * 64 + t).collect() };
                deps[i * 64 + j] = ring.iter().fold([0u64; 8], |acc, &c| or(&acc, &lin[c]));
            }
        }
        if deps.iter().all(|d| d.iter().all(|&w| w == u64::MAX)) {
            return Some(r + 1);
        }
    }
    None
}

/// Empirical strict avalanche: the fewest rounds (from round `start`) after
/// which, over `samples` random states, flipping any one input bit flips
/// every output bit with frequency in [0.25, 0.75]. With 256 samples the
/// noise on one frequency is about 0.03, so this rejects only real bias.
pub fn avalanche_rounds(p: &Params, start: usize, max: usize, samples: usize, seed: u64) -> Option<usize> {
    let mut seed = seed | 1;
    for r in 1..=max {
        let mut count = vec![0u32; 512 * 512];
        for _ in 0..samples {
            let x: State = core::array::from_fn(|_| next_rand(&mut seed));
            let run = |mut s: State| {
                for t in start..start + r {
                    p.round(&mut s, t);
                }
                s
            };
            let y = run(x);
            for i in 0..512 {
                let mut x2 = x;
                x2[i / 64] ^= 1 << (i % 64);
                let y2 = run(x2);
                for row in 0..ROWS {
                    let mut d = y[row] ^ y2[row];
                    while d != 0 {
                        let o = row * 64 + d.trailing_zeros() as usize;
                        count[i * 512 + o] += 1;
                        d &= d - 1;
                    }
                }
            }
        }
        let (lo, hi) = (samples as u32 / 4, 3 * samples as u32 / 4);
        if count.iter().all(|&c| (lo..=hi).contains(&c)) {
            return Some(r);
        }
    }
    None
}

/// Empirical dependence through P⁻¹: the fewest rounds, ending at round
/// `end` (exclusive), after which over `samples` random states flipping any
/// output bit changes every input bit at least once and not every time.
/// Checks the structural count against cancellation.
pub fn inverse_dependence_rounds(p: &Params, end: usize, max: usize, samples: usize, seed: u64) -> Option<usize> {
    let mut seed = seed | 1;
    for r in 1..=max.min(end) {
        let mut count = vec![0u32; 512 * 512];
        for _ in 0..samples {
            let y: State = core::array::from_fn(|_| next_rand(&mut seed));
            let run = |mut s: State| {
                for t in (end - r..end).rev() {
                    p.round_inv(&mut s, t);
                }
                s
            };
            let x = run(y);
            for i in 0..512 {
                let mut y2 = y;
                y2[i / 64] ^= 1 << (i % 64);
                let x2 = run(y2);
                for row in 0..ROWS {
                    let mut d = x[row] ^ x2[row];
                    while d != 0 {
                        count[i * 512 + row * 64 + d.trailing_zeros() as usize] += 1;
                        d &= d - 1;
                    }
                }
            }
        }
        if count.iter().all(|&c| c > 0 && c < samples as u32) {
            return Some(r);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Differential trails.
// ---------------------------------------------------------------------------

/// Largest window of row cells enumerated exhaustively for one cluster of
/// active bits along a row. Wider clusters use [`row_cluster_dp`].
const MAX_ROW_WINDOW: u32 = 16;
/// Output-difference prefixes kept by [`row_cluster_dp`].
const DP_BEAM: usize = 64;
/// Output-difference prefixes kept by [`row_ring_dp`] (16 times the work each).
const RING_BEAM: usize = 16;
/// Input-mask prefixes kept by [`lin_ring_dp`].
const LIN_RING_BEAM: usize = 64;
/// Output differences kept per active column or row cluster.
const PER_SEGMENT: usize = 12;

/// One independent piece of the nonlinear layer: its possible output
/// differences (as whole-state masks) with weights, lightest first.
type Segment = Vec<(State, f64)>;

/// Exact κ difference tables, cached.
pub struct Searcher {
    /// For each 8-cell column input difference, output differences and weights.
    col: Vec<Vec<(u8, f64)>>,
    /// Row clusters keyed by (pattern, window length).
    row: HashMap<(u64, u32), Vec<(u64, f64)>>,
    /// For each 8-cell column output mask, input masks and weights
    /// (weight = -2 log2 |correlation|).
    col_lin: Vec<Vec<(u8, f64)>>,
    /// Linear row clusters keyed by (output mask, window length; 64 = ring).
    row_lin: HashMap<(u64, u32), Vec<(u64, f64)>>,
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The variant round with spec offsets is the spec round, and inverts.
    #[test]
    fn params_round_matches_spec_and_inverts() {
        let p = Params::default();
        let mut seed = 9;
        for r in 0..4 {
            let x: State = core::array::from_fn(|_| next_rand(&mut seed));
            let (mut a, mut b) = (x, x);
            crate::round(&mut a, r);
            p.round(&mut b, r);
            assert_eq!(a, b);
            p.round_inv(&mut b, r);
            assert_eq!(b, x);
        }
    }

    /// The transpose satisfies <u, L x> = <L^T u, x>.
    #[test]
    fn linear_t_is_transpose() {
        let p = Params::default();
        let mut seed = 5;
        let dot = |a: &State, b: &State| a.iter().zip(b).map(|(x, y)| (x & y).count_ones()).sum::<u32>() % 2;
        for _ in 0..200 {
            let x: State = core::array::from_fn(|_| next_rand(&mut seed));
            let u: State = core::array::from_fn(|_| next_rand(&mut seed));
            let (mut lx, mut ltu) = (x, u);
            p.linear(&mut lx);
            p.linear_t(&mut ltu);
            assert_eq!(dot(&u, &lx), dot(&ltu, &x));
        }
    }

    /// Linear tables agree with direct correlation counts, and the DPs
    /// agree with the exact transform.
    #[test]
    fn linear_tables_are_exact() {
        let s = Searcher::new();
        // Column LAT: brute force a few entries.
        for b in [1u64, 3, 0x81, 0xff] {
            for &(a, w) in s.col_lin[b as usize].iter().take(5) {
                let c: i64 = (0..256u64)
                    .map(|x| if ((a as u64 & x) ^ (b & kappa_ring(x, 8))).count_ones() % 2 == 0 { 1 } else { -1 })
                    .sum();
                assert!((w - 2.0 * (8.0 - (c.unsigned_abs() as f64).log2())).abs() < 1e-9);
            }
        }
        for pat in [1u64, 0b101, 0b1_0001, 0b1101] {
            let len = 64 - pat.leading_zeros() + 4;
            let exact = lin_cluster_exact(pat, len);
            let dp = lin_cluster_dp(pat, len);
            assert!((exact[0].1 - dp[0].1).abs() < 1e-9, "pattern {pat:b}");
            for (a, w) in &dp {
                assert!(exact.iter().any(|(ea, ew)| ea == a && (ew - w).abs() < 1e-9), "pattern {pat:b}");
            }
            let ring = lin_ring_dp(pat);
            assert!((ring[0].1 - exact[0].1).abs() < 1e-9, "ring pattern {pat:b}");
        }
    }

    /// The DP agrees with exhaustive enumeration on the lightest output.
    #[test]
    fn dp_matches_enumeration() {
        let mut s = Searcher::new();
        for pat in [0b1_0000u64, 0b1_0001_0000, 0b1101_0000, 0b10_0100_1000_0000] {
            let len = 64 - pat.leading_zeros() + 4;
            let dp = row_cluster_dp(pat, len);
            let full = s.row_cluster(pat, len.min(MAX_ROW_WINDOW)).clone();
            // The ring DP agrees on a sparse pattern placed away from the wrap.
            if len <= 40 {
                let ring = row_ring_dp(pat);
                assert!((ring[0].1 - dp[0].1).abs() < 1e-9, "ring pattern {pat:b}");
            }
            if len <= MAX_ROW_WINDOW {
                assert_eq!(dp[0].1, full[0].1, "pattern {pat:b}");
                for (o, w) in &dp {
                    assert!(full.iter().any(|(fo, fw)| fo == o && (fw - w).abs() < 1e-9), "pattern {pat:b}");
                }
            }
        }
    }
}

impl Default for Searcher {
    fn default() -> Self {
        Self::new()
    }
}

impl Searcher {
    pub fn new() -> Self {
        let mut col = vec![Vec::new(); 256];
        for a in 1..256u64 {
            let mut count = [0u32; 256];
            for x in 0..256u64 {
                count[(kappa_ring(x, 8) ^ kappa_ring(x ^ a, 8)) as usize] += 1;
            }
            col[a as usize] = table(count.iter().enumerate().map(|(o, &c)| (o as u64, c)), 8)
                .into_iter()
                .map(|(o, w)| (o as u8, w))
                .collect();
        }
        let mut col_lin = vec![Vec::new(); 256];
        for b in 1..256u64 {
            let mut t: Vec<i64> =
                (0..256u64).map(|x| if (b & kappa_ring(x, 8)).count_ones() % 2 == 0 { 1 } else { -1 }).collect();
            walsh(&mut t);
            col_lin[b as usize] = lin_table(&t, 8).into_iter().map(|(a, w)| (a as u8, w)).collect();
        }
        Searcher { col, row: HashMap::new(), col_lin, row_lin: HashMap::new() }
    }

    /// Output differences of κ on a linear (non-wrapping) window of `len`
    /// cells with input difference `pat`; outputs are cells `0..len-4`.
    fn row_cluster(&mut self, pat: u64, len: u32) -> &Vec<(u64, f64)> {
        self.row.entry((pat, len)).or_insert_with(|| {
            if len > MAX_ROW_WINDOW {
                return row_cluster_dp(pat, len);
            }
            let out_mask = (1u64 << (len - 4)) - 1;
            let k = |x: u64| x ^ (!(x >> 1) & (x >> 2)) ^ (!(x >> 1) & !(x >> 3) & (x >> 4));
            let mut count: HashMap<u64, u32> = HashMap::new();
            for x in 0..(1u64 << len) {
                *count.entry((k(x) ^ k(x ^ pat)) & out_mask).or_default() += 1;
            }
            table(count.into_iter(), len)
        })
    }

    /// Output differences of κ on the full 64-cell ring, for dense differences.
    fn ring(&mut self, a: u64) -> &Vec<(u64, f64)> {
        self.row.entry((a, 64)).or_insert_with(|| row_ring_dp(a))
    }

    /// Split the nonlinear layer of a round into independent segments.
    /// `None` if some row cluster is too wide to enumerate.
    fn segments(&mut self, d: &State, columns: bool) -> Option<Vec<Segment>> {
        let mut segs = Vec::new();
        if columns {
            for j in 0..64 {
                let a = (0..ROWS).fold(0u8, |acc, i| acc | ((((d[i] >> j) & 1) as u8) << i));
                if a == 0 {
                    continue;
                }
                segs.push(
                    self.col[a as usize]
                        .iter()
                        .take(PER_SEGMENT)
                        .map(|&(o, w)| (core::array::from_fn(|i| (((o >> i) & 1) as u64) << j), w))
                        .collect(),
                );
            }
            return Some(segs);
        }
        for i in 0..ROWS {
            let a = d[i];
            if a == 0 {
                continue;
            }
            // Rotate so that the widest gap between active bits ends just
            // below bit 4; then no cluster wraps around the ring.
            let pos: Vec<i32> = (0..64).filter(|&j| (a >> j) & 1 == 1).collect();
            let (mut gap, mut start) = (0, 0);
            for t in 0..pos.len() {
                let next = if t + 1 < pos.len() { pos[t + 1] } else { pos[0] + 64 };
                if next - pos[t] > gap {
                    gap = next - pos[t];
                    start = next % 64;
                }
            }
            if gap <= 8 {
                // Dense row: one cluster around the whole ring.
                segs.push(
                    self.ring(a)
                        .iter()
                        .take(PER_SEGMENT)
                        .map(|&(o, w)| {
                            let mut m = [0u64; ROWS];
                            m[i] = o;
                            (m, w)
                        })
                        .collect(),
                );
                continue;
            }
            let shift = start - 4;
            let b = rot(a, shift);
            let bpos: Vec<i32> = (0..64).filter(|&j| (b >> j) & 1 == 1).collect();
            let mut t = 0;
            while t < bpos.len() {
                let first = bpos[t];
                while t + 1 < bpos.len() && bpos[t + 1] - bpos[t] <= 8 {
                    t += 1;
                }
                let last = bpos[t];
                t += 1;
                let len = (last - first + 9) as u32;
                let lo = first - 4;
                let pat = (b >> lo) & ((1u64 << len) - 1);
                segs.push(
                    self.row_cluster(pat, len)
                        .iter()
                        .take(PER_SEGMENT)
                        .map(|&(o, w)| {
                            let mut m = [0u64; ROWS];
                            m[i] = rot(o << lo, -shift);
                            (m, w)
                        })
                        .collect(),
                );
            }
        }
        Some(segs)
    }

    /// Up to `k` lightest output differences of one round's nonlinear layer.
    fn children(&mut self, d: &State, columns: bool, k: usize) -> Vec<(State, f64)> {
        let Some(segs) = self.segments(d, columns) else { return Vec::new() };
        combine(segs, k)
    }

    /// Input masks of one round's κ layer for output mask `b`: one segment
    /// per active column, or per cluster of active cells along a row.
    fn segments_lin(&mut self, b: &State, columns: bool) -> Vec<Segment> {
        let mut segs = Vec::new();
        if columns {
            for j in 0..64 {
                let m = (0..ROWS).fold(0u8, |acc, i| acc | ((((b[i] >> j) & 1) as u8) << i));
                if m == 0 {
                    continue;
                }
                segs.push(
                    self.col_lin[m as usize]
                        .iter()
                        .take(PER_SEGMENT)
                        .map(|&(o, w)| (core::array::from_fn(|i| (((o >> i) & 1) as u64) << j), w))
                        .collect(),
                );
            }
            return segs;
        }
        for i in 0..ROWS {
            let a = b[i];
            if a == 0 {
                continue;
            }
            let one = |o: u64, w: f64| {
                let mut m = [0u64; ROWS];
                m[i] = o;
                (m, w)
            };
            // Output j reads input cells j..j+4, so output bits 5 or more
            // apart read disjoint inputs.
            let pos: Vec<i32> = (0..64).filter(|&j| (a >> j) & 1 == 1).collect();
            let (mut gap, mut start) = (0, 0);
            for t in 0..pos.len() {
                let next = if t + 1 < pos.len() { pos[t + 1] } else { pos[0] + 64 };
                if next - pos[t] > gap {
                    gap = next - pos[t];
                    start = next % 64;
                }
            }
            if gap <= 4 {
                let v = self.row_lin.entry((a, 64)).or_insert_with(|| lin_ring_dp(a));
                segs.push(v.iter().take(PER_SEGMENT).map(|&(o, w)| one(o, w)).collect());
                continue;
            }
            let bb = rot(a, start);
            let bpos: Vec<i32> = (0..64).filter(|&j| (bb >> j) & 1 == 1).collect();
            let mut t = 0;
            while t < bpos.len() {
                let first = bpos[t];
                while t + 1 < bpos.len() && bpos[t + 1] - bpos[t] <= 4 {
                    t += 1;
                }
                let last = bpos[t];
                t += 1;
                let len = (last - first + 5) as u32;
                let pat = (bb >> first) & ((1u64 << (last - first + 1)) - 1);
                let v = self.row_lin.entry((pat, len)).or_insert_with(|| {
                    if len <= MAX_ROW_WINDOW { lin_cluster_exact(pat, len) } else { lin_cluster_dp(pat, len) }
                });
                segs.push(v.iter().take(PER_SEGMENT).map(|&(o, w)| one(rot(o << first, -start), w)).collect());
            }
        }
        segs
    }

    /// Beam search for linear trails, run backwards from a sparse mask at
    /// the output of a κ layer. Weights are -2 log2 |correlation|; returns
    /// the lightest found for 1, 2, ..., `rounds` rounds. `parity` is the
    /// kind of the *last* round of the trail (0 = columns).
    pub fn lin_trails(&mut self, p: &Params, parity: usize, rounds: usize, beam: usize, branch: usize) -> Vec<f64> {
        let mut level = seeds();
        let mut best = Vec::new();
        for r in 0..rounds {
            let columns = p.columns(parity + r);
            let mut next: HashMap<State, f64> = HashMap::new();
            let mut lightest = f64::INFINITY;
            for (b, w) in &level {
                let segs = self.segments_lin(b, columns);
                for (mut a, dw) in combine(segs, branch) {
                    let w = w + dw;
                    lightest = lightest.min(w);
                    p.linear_t(&mut a);
                    let e = next.entry(canonical(&a)).or_insert(f64::INFINITY);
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
    // A segment the DP found no entry for (every kept prefix had zero
    // correlation) ends the trail.
    if segs.iter().any(|s| s.is_empty()) {
        return Vec::new();
    }
    {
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
}

impl Searcher {
    /// Beam search for differential trails. Returns the lightest weight found
    /// for 1, 2, ..., `rounds` rounds, starting at a round of `parity`.
    pub fn trails(&mut self, p: &Params, parity: usize, rounds: usize, beam: usize, branch: usize) -> Vec<f64> {
        let mut level = seeds();
        let mut best = Vec::new();
        for r in 0..rounds {
            let columns = p.columns(r + parity);
            let mut next: HashMap<State, f64> = HashMap::new();
            let mut lightest = f64::INFINITY;
            for (d, w) in &level {
                for (mut o, dw) in self.children(d, columns, branch) {
                    let w = w + dw;
                    lightest = lightest.min(w);
                    p.linear(&mut o);
                    let c = canonical(&o);
                    let e = next.entry(c).or_insert(f64::INFINITY);
                    *e = e.min(w);
                }
            }
            best.push(lightest);
            level = prune(next, beam);
        }
        best
    }
}

/// Every one- and two-bit state, up to column rotation, at weight 0.
fn seeds() -> HashMap<State, f64> {
    let mut level = HashMap::new();
    for i in 0..ROWS {
        let mut s = [0u64; ROWS];
        s[i] = 1;
        level.insert(canonical(&s), 0.0);
        for i2 in 0..ROWS {
            for j in 1..64 {
                let mut s = [0u64; ROWS];
                s[i] = 1;
                s[i2] |= 1 << j;
                level.insert(canonical(&s), 0.0);
            }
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

/// In-place Walsh-Hadamard transform: `t[a] = sum_x (-1)^(a.x) f(x)`.
fn walsh(t: &mut [i64]) {
    let mut h = 1;
    while h < t.len() {
        for i in (0..t.len()).step_by(2 * h) {
            for j in i..i + h {
                let (x, y) = (t[j], t[j + h]);
                t[j] = x + y;
                t[j + h] = x - y;
            }
        }
        h *= 2;
    }
}

/// Nonzero Walsh coefficients over `2^len` inputs as (mask, weight),
/// lightest first; weight = -2 log2 |correlation|.
fn lin_table(t: &[i64], len: u32) -> Vec<(u64, f64)> {
    let mut v: Vec<(u64, f64)> = t
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c != 0)
        .map(|(a, &c)| (a as u64, 2.0 * (len as f64 - (c.unsigned_abs() as f64).log2())))
        .collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)));
    v
}

/// κ on a linear window, as a word: bit j reads cells j..j+4.
fn kappa_lin(x: u64) -> u64 {
    x ^ (!(x >> 1) & (x >> 2)) ^ (!(x >> 1) & !(x >> 3) & (x >> 4))
}

/// Input masks over a window of `len` cells for output mask `pat` on its
/// first `len - 4` outputs, by a full Walsh transform.
fn lin_cluster_exact(pat: u64, len: u32) -> Vec<(u64, f64)> {
    let mut t: Vec<i64> =
        (0..1u64 << len).map(|x| if (kappa_lin(x) & pat).count_ones() % 2 == 0 { 1 } else { -1 }).collect();
    walsh(&mut t);
    lin_table(&t, len)
}

/// [`lin_cluster_exact`] for wide windows: a beam over input-mask prefixes,
/// tracking signed sums per value of the last four cells. Weights returned
/// are exact; which masks are returned is heuristic.
fn lin_cluster_dp(pat: u64, len: u32) -> Vec<(u64, f64)> {
    let sign = |p: u64| if p & 1 == 0 { 1.0 } else { -1.0 };
    let mut beam: Vec<(u64, [f64; 16])> =
        (0..16u64).map(|a| (a, core::array::from_fn(|s| sign((a & s as u64).count_ones() as u64)))).collect();
    for j in 0..len - 4 {
        let bj = (pat >> j) & 1;
        let mut next = Vec::with_capacity(beam.len() * 2);
        for (alpha, v) in &beam {
            for na in 0..2u64 {
                let mut c = [0f64; 16];
                for s in 0..16u64 {
                    for b in 0..2u64 {
                        let w = s | (b << 4);
                        c[(w >> 1) as usize] += v[s as usize] * sign((na & b) ^ (bj & kappa_lin(w)));
                    }
                }
                next.push((alpha | (na << (j + 4)), c));
            }
        }
        let l1 = |c: &[f64; 16]| c.iter().map(|x| x.abs()).sum::<f64>();
        next.sort_by(|a, b| l1(&b.1).total_cmp(&l1(&a.1)).then(a.0.cmp(&b.0)));
        next.truncate(DP_BEAM);
        beam = next;
    }
    finish_lin(beam.into_iter().map(|(a, c)| (a, c.iter().sum::<f64>())), len)
}

/// [`lin_cluster_dp`] around the whole 64-cell ring, guessing the first four
/// cells (16 cases) as [`row_ring_dp`] does.
fn lin_ring_dp(pat: u64) -> Vec<(u64, f64)> {
    lin_ring_dp_beam(pat, LIN_RING_BEAM)
}

fn lin_ring_dp_beam(pat: u64, keep: usize) -> Vec<(u64, f64)> {
    let sign = |p: u64| if p & 1 == 0 { 1.0 } else { -1.0 };
    let mut beam: Vec<(u64, [[f64; 16]; 16])> = (0..16u64)
        .map(|a| {
            let mut v = [[0f64; 16]; 16];
            for g in 0..16 {
                v[g][g] = sign((a & g as u64).count_ones() as u64);
            }
            (a, v)
        })
        .collect();
    for j in 0..64u32 {
        let bj = (pat >> j) & 1;
        let choices: &[u64] = if j < 60 { &[0, 1] } else { &[0] };
        let mut next = Vec::with_capacity(beam.len() * 2);
        for (alpha, v) in &beam {
            for &na in choices {
                let mut c = [[0f64; 16]; 16];
                for g in 0..16u64 {
                    for s in 0..16u64 {
                        let x = v[g as usize][s as usize];
                        if x == 0.0 {
                            continue;
                        }
                        for b in 0..2u64 {
                            if j >= 60 && b != (g >> (j - 60)) & 1 {
                                continue;
                            }
                            let w = s | (b << 4);
                            c[g as usize][(w >> 1) as usize] += x * sign((na & b) ^ (bj & kappa_lin(w)));
                        }
                    }
                }
                let a = if j < 60 { alpha | (na << (j + 4)) } else { *alpha };
                next.push((a, c));
            }
        }
        let l1 = |c: &[[f64; 16]; 16]| c.iter().flatten().map(|x| x.abs()).sum::<f64>();
        next.sort_by(|a, b| l1(&b.1).total_cmp(&l1(&a.1)).then(a.0.cmp(&b.0)));
        next.truncate(keep);
        beam = next;
    }
    finish_lin(beam.into_iter().map(|(a, c)| (a, (0..16).map(|g| c[g][g]).sum::<f64>())), 64)
}

fn finish_lin(sums: impl Iterator<Item = (u64, f64)>, len: u32) -> Vec<(u64, f64)> {
    let mut v: Vec<(u64, f64)> =
        sums.filter(|&(_, c)| c.abs() > 0.5).map(|(a, c)| (a, 2.0 * (len as f64 - c.abs().log2()))).collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)));
    v
}

/// Output differences of κ on a wide window, found by a beam over output
/// prefixes. For each prefix it tracks, per value of the last four input
/// cells, how many inputs are consistent with it, so every weight it returns
/// is exact; only the choice of which outputs to return is heuristic.
fn row_cluster_dp(pat: u64, len: u32) -> Vec<(u64, f64)> {
    let f = |w: u64| (w ^ (!(w >> 1) & (w >> 2)) ^ (!(w >> 1) & !(w >> 3) & (w >> 4))) & 1;
    let mut beam: Vec<(u64, [f64; 16])> = vec![(0, [1.0; 16])];
    for j in 0..len - 4 {
        let dp = (pat >> j) & 31;
        let mut next: Vec<(u64, [f64; 16])> = Vec::with_capacity(beam.len() * 2);
        for (out, v) in &beam {
            let mut child = [[0f64; 16]; 2];
            for s in 0..16u64 {
                if v[s as usize] == 0.0 {
                    continue;
                }
                for b in 0..2u64 {
                    let w = s | (b << 4);
                    let od = (f(w) ^ f(w ^ dp)) as usize;
                    child[od][(w >> 1) as usize] += v[s as usize];
                }
            }
            for (od, c) in child.into_iter().enumerate() {
                if c.iter().any(|&x| x > 0.0) {
                    next.push((out | ((od as u64) << j), c));
                }
            }
        }
        next.sort_by(|a, b| b.1.iter().sum::<f64>().total_cmp(&a.1.iter().sum::<f64>()).then(a.0.cmp(&b.0)));
        next.truncate(DP_BEAM);
        beam = next;
    }
    let mut v: Vec<(u64, f64)> =
        beam.into_iter().map(|(o, c)| (o, len as f64 - c.iter().sum::<f64>().log2())).collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)));
    v
}

/// [`row_cluster_dp`] around the whole 64-cell ring: the first four cells
/// are guessed (16 cases) and the last four outputs read them back.
fn row_ring_dp(pat: u64) -> Vec<(u64, f64)> {
    let f = |w: u64| (w ^ (!(w >> 1) & (w >> 2)) ^ (!(w >> 1) & !(w >> 3) & (w >> 4))) & 1;
    // v[g][s]: inputs consistent so far whose first four cells are g and
    // whose current last four cells are s.
    let mut init = [[0f64; 16]; 16];
    for g in 0..16 {
        init[g][g] = 1.0;
    }
    let mut beam: Vec<(u64, [[f64; 16]; 16])> = vec![(0, init)];
    for j in 0..64u32 {
        let dp = rot(pat, j as i32) & 31;
        let mut next = Vec::with_capacity(beam.len() * 2);
        for (out, v) in &beam {
            let mut child = [[[0f64; 16]; 16]; 2];
            for g in 0..16u64 {
                for s in 0..16u64 {
                    let c = v[g as usize][s as usize];
                    if c == 0.0 {
                        continue;
                    }
                    for b in 0..2u64 {
                        if j >= 60 && b != (g >> (j - 60)) & 1 {
                            continue;
                        }
                        let w = s | (b << 4);
                        let od = (f(w) ^ f(w ^ dp)) as usize;
                        child[od][g as usize][(w >> 1) as usize] += c;
                    }
                }
            }
            for (od, c) in child.into_iter().enumerate() {
                if c.iter().flatten().any(|&x| x > 0.0) {
                    next.push((out | ((od as u64) << j), c));
                }
            }
        }
        let total = |c: &[[f64; 16]; 16]| c.iter().flatten().sum::<f64>();
        next.sort_by(|a, b| total(&b.1).total_cmp(&total(&a.1)).then(a.0.cmp(&b.0)));
        next.truncate(RING_BEAM);
        beam = next;
    }
    let mut v: Vec<(u64, f64)> = beam
        .into_iter()
        .map(|(o, c)| (o, 64.0 - (0..16).map(|g| c[g][g]).sum::<f64>().log2()))
        .filter(|(_, w)| w.is_finite())
        .collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)));
    v
}

/// Turn counts over `2^len` inputs into (output, weight) sorted lightest first.
fn table(counts: impl Iterator<Item = (u64, u32)>, len: u32) -> Vec<(u64, f64)> {
    let mut v: Vec<(u64, f64)> =
        counts.filter(|&(_, c)| c > 0).map(|(o, c)| (o, len as f64 - (c as f64).log2())).collect();
    v.sort_by(|a, b| a.1.total_cmp(&b.1).then(a.0.cmp(&b.0)));
    v
}

/// Smallest of the 64 column rotations of a state.
fn canonical(s: &State) -> State {
    (0..64).map(|k| core::array::from_fn(|i| rot(s[i], k))).min().unwrap()
}

// ---------------------------------------------------------------------------
// Score.
// ---------------------------------------------------------------------------

/// Search effort. The beam search has not converged even at 3,200 (see
/// hillclimb/JOURNAL.md), so treat every weight as a loose upper bound.
#[derive(Clone, Copy, Debug)]
pub struct Effort {
    pub rounds: usize,
    pub beam: usize,
    pub branch: usize,
}

impl Default for Effort {
    fn default() -> Self {
        Effort { rounds: 5, beam: 800, branch: 16 }
    }
}

/// The scorecard of one variant. Lower `recommended_rounds` is better.
#[derive(Clone, Debug)]
pub struct Score {
    /// Worst case over the two starting parities.
    pub diffusion: usize,
    /// The parts of `diffusion`, each the worst over both parities:
    /// structural forward, structural backward, forward avalanche
    /// (frequencies in [0.25, 0.75]), backward empirical dependence.
    pub diffusion_parts: [usize; 4],
    /// Lightest differential trail found per round count, minimum over both
    /// parities.
    pub trail: Vec<f64>,
    /// Lightest linear trail found per round count (-2 log2 |correlation|).
    pub lin: Vec<f64>,
    /// Rounds until the lightest differential and linear trails found both
    /// reach [`TRAIL_TARGET`] (extrapolated linearly past the searched
    /// rounds).
    pub trail_rounds: usize,
    /// `2 * max(trail_rounds, 2 * diffusion)`: a factor-2 margin on the
    /// rounds that the two attacks this harness models need.
    pub recommended_rounds: usize,
}

impl Score {
    /// Hill-climb order: fewer recommended rounds, then a larger total of
    /// lightest differential and linear trail weights.
    pub fn better_than(&self, other: &Score) -> bool {
        let total = |s: &Score| s.trail.iter().chain(&s.lin).sum::<f64>();
        (other.recommended_rounds, total(self)) > (self.recommended_rounds, total(other))
    }

    pub fn tsv(&self) -> String {
        let f = |v: &[f64]| v.iter().map(|w| format!("{w:.0}")).collect::<Vec<_>>().join(",");
        format!(
            "{}\t{}\t{}\t{}\t{}\t{}",
            self.recommended_rounds,
            self.diffusion,
            self.diffusion_parts.map(|x| x.to_string()).join("/"),
            self.trail_rounds,
            f(&self.trail),
            f(&self.lin)
        )
    }
}

/// A search that dies out (every child pruned) reports infinity, which says
/// nothing about security. Replace it with the previous round's weight: the
/// lightest r-round trail is never lighter than the lightest (r-1)-round
/// trail, so this is the most a failed search can claim. The flat step
/// then extrapolates to many rounds, so a variant cannot win by breaking
/// the search.
fn floor_failures(mut w: Vec<f64>) -> Vec<f64> {
    for r in 0..w.len() {
        if !w[r].is_finite() {
            w[r] = if r == 0 { 0.0 } else { w[r - 1] };
        }
    }
    w
}

/// Rounds until `w` reaches [`TRAIL_TARGET`], extrapolating linearly.
fn rounds_to_target(w: &[f64]) -> usize {
    match w.iter().position(|&x| x >= TRAIL_TARGET) {
        Some(r) => r + 1,
        None => {
            let n = w.len();
            let step = if n >= 2 { (w[n - 1] - w[n - 2]).max(1.0) } else { 1.0 };
            n + ((TRAIL_TARGET - w[n - 1]) / step).ceil() as usize
        }
    }
}

/// Score a variant. The four searches (differential and linear, two
/// parities each) run on four threads, each with its own cache in `s`.
pub fn score(p: &Params, s: &mut [Searcher; 4], e: Effort) -> Score {
    let worst = |f: &dyn Fn(usize) -> Option<usize>| (0..2).map(|par| f(par).unwrap_or(99)).max().unwrap();
    let diffusion_parts = [
        worst(&|par| diffusion_rounds(p, par, 12)),
        worst(&|par| diffusion_rounds_inv(p, par, 12)),
        worst(&|par| avalanche_rounds(p, par, 8, 256, 0x5eed + par as u64)),
        // Ending at round 22 or 23: the last round has kind (end - 1) % 2.
        worst(&|par| inverse_dependence_rounds(p, 22 + (1 - par), 8, 32, 0xbacc + par as u64)),
    ];
    let diffusion = *diffusion_parts.iter().max().unwrap();
    let [s0, s1, s2, s3] = s;
    let (d0, d1, l0, l1) = std::thread::scope(|sc| {
        let h1 = sc.spawn(|| s1.trails(p, 1, e.rounds, e.beam, e.branch));
        let h2 = sc.spawn(|| s2.lin_trails(p, 0, e.rounds, e.beam, e.branch));
        let h3 = sc.spawn(|| s3.lin_trails(p, 1, e.rounds, e.beam, e.branch));
        let d0 = s0.trails(p, 0, e.rounds, e.beam, e.branch);
        (d0, h1.join().unwrap(), h2.join().unwrap(), h3.join().unwrap())
    });
    let min = |a: Vec<f64>, b: Vec<f64>| a.iter().zip(&b).map(|(x, y)| x.min(*y)).collect::<Vec<f64>>();
    let (trail, lin) = (floor_failures(min(d0, d1)), floor_failures(min(l0, l1)));
    let trail_rounds = rounds_to_target(&trail).max(rounds_to_target(&lin));
    let recommended_rounds = 2 * trail_rounds.max(2 * diffusion);
    Score { diffusion, diffusion_parts, trail, lin, trail_rounds, recommended_rounds }
}

// ---------------------------------------------------------------------------
// Mutation.
// ---------------------------------------------------------------------------

/// xorshift64.
pub fn next_rand(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}

/// Change one offset to a random valid value.
pub fn mutate(p: &Params, seed: &mut u64) -> Params {
    loop {
        let mut q = p.clone();
        let r = next_rand(seed);
        let which = (r % 32) as usize;
        let v = ((r >> 8) % 63) as i32 + 1; // 1..=63
        let v = if (r >> 20) & 1 == 1 { v - 64 } else { v }; // allow the negative spelling
        let slot = if which < 16 { &mut q.leak[which / 2] } else { &mut q.spread[(which - 16) / 2] };
        if which % 2 == 0 { slot.0 = v } else { slot.1 = v }
        if q.validate().is_ok() && q != *p {
            return q;
        }
    }
}
