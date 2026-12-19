//! The design-space tool: generic designs made of the automaton (κ reacting
//! inside each cell) and the pheromone (hunts, leak between chemicals,
//! spread along trails, drifts that move the trails each round), on 16 or
//! 64 cells of 8 chemicals. It holds the trail model, the SAT encoder and
//! the search that found the design in `designs/pherohash.txt`. It is not
//! part of the hash; `rust/tests/pherohash.rs` checks that the hash's round
//! function is the design this tool proves things about.
//!
//! A round: κ on every cell, then the hunts, the leak, the spread, and the
//! round constants. Every step is invertible by construction:
//!
//! * κ on 8 cells (8 is not a multiple of 6);
//! * a hunt `prey ^= mv(pred) & !mv(other)` leaves `pred` and `other`
//!   unchanged (a Feistel step);
//! * a leak step `dst ^= XOR of mv(src)` with `dst != src`;
//! * a spread `x ^= XOR of mv(x)` over an even number of distinct nonzero
//!   moves: the cells form a 2-group, so in its group algebra over GF(2) an
//!   element is a unit exactly when it has an odd number of terms.
//!
//! The SAT model ([`min_active`]) bounds the number of active cells (cells
//! with a nonzero difference or mask at the κ input) over a window of
//! rounds. It relaxes κ to "active in iff active out" and each hunt's AND to
//! "output may be active only if an input is", so every real trail satisfies
//! it and an UNSAT answer is a proof.

/// Number of rows (chemicals).
pub const ROWS: usize = 8;
/// A state in the tool: eight rows of up to 64 cells (a 16-cell design uses
/// the low 16 bits of each row).
pub type State = [u64; ROWS];
/// Rounds for which the tool has round constants.
pub const RC_ROUNDS: usize = 256;

const fn make_rc() -> [[u64; ROWS]; RC_ROUNDS] {
    let mut rc = [[0u64; ROWS]; RC_ROUNDS];
    let mut s = crate::RC_SEED;
    let mut r = 0;
    while r < RC_ROUNDS {
        let mut i = 0;
        while i < ROWS {
            let mut k = 0;
            while k < 64 {
                s = (s << 1) ^ if s >> 63 == 1 { crate::RC_POLY } else { 0 };
                k += 1;
            }
            rc[r][i] = s;
            i += 1;
        }
        r += 1;
    }
    rc
}
/// The round-constant stream of the specification, 64 bits per constant; a
/// design with 16 cells uses the low 16 bits.
pub static RC: [[u64; ROWS]; RC_ROUNDS] = make_rc();

/// κ on the 8 chemicals of every cell at once.
pub fn kappa_columns(s: &mut State) {
    let x = *s;
    for i in 0..ROWS {
        let n1 = !x[(i + 1) % ROWS];
        s[i] = x[i] ^ (n1 & x[(i + 2) % ROWS]) ^ (n1 & !x[(i + 3) % ROWS] & x[(i + 4) % ROWS]);
    }
}

/// A small deterministic generator, so the tool needs no dependencies.
pub fn next_rand(seed: &mut u64) -> u64 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 7;
    *seed ^= *seed << 17;
    *seed
}
use std::prelude::rust_2024::*;
use std::{format, process::Command, vec};

/// A move: an offset in each dimension of the geometry (unused ones 0).
pub type Mv = [i32; 3];

/// The cells: a torus with the given side lengths (innermost first), whose
/// product is 64. Cell `j` has coordinates `j = x + n0 (y + n1 z)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Geo {
    pub dims: Vec<u32>,
}

/// Replicate the low `p` bits of `pat` across the word.
fn rep(pat: u64, p: u32) -> u64 {
    if p == 64 { pat } else { pat.wrapping_mul(u64::MAX / ((1u64 << p) - 1)) }
}

/// Rotate each `p`-bit block left by `k`: cell `c` of a block moves to
/// `c + k mod p`.
fn block_rot(x: u64, p: u32, k: u32) -> u64 {
    if k == 0 {
        return x;
    }
    if p == 64 {
        return x.rotate_left(k);
    }
    let lo = rep((1u64 << (p - k)) - 1, p);
    ((x & lo) << k) | ((x & !lo) >> (p - k))
}

impl Geo {
    pub fn parse(s: &str) -> Option<Geo> {
        let dims: Vec<u32> = s.split('x').map(|d| d.parse().ok()).collect::<Option<_>>()?;
        (dims.len() <= 3 && [16, 64].contains(&dims.iter().product::<u32>()) && dims.iter().all(|d| d.is_power_of_two()))
            .then_some(Geo { dims })
    }
    /// Number of cells: 16 or 64.
    pub fn cells(&self) -> usize {
        self.dims.iter().product::<u32>() as usize
    }
    /// The bits of a row that hold cells.
    pub fn mask(&self) -> u64 {
        if self.cells() == 64 { u64::MAX } else { (1u64 << self.cells()) - 1 }
    }
    pub fn name(&self) -> String {
        self.dims.iter().map(|d| d.to_string()).collect::<Vec<_>>().join("x")
    }
    fn norm(&self, m: &Mv) -> [u32; 3] {
        core::array::from_fn(|d| self.dims.get(d).map_or(0, |&n| m[d].rem_euclid(n as i32) as u32))
    }
    pub fn is_zero(&self, m: &Mv) -> bool {
        self.norm(m) == [0; 3]
    }
    pub fn same(&self, a: &Mv, b: &Mv) -> bool {
        self.norm(a) == self.norm(b)
    }
    /// Move every cell's content by `m`.
    pub fn mv(&self, mut x: u64, m: &Mv) -> u64 {
        let k = self.norm(m);
        let mut b = 1;
        for (d, &n) in self.dims.iter().enumerate() {
            x = block_rot(x, b * n, b * k[d]);
            b *= n;
        }
        x
    }
    /// The cell that cell `c` moves to under `m`.
    pub fn add(&self, c: usize, m: &Mv) -> usize {
        let k = self.norm(m);
        let (mut out, mut b, mut rest) = (0, 1, c as u32);
        for (d, &n) in self.dims.iter().enumerate() {
            out += b * ((rest % n + k[d]) % n);
            rest /= n;
            b *= n;
        }
        out as usize
    }
}

fn scale(m: &Mv, r: i32) -> Mv {
    core::array::from_fn(|d| m[d] * r)
}
fn plus(a: &Mv, b: &Mv) -> Mv {
    core::array::from_fn(|d| a[d] + b[d])
}
fn neg(a: &Mv) -> Mv {
    core::array::from_fn(|d| -a[d])
}

/// `prey ^= mv(pred, pm) & !mv(other, om)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hunt {
    pub prey: usize,
    pub pred: usize,
    pub pm: Mv,
    pub other: usize,
    pub om: Mv,
}

/// One point of the design space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Design {
    pub geo: Geo,
    /// Leak step `k` (k = 0..7, in order): chemical `(k + jump) mod 8` takes
    /// in chemical `k` from the cells at these moves.
    pub leak: Vec<Vec<Mv>>,
    pub jump: usize,
    /// Spread for chemical `i`: these moves of itself, plus itself.
    pub spread: Vec<Vec<Mv>>,
    /// Moving ants: in round `r` every move of leak step `k` is shifted by
    /// `r * ldrift[k]`, and every move of spread `i` by `r * sdrift[i]`.
    pub ldrift: Vec<Mv>,
    pub sdrift: Vec<Mv>,
    pub hunts: Vec<Hunt>,
}

impl Design {
    /// The first design, v0, with κ across the cells only (v0 also ran κ
    /// along the rows on odd rounds).
    pub fn v0() -> Design {
        const LEAK: [(i32, i32); 8] = [(1, -3), (3, -7), (7, -15), (15, -2), (2, -5), (5, -11), (11, -23), (23, -1)];
        const SPREAD: [(i32, i32); 8] = [(1, 4), (2, 11), (5, 19), (7, 30), (9, 23), (13, 41), (17, 50), (3, 29)];
        // v0's rot(x, a) takes cell j from cell j + a: a move by -a.
        let m = |a: i32| [-a, 0, 0];
        Design {
            geo: Geo { dims: vec![64] },
            leak: LEAK.iter().map(|&(a, b)| vec![m(a), m(b)]).collect(),
            jump: 1,
            spread: SPREAD.iter().map(|&(a, b)| vec![m(a), m(b)]).collect(),
            ldrift: vec![[0; 3]; 8],
            sdrift: vec![[0; 3]; 8],
            hunts: vec![],
        }
    }

    fn leak_moves(&self, k: usize, r: usize) -> Vec<Mv> {
        self.leak[k].iter().map(|m| plus(m, &scale(&self.ldrift[k], r as i32))).collect()
    }
    fn spread_moves(&self, i: usize, r: usize) -> Vec<Mv> {
        self.spread[i].iter().map(|m| plus(m, &scale(&self.sdrift[i], r as i32))).collect()
    }

    /// Rounds after which every drift returns to the start.
    pub fn period(&self) -> usize {
        let any = self.ldrift.iter().chain(&self.sdrift).any(|d| !self.geo.is_zero(d));
        if any { *self.geo.dims.iter().max().unwrap() as usize } else { 1 }
    }

    /// Invertibility and well-formedness, for every round of the period.
    pub fn check(&self) -> Result<(), String> {
        if self.leak.len() != 8 || self.spread.len() != 8 || self.ldrift.len() != 8 || self.sdrift.len() != 8 {
            return Err("need 8 leak steps, spreads and drifts".into());
        }
        if !(1..8).contains(&self.jump) {
            return Err("jump must be 1..7".into());
        }
        for h in &self.hunts {
            if h.prey == h.pred || h.prey == h.other || h.prey >= 8 || h.pred >= 8 || h.other >= 8 {
                return Err(format!("hunt {h:?} is not invertible"));
            }
        }
        for r in 0..self.period() {
            for i in 0..8 {
                let ms = self.spread_moves(i, r);
                if ms.len() % 2 != 0 {
                    return Err(format!("spread {i} needs an even number of moves"));
                }
                for (a, x) in ms.iter().enumerate() {
                    if self.geo.is_zero(x) || ms[..a].iter().any(|y| self.geo.same(x, y)) {
                        return Err(format!("spread {i} round {r}: moves must be distinct and nonzero"));
                    }
                }
            }
        }
        Ok(())
    }

    /// Hunts, leak and spread of round `r` (everything after κ except the
    /// constants).
    pub fn pheromone(&self, s: &mut State, r: usize) {
        let g = &self.geo;
        for h in &self.hunts {
            s[h.prey] ^= g.mv(s[h.pred], &h.pm) & !g.mv(s[h.other], &h.om);
        }
        for k in 0..8 {
            let src = s[k];
            let dst = (k + self.jump) % 8;
            for m in self.leak_moves(k, r) {
                s[dst] ^= g.mv(src, &m);
            }
        }
        for i in 0..8 {
            let x = s[i];
            for m in self.spread_moves(i, r) {
                s[i] ^= g.mv(x, &m);
            }
        }
    }

    /// Upper bounds on the algebraic degree of every state bit (as a
    /// polynomial in the *input* bits of the rounds so far), after one more
    /// round `r`. `deg[i][c]` is the bound for row `i`, cell `c`. Sound by
    /// the rules deg(a ^ b) <= max, deg(a & b) <= deg a + deg b, deg(!a) =
    /// deg a, and a bijection on n bits has degree <= n - 1 per bit.
    pub fn degree_round(&self, deg: &mut [[u16; 64]; ROWS], r: usize) {
        let g = &self.geo;
        let nc = g.cells();
        let cap = (8 * nc - 1) as u16;
        // κ on every column: bit i = x_i ^ (!x_{i+1} & x_{i+2}) ^ (!x_{i+1} & !x_{i+3} & x_{i+4}).
        let x = *deg;
        for i in 0..ROWS {
            for c in 0..nc {
                let d = |k: usize| x[(i + k) % ROWS][c];
                deg[i][c] = d(0).max(d(1) + d(2)).max(d(1) + d(3) + d(4)).min(cap);
            }
        }
        // src[p] = the cell whose content a move by `m` puts at cell `p`.
        let src = |m: &Mv| -> [usize; 64] {
            let mut t = [0; 64];
            for c in 0..nc {
                t[g.add(c, m)] = c;
            }
            t
        };
        for h in &self.hunts {
            let (sp, so) = (src(&h.pm), src(&h.om));
            let (a, b) = (deg[h.pred], deg[h.other]);
            for p in 0..nc {
                deg[h.prey][p] = deg[h.prey][p].max(a[sp[p]] + b[so[p]]).min(cap);
            }
        }
        for k in 0..8 {
            let from = deg[k];
            let dst = (k + self.jump) % 8;
            for m in self.leak_moves(k, r) {
                let sp = src(&m);
                for p in 0..nc {
                    deg[dst][p] = deg[dst][p].max(from[sp[p]]);
                }
            }
        }
        for i in 0..8 {
            let from = deg[i];
            for m in self.spread_moves(i, r) {
                let sp = src(&m);
                for p in 0..nc {
                    deg[i][p] = deg[i][p].max(from[sp[p]]);
                }
            }
        }
    }

    /// The proven degree bounds after `1..=rounds` rounds starting at round
    /// `r0`, from degree-1 inputs: `(lowest, highest)` bound over the 512
    /// output bits.
    pub fn degree_bounds(&self, r0: usize, rounds: usize) -> Vec<(u16, u16)> {
        let mut deg = [[1u16; 64]; ROWS];
        (0..rounds)
            .map(|t| {
                self.degree_round(&mut deg, r0 + t);
                let nc = self.geo.cells();
                let all = deg.iter().flat_map(|row| row[..nc].iter());
                (*all.clone().min().unwrap(), *all.max().unwrap())
            })
            .collect()
    }

    /// One full round: κ, pheromone, round constant.
    pub fn round(&self, s: &mut State, r: usize) {
        kappa_columns(s);
        self.pheromone(s, r);
        for i in 0..ROWS {
            s[i] ^= RC[r % RC_ROUNDS][i] & self.geo.mask();
        }
    }

    // -- text form ------------------------------------------------------

    fn mv_str(&self, m: &Mv) -> String {
        (0..self.geo.dims.len()).map(|d| m[d].to_string()).collect::<Vec<_>>().join(".")
    }
    fn list_str(&self, ms: &[Mv]) -> String {
        ms.iter().map(|m| self.mv_str(m)).collect::<Vec<_>>().join(",")
    }
    pub fn encode(&self) -> String {
        let groups = |v: &[Vec<Mv>]| v.iter().map(|ms| self.list_str(ms)).collect::<Vec<_>>().join(";");
        let drifts = |v: &[Mv]| v.iter().map(|m| self.mv_str(m)).collect::<Vec<_>>().join(";");
        let hunts = self
            .hunts
            .iter()
            .map(|h| format!("{}/{}/{}/{}/{}", h.prey, h.pred, self.mv_str(&h.pm), h.other, self.mv_str(&h.om)))
            .collect::<Vec<_>>()
            .join(";");
        format!(
            "geo={} jump={} leak={} ldrift={} spread={} sdrift={} hunt={}",
            self.geo.name(),
            self.jump,
            groups(&self.leak),
            drifts(&self.ldrift),
            groups(&self.spread),
            drifts(&self.sdrift),
            hunts
        )
    }
    pub fn decode(s: &str) -> Option<Design> {
        let mut d = Design::v0();
        let mvp = |t: &str| -> Option<Mv> {
            let v: Vec<i32> = t.split('.').map(|x| x.parse().ok()).collect::<Option<_>>()?;
            (v.len() <= 3).then(|| core::array::from_fn(|i| v.get(i).copied().unwrap_or(0)))
        };
        let list = |t: &str| -> Option<Vec<Mv>> {
            if t.is_empty() { Some(vec![]) } else { t.split(',').map(mvp).collect() }
        };
        for kv in s.split_whitespace() {
            let (k, v) = kv.split_once('=')?;
            match k {
                "geo" => d.geo = Geo::parse(v)?,
                "jump" => d.jump = v.parse().ok()?,
                "leak" => d.leak = v.split(';').map(list).collect::<Option<_>>()?,
                "spread" => d.spread = v.split(';').map(list).collect::<Option<_>>()?,
                "ldrift" => d.ldrift = v.split(';').map(mvp).collect::<Option<_>>()?,
                "sdrift" => d.sdrift = v.split(';').map(mvp).collect::<Option<_>>()?,
                "hunt" => {
                    d.hunts = if v.is_empty() {
                        vec![]
                    } else {
                        v.split(';')
                            .map(|h| {
                                let p: Vec<&str> = h.split('/').collect();
                                (p.len() == 5).then_some(())?;
                                Some(Hunt {
                                    prey: p[0].parse().ok()?,
                                    pred: p[1].parse().ok()?,
                                    pm: mvp(p[2])?,
                                    other: p[3].parse().ok()?,
                                    om: mvp(p[4])?,
                                })
                            })
                            .collect::<Option<_>>()?
                    }
                }
                _ => return None,
            }
        }
        Some(d)
    }
}

// ---------------------------------------------------------------------------
// SAT model.
// ---------------------------------------------------------------------------

/// Which kind of trail a bound is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Differential,
    Linear,
}

#[derive(Default)]
struct Cnf {
    vars: u32,
    clauses: Vec<Vec<i32>>,
}

impl Cnf {
    fn var(&mut self) -> i32 {
        self.vars += 1;
        self.vars as i32
    }
    fn vars(&mut self, n: usize) -> Vec<i32> {
        (0..n).map(|_| self.var()).collect()
    }
    fn add(&mut self, c: Vec<i32>) {
        self.clauses.push(c);
    }
    fn or(&mut self, xs: &[i32]) -> i32 {
        let y = self.var();
        for &x in xs {
            self.add(vec![-x, y]);
        }
        let mut c = vec![-y];
        c.extend_from_slice(xs);
        self.add(c);
        y
    }
    /// A new literal equal to the XOR of `xs` (2 or more).
    fn xor(&mut self, xs: &[i32]) -> i32 {
        let mut acc = xs[0];
        for &x in &xs[1..] {
            let t = self.var();
            self.add(vec![-t, acc, x]);
            self.add(vec![-t, -acc, -x]);
            self.add(vec![t, -acc, x]);
            self.add(vec![t, acc, -x]);
            acc = t;
        }
        acc
    }
    /// A fresh literal that may be true only if one of `xs` is.
    fn maybe(&mut self, xs: &[i32]) -> i32 {
        let z = self.var();
        let mut c = vec![-z];
        c.extend_from_slice(xs);
        self.add(c);
        z
    }
    /// At most `k` of `xs` (sequential counter, Sinz 2005). Returns the
    /// counter: `s[i][j]` is forced true when at least `j + 1` of
    /// `xs[..=i]` are (empty when `k == 0` or `k >= xs.len()`).
    fn at_most(&mut self, xs: &[i32], k: usize) -> Vec<Vec<i32>> {
        let n = xs.len();
        if k >= n {
            return Vec::new();
        }
        if k == 0 {
            for &x in xs {
                self.add(vec![-x]);
            }
            return Vec::new();
        }
        let s: Vec<Vec<i32>> = (0..n).map(|_| self.vars(k)).collect();
        self.add(vec![-xs[0], s[0][0]]);
        for j in 1..k {
            self.add(vec![-s[0][j]]);
        }
        for i in 1..n {
            self.add(vec![-xs[i], s[i][0]]);
            self.add(vec![-s[i - 1][0], s[i][0]]);
            for j in 1..k {
                self.add(vec![-xs[i], -s[i - 1][j - 1], s[i][j]]);
                self.add(vec![-s[i - 1][j], s[i][j]]);
            }
            self.add(vec![-xs[i], -s[i - 1][k - 1]]);
        }
        s
    }
    /// At most `c` of the first `p` literals counted by `s` (a counter
    /// from [`Self::at_most`] with bound `k`); `c < 0` makes the CNF UNSAT.
    fn cap(&mut self, s: &[Vec<i32>], p: usize, c: isize, k: usize) {
        if c < 0 {
            let v = self.var();
            self.add(vec![v]);
            self.add(vec![-v]);
        } else if p > 0 && !s.is_empty() && (c as usize) < k {
            self.add(vec![-s[p - 1][c as usize]]);
        }
    }
    fn dimacs(&self) -> String {
        let mut out = format!("p cnf {} {}\n", self.vars, self.clauses.len());
        for c in &self.clauses {
            for l in c {
                out += &format!("{l} ");
            }
            out += "0\n";
        }
        out
    }
}

/// A symbolic state: one literal per bit, index `row * 64 + cell`.
type Sym = Vec<i32>;

impl Design {
    /// Differences forward through the pheromone of round `r`.
    fn sym_forward(&self, f: &mut Cnf, mut s: Sym, r: usize, cost: &mut Vec<i32>) -> Sym {
        let g = &self.geo;
        for h in &self.hunts {
            for c in 0..self.geo.cells() {
                let (p, o) = (s[h.pred * 64 + g.add(c, &neg(&h.pm))], s[h.other * 64 + g.add(c, &neg(&h.om))]);
                // An AND with an active input passes each output value with
                // probability 1/2: 1 bit.
                let active = f.or(&[p, o]);
                cost.push(active);
                let z = f.maybe(&[active]);
                s[h.prey * 64 + c] = f.xor(&[s[h.prey * 64 + c], z]);
            }
        }
        for k in 0..8 {
            let dst = (k + self.jump) % 8;
            let ms = self.leak_moves(k, r);
            if ms.is_empty() {
                continue;
            }
            let src: Vec<i32> = s[k * 64..k * 64 + 64].to_vec();
            for c in 0..self.geo.cells() {
                let mut xs = vec![s[dst * 64 + c]];
                xs.extend(ms.iter().map(|m| src[g.add(c, &neg(m))]));
                s[dst * 64 + c] = f.xor(&xs);
            }
        }
        for i in 0..8 {
            let ms = self.spread_moves(i, r);
            let old: Vec<i32> = s[i * 64..i * 64 + 64].to_vec();
            for c in 0..self.geo.cells() {
                let mut xs = vec![old[c]];
                xs.extend(ms.iter().map(|m| old[g.add(c, &neg(m))]));
                s[i * 64 + c] = f.xor(&xs);
            }
        }
        s
    }

    /// Masks backward through the pheromone of round `r` (its transpose,
    /// with each hunt's AND relaxed).
    fn sym_backward(&self, f: &mut Cnf, mut s: Sym, r: usize, cost: &mut Vec<i32>) -> Sym {
        let g = &self.geo;
        for i in 0..8 {
            let ms = self.spread_moves(i, r);
            let old: Vec<i32> = s[i * 64..i * 64 + 64].to_vec();
            for c in 0..self.geo.cells() {
                let mut xs = vec![old[c]];
                xs.extend(ms.iter().map(|m| old[g.add(c, m)]));
                s[i * 64 + c] = f.xor(&xs);
            }
        }
        for k in (0..8).rev() {
            let dst = (k + self.jump) % 8;
            let ms = self.leak_moves(k, r);
            if ms.is_empty() {
                continue;
            }
            for c in 0..self.geo.cells() {
                let mut xs = vec![s[k * 64 + c]];
                xs.extend(ms.iter().map(|m| s[dst * 64 + g.add(c, m)]));
                s[k * 64 + c] = f.xor(&xs);
            }
        }
        for h in self.hunts.iter().rev() {
            for c in 0..self.geo.cells() {
                let u = s[h.prey * 64 + c];
                // An AND under an active mask has correlation ±1/2: 2 bits.
                cost.push(u);
                cost.push(u);
                let (pc, oc) = (g.add(c, &neg(&h.pm)), g.add(c, &neg(&h.om)));
                let w = f.maybe(&[u]);
                s[h.pred * 64 + pc] = f.xor(&[s[h.pred * 64 + pc], w]);
                let w = f.maybe(&[u]);
                s[h.other * 64 + oc] = f.xor(&[s[h.other * 64 + oc], w]);
            }
        }
        s
    }

    /// The model for `n` rounds starting at round `start`, weight at most
    /// `k` bits: 2 per active cell (κ's minimum is 2.19 bits differential,
    /// 2 linear) and 1 (differential) or 2 (linear) per active AND of a
    /// hunt. Cell 0 is active in the first round: every step commutes with
    /// moving all cells, so this loses no trail. Returns the CNF and the
    /// cost literals (a literal listed twice weighs 2).
    fn model(&self, n: usize, start: usize, k: usize, kind: Kind) -> (Cnf, Vec<i32>) {
        let (f, units, _, _) = self.model_full(n, start, k, kind, &[], None);
        (f, units)
    }

    /// [`Self::model`], also returning the κ inputs `a[t]` and outputs `e[t]`.
    ///
    /// `known[m]` (for `0 < m < n`, where given) is a proven lower bound on
    /// every `m`-round window, whatever its start. It adds redundant
    /// clauses that prune the search (Matsui's bounding, as SAT clauses):
    /// the rounds before round `t` weigh at most `k - known[n - t]`, and the
    /// rounds after round `t` at most `k - known[t + 1]`. They remove no
    /// trail of weight at most `k` when the known bounds are true: each
    /// window starts with an active cell, because no step of the model
    /// can turn a nonzero state into zero (κ keeps activity, the linear
    /// steps are invertible, and a relaxed hunt changes only its prey,
    /// and only while its predator or the other cell is active).
    ///
    /// `cube = Some(c)` keeps only trails with exactly `c[t]` active cells
    /// in round `t`. Every trail is in the cube of its own counts, so the
    /// cubes over every count vector cover the model: all UNSAT is a proof.
    fn model_full(
        &self,
        n: usize,
        start: usize,
        k: usize,
        kind: Kind,
        known: &[usize],
        cube: Option<&[usize]>,
    ) -> (Cnf, Vec<i32>, Vec<Sym>, Vec<Sym>) {
        let mut f = Cnf::default();
        let cell_or = |f: &mut Cnf, s: &Sym| -> Vec<i32> {
            (0..self.geo.cells()).map(|c| f.or(&(0..8).map(|i| s[i * 64 + c]).collect::<Vec<_>>())).collect()
        };
        let mut a: Vec<Sym> = vec![f.vars(512)];
        let mut es: Vec<Sym> = Vec::new();
        let mut units = Vec::new();
        // Where each round's κ cost starts in `units`, and where it ends.
        let (mut begins, mut ends) = (Vec::new(), Vec::new());
        for t in 0..n {
            let act = cell_or(&mut f, &a[t]);
            begins.push(units.len());
            if let Some(c) = cube {
                f.at_most(&act, c[t]);
                f.at_most(&act.iter().map(|x| -x).collect::<Vec<_>>(), self.geo.cells() - c[t]);
            }
            if t == 0 {
                f.add(vec![act[0]]);
            }
            units.extend_from_slice(&act);
            units.extend_from_slice(&act);
            ends.push(units.len());
            if t + 1 == n {
                break;
            }
            let r = start + t;
            // e: the other side of κ in round t.
            let (e, next) = match kind {
                Kind::Differential => {
                    let e = f.vars(512);
                    let next = self.sym_forward(&mut f, e.clone(), r, &mut units);
                    (e, next)
                }
                Kind::Linear => {
                    let next = f.vars(512);
                    let e = self.sym_backward(&mut f, next.clone(), r, &mut units);
                    (e, next)
                }
            };
            let out = cell_or(&mut f, &e);
            for c in 0..self.geo.cells() {
                f.add(vec![-act[c], out[c]]);
                f.add(vec![act[c], -out[c]]);
            }
            a.push(next);
            es.push(e);
        }
        let s = f.at_most(&units, k);
        let kn = |m: usize| known.get(m).copied().unwrap_or(0) as isize;
        if known.len() > 1 {
            let len = units.len();
            let rev: Vec<i32> = units.iter().rev().copied().collect();
            let s2 = f.at_most(&rev, k);
            for t in 1..n {
                f.cap(&s, begins[t], k as isize - kn(n - t), k);
            }
            for t in 0..n - 1 {
                f.cap(&s2, len - ends[t], k as isize - kn(t + 1), k);
            }
        }
        (f, units, a, es)
    }
}

/// Path to CaDiCaL: `$CADICAL`, else the copy bundled with the Lean toolchain.
pub fn cadical() -> String {
    if let Ok(p) = std::env::var("CADICAL") {
        return p;
    }
    let home = std::env::var("HOME").unwrap_or_default();
    if let Ok(rd) = std::fs::read_dir(format!("{home}/.elan/toolchains")) {
        for e in rd.flatten() {
            let c = e.path().join("bin/cadical");
            if c.exists() {
                return c.to_string_lossy().into_owned();
            }
        }
    }
    "cadical".into()
}

#[allow(dead_code)]
enum Answer {
    Sat(usize, Vec<bool>),
    Unsat,
    Unknown,
}

fn solve(f: &Cnf, units: &[i32], timeout: u32) -> Answer {
    static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let id = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("eco-{}-{id}.cnf", std::process::id()));
    std::fs::write(&path, f.dimacs()).unwrap();
    let out = Command::new(cadical())
        .args(["-q", "-t", &timeout.to_string()])
        .arg(&path)
        .output()
        .expect("run cadical");
    let _ = std::fs::remove_file(&path);
    match out.status.code() {
        Some(10) => {
            let mut val = vec![false; f.vars as usize + 1];
            for l in String::from_utf8_lossy(&out.stdout).lines().filter(|l| l.starts_with("v ")) {
                for t in l[2..].split_whitespace() {
                    let n: i64 = t.parse().unwrap();
                    if n > 0 {
                        val[n as usize] = true;
                    }
                }
            }
            Answer::Sat(units.iter().filter(|&&u| val[u as usize]).count(), val)
        }
        Some(20) => Answer::Unsat,
        _ => Answer::Unknown,
    }
}

/// Bounds on the minimum trail weight, in bits, over `n` rounds starting
/// at round `start`: `lo` is proven (UNSAT below it), `hi` is the weight of
/// a trail the model allows. `lo == hi` means the model's minimum is known
/// exactly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub lo: usize,
    pub hi: usize,
}

/// Search down from a satisfying trail; if a step times out, search up
/// from below for the proven part. `timeout` is per solver call, seconds.
pub fn min_active(d: &Design, n: usize, start: usize, kind: Kind, timeout: u32) -> Bound {
    let mut hi = d.geo.cells() * (2 * n + 2 * d.hunts.len() * n);
    let mut k = hi;
    loop {
        let (f, units) = d.model(n, start, k, kind);
        match solve(&f, &units, timeout) {
            Answer::Sat(c, _) => {
                hi = c;
                if c <= 2 {
                    return Bound { lo: c, hi: c };
                }
                k = c - 1;
            }
            Answer::Unsat => return Bound { lo: k + 1, hi },
            Answer::Unknown => break,
        }
    }
    // The proven part, from below: the first round always has an active cell.
    let mut lo = 2;
    for k in 2..hi {
        let (f, units) = d.model(n, start, k, kind);
        match solve(&f, &units, timeout) {
            Answer::Unsat => lo = k + 1,
            _ => break,
        }
    }
    Bound { lo, hi }
}

/// Proven bounds on every window of `1..=n` rounds (index `m` is the
/// `m`-round window; index 0 is unused), minimum over every start round.
/// Each window starts from the composition bound of the shorter ones and
/// climbs: each solver call asks for a trail of weight at most `k`, `jobs`
/// values of `k` at once; any UNSAT proves `lo > k`, any trail found caps
/// `hi`. The shorter windows prune each call (see [`Design::model_full`]).
/// Stops a window when a whole batch times out. `given[m]`, where present,
/// is a bound on the `m`-round window proven before (it raises the floor).
/// `log` sees each window.
pub fn window_bounds(d: &Design, n: usize, kind: Kind, timeout: u32, jobs: usize, given: &[usize], log: &mut dyn FnMut(usize, Bound)) -> Vec<Bound> {
    let mut b = vec![Bound { lo: 0, hi: 0 }, Bound { lo: 2, hi: 2 }];
    log(1, b[1]);
    for m in 2..=n {
        let known: Vec<usize> = b.iter().map(|x| x.lo).collect();
        let floor = (1..m).map(|a| known[a] + known[m - a]).max().unwrap().max(given.get(m).copied().unwrap_or(0));
        let mut w = Bound { lo: usize::MAX, hi: usize::MAX };
        for start in 0..d.period() {
            let (mut lo, mut hi) = (floor, usize::MAX);
            loop {
                let ks: Vec<usize> = (lo..hi.min(lo + jobs)).collect();
                if ks.is_empty() {
                    break;
                }
                let answers: Vec<(usize, Answer)> = std::thread::scope(|s| {
                    let hs: Vec<_> = ks
                        .iter()
                        .map(|&k| {
                            let known = &known;
                            s.spawn(move || {
                                let (f, units, _, _) = d.model_full(m, start, k, kind, known, None);
                                (k, solve(&f, &units, timeout))
                            })
                        })
                        .collect();
                    hs.into_iter().map(|h| h.join().unwrap()).collect()
                });
                let mut progress = false;
                for (k, a) in answers {
                    match a {
                        Answer::Unsat => {
                            if k + 1 > lo {
                                lo = k + 1;
                                progress = true;
                            }
                        }
                        Answer::Sat(c, _) => hi = hi.min(c),
                        Answer::Unknown => {}
                    }
                }
                if !progress {
                    break;
                }
            }
            w = Bound { lo: w.lo.min(lo), hi: w.hi.min(hi) };
        }
        log(m, w);
        b.push(w);
    }
    b
}

/// Whether every `n`-round trail weighs at least `w` bits: `Some(true)` is
/// a proof (UNSAT at `w - 1`), `Some(false)` means a lighter trail exists
/// in the model (its weight is returned too), `None` a timeout. `known`
/// as in [`Design::model_full`].
pub fn at_least(d: &Design, n: usize, start: usize, kind: Kind, w: usize, known: &[usize], timeout: u32) -> (Option<bool>, Option<usize>) {
    let (f, units, _, _) = d.model_full(n, start, w - 1, kind, known, None);
    match solve(&f, &units, timeout) {
        Answer::Unsat => (Some(true), None),
        Answer::Sat(c, _) => (Some(false), Some(c)),
        Answer::Unknown => (None, None),
    }
}

/// [`at_least`], split into cubes by the number of active cells in each
/// round (see [`Design::model_full`]), solved `jobs` at a time. Every
/// round has an active cell (see [`Design::model_full`]). Cubes that the known windows
/// already rule out are skipped: in any window the hunts weigh at least
/// what the window's bound leaves after its cells, and the windows
/// `[t, t + 1]` hold disjoint hunts. `log` sees each cube's answer and
/// seconds. Also returns the lightest trail weight a cube found.
/// The cubes `at_least_cubes` solves for "some `n`-round trail weighs at
/// most `k` bits": every vector of per-round active-cell counts in `1..=k/2`
/// with `2 * sum <= k`, except those [`cube_pruned`] rules out.
pub fn cube_list(n: usize, k: usize, two: usize) -> Vec<Vec<usize>> {
    let mut cubes: Vec<Vec<usize>> = vec![vec![]];
    for _ in 0..n {
        cubes = cubes
            .into_iter()
            .flat_map(|c| (1..=k / 2).map(move |j| [c.clone(), vec![j]].concat()))
            .filter(|c| 2 * c.iter().sum::<usize>() <= k)
            .collect();
    }
    cubes.retain(|c| !cube_pruned(c, k, two));
    cubes
}

/// A cube is dropped when its cells plus the hunts the 2-round bound `two`
/// forces already exceed `k`: in a window of two rounds the hunts weigh at
/// least `two` minus the window's cell weight, and windows 0-1, 2-3, ...
/// (or 1-2, 3-4, ...) are disjoint.
pub fn cube_pruned(c: &[usize], k: usize, two: usize) -> bool {
    let n = c.len();
    let cells = 2 * c.iter().sum::<usize>();
    let hunts = |from: usize| -> usize { (from..n.saturating_sub(1)).step_by(2).map(|t| two.saturating_sub(2 * (c[t] + c[t + 1]))).sum() };
    cells + hunts(0).max(hunts(1)) > k
}

/// Writes `dir/c<counts>.cnf` and an LRAT proof `dir/c<counts>.lrat` for
/// every cube of [`cube_list`]: the capped model (windows bounded by
/// `known`) restricted to that cube. Returns the cubes whose CNF is UNSAT.
#[allow(clippy::too_many_arguments)]
pub fn certify_cubes(d: &Design, n: usize, start: usize, kind: Kind, w: usize, known: &[usize], dir: &str, jobs: usize) -> (usize, Vec<Vec<usize>>) {
    let k = w - 1;
    let cubes = cube_list(n, k, known.get(2).copied().unwrap_or(0));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let bad = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let Some(c) = cubes.get(i) else { break };
                    let stem = format!("{dir}/c{}", c.iter().map(|x| x.to_string()).collect::<Vec<_>>().join("-"));
                    let (f, _, _, _) = d.model_full(n, start, k, kind, known, Some(c));
                    std::fs::write(format!("{stem}.cnf"), f.dimacs()).unwrap();
                    let out = Command::new(cadical()).args(["-q", "--lrat=true", "--binary=false", &format!("{stem}.cnf"), &format!("{stem}.lrat")]).output().expect("run cadical");
                    if out.status.code() != Some(20) {
                        bad.lock().unwrap().push(c.clone());
                    }
                }
            });
        }
    });
    (cubes.len(), bad.into_inner().unwrap())
}

#[allow(clippy::too_many_arguments)]
pub fn at_least_cubes(
    d: &Design,
    n: usize,
    start: usize,
    kind: Kind,
    w: usize,
    known: &[usize],
    timeout: u32,
    jobs: usize,
    log: &(dyn Fn(&[usize], Option<bool>, f64) + Sync),
) -> (Option<bool>, Option<usize>) {
    let k = w - 1;
    let mut cubes = cube_list(n, k, known.get(2).copied().unwrap_or(0));
    if std::env::var("ECO_ORDER").as_deref() == Ok("heavy") {
        // To find trails rather than prove: the fullest cubes first.
        cubes.sort_by_key(|c| std::cmp::Reverse(c.iter().sum::<usize>()));
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let (proven, open) = (std::sync::atomic::AtomicBool::new(true), std::sync::atomic::AtomicBool::new(false));
    let lightest = std::sync::atomic::AtomicUsize::new(usize::MAX);
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    if i >= cubes.len() || open.load(std::sync::atomic::Ordering::SeqCst) {
                        break;
                    }
                    let t = std::time::Instant::now();
                    let (f, units, _, _) = d.model_full(n, start, k, kind, known, Some(&cubes[i]));
                    let r = match solve(&f, &units, timeout) {
                        Answer::Unsat => Some(true),
                        Answer::Sat(c, _) => {
                            lightest.fetch_min(c, std::sync::atomic::Ordering::SeqCst);
                            Some(false)
                        }
                        Answer::Unknown => None,
                    };
                    log(&cubes[i], r, t.elapsed().as_secs_f64());
                    match r {
                        Some(true) => {}
                        Some(false) => {
                            proven.store(false, std::sync::atomic::Ordering::SeqCst);
                            open.store(true, std::sync::atomic::Ordering::SeqCst);
                        }
                        None => proven.store(false, std::sync::atomic::Ordering::SeqCst),
                    }
                }
            });
        }
    });
    let l = lightest.load(std::sync::atomic::Ordering::SeqCst);
    let l = (l != usize::MAX).then_some(l);
    if open.load(std::sync::atomic::Ordering::SeqCst) {
        (Some(false), l)
    } else if proven.load(std::sync::atomic::Ordering::SeqCst) {
        (Some(true), l)
    } else {
        (None, l)
    }
}

/// One pheromone layer, linear masks, hunt-free designs: the fewest active
/// cells on one side when the other side has exactly `s` active cells.
/// `before = true`: masks `x` after the layer with `s` cells, count the
/// cells of `L^T x` (the κ outputs a round earlier); `false`: `L^T y`
/// has `s` cells, count the cells of `y`. Ascends from `from` and returns
/// the proven bound (`lo`) and, if found, the minimum (`hi == lo`).
pub fn one_layer_min(d: &Design, s: usize, before: bool, from: usize, timeout: u32) -> Bound {
    let mut m = from;
    loop {
        match one_layer(d, s, before, m, timeout) {
            Answer::Unsat => m += 1,
            Answer::Sat(c, _) => return Bound { lo: m.min(c), hi: c },
            Answer::Unknown => return Bound { lo: m, hi: usize::MAX },
        }
    }
}

/// [`one_layer_min`]'s question for one bound: is the counted side at
/// least `w` cells? `Some(true)` is a proof.
pub fn one_layer_at_least(d: &Design, s: usize, before: bool, w: usize, timeout: u32) -> Option<bool> {
    match one_layer(d, s, before, w - 1, timeout) {
        Answer::Unsat => Some(true),
        Answer::Sat(..) => Some(false),
        Answer::Unknown => None,
    }
}

fn one_layer(d: &Design, s: usize, before: bool, m: usize, timeout: u32) -> Answer {
    assert!(d.hunts.is_empty() && d.period() == 1, "needs a linear pheromone");
    {
        let mut f = Cnf::default();
        let x = f.vars(512);
        let mut cost = Vec::new();
        let y = d.sym_backward(&mut f, x.clone(), 0, &mut cost);
        let cells = |f: &mut Cnf, v: &Sym| -> Vec<i32> {
            (0..d.geo.cells()).map(|c| f.or(&(0..8).map(|i| v[i * 64 + c]).collect::<Vec<_>>())).collect()
        };
        let (cx, cy) = (cells(&mut f, &x), cells(&mut f, &y));
        let (fixed, counted) = if before { (cx, cy) } else { (cy, cx) };
        // Cell 0 of the fixed side is active (translation symmetry).
        f.add(vec![fixed[0]]);
        f.at_most(&fixed, s);
        f.at_most(&fixed.iter().map(|v| -v).collect::<Vec<_>>(), d.geo.cells() - s);
        f.at_most(&counted, m);
        solve(&f, &counted, timeout)
    }
}

/// Write the CNF for "every `n`-round trail weighs at least `w` bits" to
/// `stem.cnf` and, if CaDiCaL finds it UNSAT, its text LRAT proof to
/// `stem.lrat`, for checking in Lean (`lean/PheroHash/Certs.lean`).
/// Returns whether the proof was written. No timeout.
/// The DIMACS text [`certify`] writes: deterministic, so anyone can
/// regenerate it and compare hashes before checking a proof.
pub fn cnf_text(d: &Design, n: usize, start: usize, kind: Kind, w: usize) -> String {
    d.model(n, start, w - 1, kind).0.dimacs()
}

/// Writes `stem.cnf` ("some `n`-round trail starting at round `start` of the
/// period weighs at most `w - 1` bits": the plain model, no known-window
/// caps) and CaDiCaL's text LRAT proof `stem.lrat`. True if UNSAT.
pub fn certify(d: &Design, n: usize, start: usize, kind: Kind, w: usize, stem: &str) -> bool {
    let cnf = format!("{stem}.cnf");
    let lrat = format!("{stem}.lrat");
    std::fs::write(&cnf, cnf_text(d, n, start, kind, w)).unwrap();
    let out = Command::new(cadical())
        .args(["-q", "--lrat=true", "--binary=false", &cnf, &lrat])
        .output()
        .expect("run cadical");
    out.status.code() == Some(20)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn moves_agree_with_cell_map() {
        let mut seed = 3u64;
        for geo in ["64", "8x8", "4x4x4", "4x16", "2x4x8"] {
            let g = Geo::parse(geo).unwrap();
            for _ in 0..50 {
                seed = next_rand(&mut seed);
                let m: Mv = core::array::from_fn(|d| (seed >> (8 * d)) as i32 % 9 - 4);
                let x = next_rand(&mut seed);
                let y = g.mv(x, &m);
                for c in 0..64 {
                    assert_eq!((x >> c) & 1, (y >> g.add(c, &m)) & 1, "{geo} {m:?}");
                }
            }
        }
    }

    #[test]
    fn window_bounds_match_the_plain_search() {
        // v0's 2-round differential minimum is 12 bits, exactly.
        let d = Design::v0();
        let plain = min_active(&d, 2, 0, Kind::Differential, 120);
        let w = window_bounds(&d, 2, Kind::Differential, 120, 4, &[], &mut |_, _| {});
        assert_eq!(plain, Bound { lo: 12, hi: 12 });
        assert_eq!(w[2].lo, 12);
    }

    #[test]
    fn cubes_agree_with_one_call() {
        // v0, 2 rounds: at least 12 bits (proven), not at least 13.
        let d = Design::v0();
        let known = [0, 2];
        let q = |w| at_least_cubes(&d, 2, 0, Kind::Differential, w, &known, 120, 4, &|_, _, _| {});
        assert_eq!(q(12), (Some(true), None));
        assert_eq!(q(13), (Some(false), Some(12)));
        assert_eq!(at_least(&d, 2, 0, Kind::Differential, 12, &known, 120), (Some(true), None));
    }

    #[test]
    fn certify_writes_proofs_only_for_true_bounds() {
        // 1 round: every trail has an active cell, so >= 2 bits, not >= 3.
        let dir = std::env::temp_dir().join(format!("pherohash-cert-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let stem = dir.join("v0").to_string_lossy().into_owned();
        let d = Design::v0();
        assert!(certify(&d, 1, 0, Kind::Differential, 2, &stem));
        assert!(std::fs::metadata(format!("{stem}.lrat")).unwrap().len() > 0);
        assert!(!certify(&d, 1, 0, Kind::Differential, 3, &stem));
        // A drifting design gets a different CNF at each start round.
        let mut d = Design::v0();
        d.ldrift[0] = [1, 0, 0];
        let cnf = |s| {
            assert!(certify(&d, 2, s, Kind::Differential, 2, &stem));
            std::fs::read(format!("{stem}.cnf")).unwrap()
        };
        assert_ne!(cnf(0), cnf(1));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn degree_bounds_hold_on_random_subspaces() {
        // Restrict 14 random input bits (the rest fixed), take the exact ANF
        // degree of each output bit by a Moebius transform: it can never
        // exceed the bound (restriction only lowers degree).
        let mut seed = 0x1234_5678_9abc_def1u64;
        let mut d = Design::v0();
        d.hunts.push(Hunt { prey: 2, pred: 5, pm: [1, 0, 0], other: 6, om: [-2, 0, 0] });
        for rounds in 1..=2 {
            let bound = {
                let mut deg = [[1u16; 64]; ROWS];
                for t in 0..rounds {
                    d.degree_round(&mut deg, t);
                }
                deg
            };
            let base: State = core::array::from_fn(|_| next_rand(&mut seed));
            let vars: Vec<usize> = (0..14).map(|_| (next_rand(&mut seed) % 512) as usize).collect();
            let mut vars = vars;
            vars.sort();
            vars.dedup();
            let m = vars.len();
            // truth tables of the 512 output bits over the m free input bits
            let mut tt = vec![[0u64; 8]; 1 << m];
            for (x, out) in tt.iter_mut().enumerate() {
                let mut s = base;
                for (j, &v) in vars.iter().enumerate() {
                    let bit = ((x >> j) & 1) as u64;
                    s[v / 64] = (s[v / 64] & !(1 << (v % 64))) | (bit << (v % 64));
                }
                for t in 0..rounds {
                    d.round(&mut s, t);
                }
                *out = s;
            }
            for i in 0..ROWS {
                for c in 0..64 {
                    let mut f: Vec<u8> = tt.iter().map(|o| ((o[i] >> c) & 1) as u8).collect();
                    for j in 0..m {
                        for x in 0..f.len() {
                            if x >> j & 1 == 1 {
                                f[x] ^= f[x ^ (1 << j)];
                            }
                        }
                    }
                    let real = (0..f.len()).filter(|&x| f[x] == 1).map(|x| x.count_ones()).max().unwrap_or(0);
                    assert!(real as u16 <= bound[i][c], "rounds {rounds} bit ({i},{c}): degree {real} > bound {}", bound[i][c]);
                }
            }
        }
    }

    #[test]
    fn text_form_round_trips() {
        let mut d = Design::v0();
        d.geo = Geo::parse("8x8").unwrap();
        d.leak[0] = vec![[1, -2, 0]];
        d.ldrift[3] = [1, 1, 0];
        d.hunts = vec![Hunt { prey: 2, pred: 5, pm: [1, 0, 0], other: 6, om: [0, 3, 0] }];
        assert_eq!(Design::decode(&d.encode()).unwrap(), d);
        assert_eq!(Design::decode(&Design::v0().encode()).unwrap(), Design::v0());
    }

    /// Real pairs through a real round satisfy the differential model, so
    /// the model never rules out a real trail.
    #[test]
    fn model_admits_real_trails() {
        let mut seed = 11u64;
        let mut d = Design::random(Geo::parse("8x8").unwrap(), &mut seed);
        d.ldrift[2] = [1, 0, 0];
        d.sdrift[5] = [0, 1, 0];
        d.hunts = vec![
            Hunt { prey: 1, pred: 4, pm: [1, 2, 0], other: 6, om: [3, 0, 0] },
            Hunt { prey: 6, pred: 1, pm: [0, 1, 0], other: 1, om: [5, 5, 0] },
        ];
        d.check().unwrap();
        let fix = |f: &mut Cnf, sym: &Sym, v: &State| {
            for b in 0..512 {
                let bit = (v[b / 64] >> (b % 64)) & 1 == 1;
                f.add(vec![if bit { sym[b] } else { -sym[b] }]);
            }
        };
        for r in 0..6usize {
            let x: State = core::array::from_fn(|_| next_rand(&mut seed));
            // Cell 0 active (the model fixes it), plus one more bit.
            let mut dx = [0u64; 8];
            dx[r % 8] |= 1;
            dx[3] |= 1 << ((r * 7 + 9) % 64);
            let y: State = core::array::from_fn(|i| x[i] ^ dx[i]);
            let (mut kx, mut ky) = (x, y);
            kappa_columns(&mut kx);
            kappa_columns(&mut ky);
            let (mut px, mut py) = (kx, ky);
            d.pheromone(&mut px, r);
            d.pheromone(&mut py, r);
            let (mut f, units, a, e) = d.model_full(2, r, 100_000, Kind::Differential, &[], None);
            fix(&mut f, &a[0], &dx);
            fix(&mut f, &e[0], &core::array::from_fn(|i| kx[i] ^ ky[i]));
            fix(&mut f, &a[1], &core::array::from_fn(|i| px[i] ^ py[i]));
            assert!(matches!(solve(&f, &units, 60), Answer::Sat(..)), "round {r}: real pair rejected");
        }
    }

    /// Without hunts the linear model is exact: fixing the mask after the
    /// pheromone layer forces the mask before it to be L^T u, checked by
    /// <u, L x> = <L^T u, x> on random x.
    #[test]
    fn linear_model_is_the_transpose() {
        let mut seed = 5u64;
        let mut d = Design::random(Geo::parse("4x4x4").unwrap(), &mut seed);
        d.ldrift[1] = [1, 0, 1];
        d.check().unwrap();
        let r = 3;
        let mut u = [0u64; 8];
        u[0] = 1;
        u[5] = 0x8000_0000_0001_0000;
        let (mut f, units, a, e) = d.model_full(2, r, 100_000, Kind::Linear, &[], None);
        for b in 0..512 {
            let bit = (u[b / 64] >> (b % 64)) & 1 == 1;
            f.add(vec![if bit { a[1][b] } else { -a[1][b] }]);
        }
        let Answer::Sat(_, val) = solve(&f, &units, 60) else { core::panic!("unsat") };
        let lit = |l: i32| if l > 0 { val[l as usize] } else { !val[(-l) as usize] };
        let mut ltu = [0u64; 8];
        for b in 0..512 {
            if lit(e[0][b]) {
                ltu[b / 64] |= 1 << (b % 64);
            }
        }
        let dot = |p: &State, q: &State| p.iter().zip(q).map(|(x, y)| (x & y).count_ones()).sum::<u32>() % 2;
        for _ in 0..64 {
            let x: State = core::array::from_fn(|_| next_rand(&mut seed));
            let mut lx = x;
            d.pheromone(&mut lx, r);
            assert_eq!(dot(&u, &lx), dot(&ltu, &x));
        }
    }

    #[test]
    fn spread_parity_rule() {
        let mut d = Design::v0();
        assert!(d.check().is_ok());
        d.spread[0].pop();
        assert!(d.check().is_err());
    }
}

// ---------------------------------------------------------------------------
// Scoring and mutation, for the climb.
// ---------------------------------------------------------------------------

/// Proven trail weight a design must reach: the state width.
pub const TARGET_BITS: usize = 512;

/// Score of a design: proven 2-round weights and the rounds they imply,
/// plus the lightest 3-round trails a short search finds (upper bounds,
/// evidence only: they catch designs that game the 2-round window).
#[derive(Clone, Copy, Debug)]
pub struct Score {
    pub diff: Bound,
    pub lin: Bound,
    /// Lightest 3-round differential and linear trails found
    /// ([`lightest_found`]); `usize::MAX` when none was found.
    pub diff3: usize,
    pub lin3: usize,
    /// Rounds for a proven 512-bit bound on every differential and linear
    /// trail, composing 2-round windows (w(a + b) >= w(a) + w(b)).
    pub rounds: usize,
}

impl Score {
    /// Fewer rounds, then more proven 2-round bits, then (evidence only)
    /// heavier 3-round trails found.
    pub fn better_than(&self, o: &Score) -> bool {
        let key = |s: &Score| (s.rounds, usize::MAX - (s.diff.lo + s.lin.lo), usize::MAX - s.diff3.min(1000) - s.lin3.min(1000));
        key(self) < key(o)
    }
}

/// The lightest `n`-round trail a descent finds: a loose first call, then
/// each call asks for a lighter trail, until one times out (`timeout`
/// seconds per call). An upper bound on the minimum, never a proof.
pub fn lightest_found(d: &Design, n: usize, kind: Kind, timeout: u32) -> usize {
    let mut k = d.geo.cells() * (2 * n + 2 * d.hunts.len() * n);
    let mut best = usize::MAX;
    loop {
        let (f, units) = d.model(n, 0, k, kind);
        match solve(&f, &units, timeout) {
            Answer::Sat(c, _) if c > 2 => {
                best = c;
                k = c - 1;
            }
            Answer::Sat(c, _) => return c,
            _ => return best,
        }
    }
}

impl Score {
    /// The 3-round filter: no lighter 3-round trail found than the
    /// weaker of `base` (v0) and `best` (the climb's current design), so a
    /// climb from a weak start can move while it does not get worse at 3
    /// rounds, and a climb from v0 cannot trade 3-round strength away.
    pub fn passes(&self, base: &Score, best: &Score) -> bool {
        self.diff3 >= base.diff3.min(best.diff3) && self.lin3 >= base.lin3.min(best.lin3)
    }
}

pub fn rounds_for(bits_per_2: usize) -> usize {
    rounds_for_bits(bits_per_2, TARGET_BITS)
}

/// Rounds for every trail to weigh at least `target` bits, composing
/// 2-round windows of `bits_per_2` proven bits.
pub fn rounds_for_bits(bits_per_2: usize, target: usize) -> usize {
    if bits_per_2 == 0 { usize::MAX } else { 2 * target.div_ceil(bits_per_2) }
}

/// Proven 2-round bounds (`timeout` per call) and the 3-round search
/// (`filter` seconds per call), all four in parallel.
pub fn score(d: &Design, timeout: u32, filter: u32) -> Score {
    let (diff, lin, diff3, lin3) = std::thread::scope(|s| {
        let a = s.spawn(|| min_active(d, 2, 0, Kind::Differential, timeout));
        let b = s.spawn(|| min_active(d, 2, 0, Kind::Linear, timeout));
        let c = s.spawn(|| lightest_found(d, 3, Kind::Differential, filter));
        let e = s.spawn(|| lightest_found(d, 3, Kind::Linear, filter));
        (a.join().unwrap(), b.join().unwrap(), c.join().unwrap(), e.join().unwrap())
    });
    Score { diff, lin, diff3, lin3, rounds: rounds_for_bits(diff.lo, 8 * d.geo.cells()).max(rounds_for_bits(lin.lo, 8 * d.geo.cells())) }
}

/// What a climb may change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Freedoms {
    pub ants: bool,
    pub predators: bool,
}

fn rnd(seed: &mut u64, n: u64) -> u64 {
    next_rand(seed) % n
}

impl Design {
    fn random_move(&self, seed: &mut u64) -> Mv {
        core::array::from_fn(|d| {
            self.geo.dims.get(d).map_or(0, |&n| rnd(seed, n as u64) as i32 - n as i32 / 2)
        })
    }

    /// A random valid neighbour.
    pub fn mutate(&self, fr: Freedoms, seed: &mut u64) -> Design {
        loop {
            let mut d = self.clone();
            let kinds = 5 + if fr.ants { 2 } else { 0 } + if fr.predators { 3 } else { 0 };
            let i = rnd(seed, 8) as usize;
            let mut pick = rnd(seed, kinds);
            match pick {
                0 if !d.leak[i].is_empty() => {
                    let j = rnd(seed, d.leak[i].len() as u64) as usize;
                    d.leak[i][j] = d.random_move(seed);
                }
                1 => {
                    if d.leak[i].len() < 3 && (d.leak[i].len() <= 1 || rnd(seed, 2) == 0) {
                        let m = d.random_move(seed);
                        d.leak[i].push(m);
                    } else if !d.leak[i].is_empty() {
                        let j = rnd(seed, d.leak[i].len() as u64) as usize;
                        d.leak[i].remove(j);
                    }
                }
                2 | 3 => {
                    let j = rnd(seed, d.spread[i].len() as u64) as usize;
                    d.spread[i][j] = d.random_move(seed);
                }
                4 => {
                    if d.spread[i].len() == 2 {
                        let (a, b) = (d.random_move(seed), d.random_move(seed));
                        d.spread[i].extend([a, b]);
                    } else {
                        d.spread[i].truncate(2);
                    }
                }
                _ => {
                    pick -= 5;
                    if fr.ants && pick < 2 {
                        let m = d.random_move(seed);
                        if pick == 0 { d.ldrift[i] = m } else { d.sdrift[i] = m }
                    } else if fr.predators {
                        if d.hunts.is_empty() || (d.hunts.len() < 4 && rnd(seed, 3) == 0) {
                            let (pm, om) = (d.random_move(seed), d.random_move(seed));
                            d.hunts.push(Hunt { prey: i, pred: (i + 1) % 8, pm, other: (i + 2) % 8, om });
                        } else {
                            let j = rnd(seed, d.hunts.len() as u64) as usize;
                            match rnd(seed, 4) {
                                0 => {
                                    d.hunts.remove(j);
                                }
                                1 => d.hunts[j].pm = d.random_move(seed),
                                2 => d.hunts[j].om = d.random_move(seed),
                                _ => {
                                    let h = &mut d.hunts[j];
                                    h.pred = rnd(seed, 8) as usize;
                                    h.other = rnd(seed, 8) as usize;
                                }
                            }
                        }
                    }
                }
            }
            if rnd(seed, 8) == 0 {
                d.jump = 1 + rnd(seed, 7) as usize;
            }
            if d != *self && d.check().is_ok() {
                return d;
            }
        }
    }

    /// A random design in geometry `g`: one leak move and two spread
    /// moves per chemical.
    pub fn random(g: Geo, seed: &mut u64) -> Design {
        let mut d = Design::v0();
        d.geo = g;
        loop {
            for i in 0..8 {
                d.leak[i] = vec![d.random_move(seed), d.random_move(seed)];
                d.spread[i] = vec![d.random_move(seed), d.random_move(seed)];
            }
            if d.check().is_ok() {
                return d;
            }
        }
    }
}
