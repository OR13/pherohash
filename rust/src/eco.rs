//! Ecosystem designs: the automaton (κ reacting inside each cell) plus the
//! pheromone (leak between chemicals, spread along trails, ants that move
//! each round) and predators, on 64 cells of 8 chemicals laid out in a
//! chosen geometry. Not part of the specification: this is the design space
//! the experiments in `PLAN.md` explore.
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

use crate::{kappa_columns, State, ROWS};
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
        (dims.len() <= 3 && dims.iter().product::<u32>() == 64 && dims.iter().all(|d| d.is_power_of_two()))
            .then_some(Geo { dims })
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

    /// One full round: κ, pheromone, round constant.
    pub fn round(&self, s: &mut State, r: usize) {
        kappa_columns(s);
        self.pheromone(s, r);
        for i in 0..ROWS {
            s[i] ^= crate::RC[r % crate::ROUNDS][i];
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
    /// At most `k` of `xs` (sequential counter, Sinz 2005).
    fn at_most(&mut self, xs: &[i32], k: usize) {
        let n = xs.len();
        if k >= n {
            return;
        }
        if k == 0 {
            for &x in xs {
                self.add(vec![-x]);
            }
            return;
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
            for c in 0..64 {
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
            for c in 0..64 {
                let mut xs = vec![s[dst * 64 + c]];
                xs.extend(ms.iter().map(|m| src[g.add(c, &neg(m))]));
                s[dst * 64 + c] = f.xor(&xs);
            }
        }
        for i in 0..8 {
            let ms = self.spread_moves(i, r);
            let old: Vec<i32> = s[i * 64..i * 64 + 64].to_vec();
            for c in 0..64 {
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
            for c in 0..64 {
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
            for c in 0..64 {
                let mut xs = vec![s[k * 64 + c]];
                xs.extend(ms.iter().map(|m| s[dst * 64 + g.add(c, m)]));
                s[k * 64 + c] = f.xor(&xs);
            }
        }
        for h in self.hunts.iter().rev() {
            for c in 0..64 {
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
        let (f, units, _, _) = self.model_full(n, start, k, kind);
        (f, units)
    }

    /// [`Self::model`], also returning the κ inputs `a[t]` and outputs `e[t]`.
    fn model_full(&self, n: usize, start: usize, k: usize, kind: Kind) -> (Cnf, Vec<i32>, Vec<Sym>, Vec<Sym>) {
        let mut f = Cnf::default();
        let cell_or = |f: &mut Cnf, s: &Sym| -> Vec<i32> {
            (0..64).map(|c| f.or(&(0..8).map(|i| s[i * 64 + c]).collect::<Vec<_>>())).collect()
        };
        let mut a: Vec<Sym> = vec![f.vars(512)];
        let mut es: Vec<Sym> = Vec::new();
        let mut units = Vec::new();
        for t in 0..n {
            let act = cell_or(&mut f, &a[t]);
            if t == 0 {
                f.add(vec![act[0]]);
            }
            units.extend_from_slice(&act);
            units.extend_from_slice(&act);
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
            for c in 0..64 {
                f.add(vec![-act[c], out[c]]);
                f.add(vec![act[c], -out[c]]);
            }
            a.push(next);
            es.push(e);
        }
        f.at_most(&units, k);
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
    let mut hi = 64 * 2 * n + 2 * 64 * d.hunts.len() * n;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn moves_agree_with_cell_map() {
        let mut seed = 3u64;
        for geo in ["64", "8x8", "4x4x4", "4x16", "2x4x8"] {
            let g = Geo::parse(geo).unwrap();
            for _ in 0..50 {
                seed = crate::analysis::next_rand(&mut seed);
                let m: Mv = core::array::from_fn(|d| (seed >> (8 * d)) as i32 % 9 - 4);
                let x = crate::analysis::next_rand(&mut seed);
                let y = g.mv(x, &m);
                for c in 0..64 {
                    assert_eq!((x >> c) & 1, (y >> g.add(c, &m)) & 1, "{geo} {m:?}");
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
            let x: State = core::array::from_fn(|_| crate::analysis::next_rand(&mut seed));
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
            let (mut f, units, a, e) = d.model_full(2, r, 100_000, Kind::Differential);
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
        let (mut f, units, a, e) = d.model_full(2, r, 100_000, Kind::Linear);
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
            let x: State = core::array::from_fn(|_| crate::analysis::next_rand(&mut seed));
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

/// Score of a design: proven 2-round weights and the rounds they imply.
#[derive(Clone, Copy, Debug)]
pub struct Score {
    pub diff: Bound,
    pub lin: Bound,
    /// Rounds for a proven 512-bit bound on every differential and linear
    /// trail, composing 2-round windows (w(a + b) >= w(a) + w(b)).
    pub rounds: usize,
}

impl Score {
    pub fn better_than(&self, o: &Score) -> bool {
        (self.rounds, usize::MAX - (self.diff.lo + self.lin.lo)) < (o.rounds, usize::MAX - (o.diff.lo + o.lin.lo))
    }
}

pub fn rounds_for(bits_per_2: usize) -> usize {
    if bits_per_2 == 0 { usize::MAX } else { 2 * TARGET_BITS.div_ceil(bits_per_2) }
}

pub fn score(d: &Design, timeout: u32) -> Score {
    let (diff, lin) = std::thread::scope(|s| {
        let a = s.spawn(|| min_active(d, 2, 0, Kind::Differential, timeout));
        let b = s.spawn(|| min_active(d, 2, 0, Kind::Linear, timeout));
        (a.join().unwrap(), b.join().unwrap())
    });
    Score { diff, lin, rounds: rounds_for(diff.lo).max(rounds_for(lin.lo)) }
}

/// What a climb may change.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Freedoms {
    pub ants: bool,
    pub predators: bool,
}

fn rnd(seed: &mut u64, n: u64) -> u64 {
    crate::analysis::next_rand(seed) % n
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
