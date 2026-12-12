//! Proven lower bounds on differential trail weight, by SAT.
//!
//! Not part of the specification. The model is a *relaxation*: it allows
//! every real trail (and some impossible ones), so "no trail with at most k
//! units" (UNSAT) is a proof about every real trail too. The units are:
//!
//! * a **column round**: each active 8-cell column. κ on 8 cells has a
//!   maximum differential probability of 56/256, so each active column costs
//!   at least `8 - log2 56 = 2.19` bits, independently of the others;
//! * a **row round**: each *start*, an active cell whose 7 left neighbours
//!   are inactive. The outputs to the start's left (cells p-4..p-1) read only
//!   cells p-4..p+3; over all differences on p+1..p+3 their best joint
//!   probability is 80/256, so each start costs at least 1.68 bits. Starts
//!   are at least 8 apart, so their windows are disjoint and independent.
//!
//! The bound is then `1.68 * units` bits (the smaller per-unit cost, used for
//! both). As usual for trail bounds, rounds are treated as independent.
//!
//! The relaxation of κ: a column (or row) is active at the output iff it is
//! active at the input (κ is a bijection), and along a row, output cell j can
//! be active only if one of input cells j..j+4 is. The linear layer is exact.

use crate::analysis::Params;
use crate::{State, ROWS};
use std::prelude::rust_2024::*;
use std::{format, process::Command, vec};

/// Bits each unit is worth (the smaller of the two per-unit costs).
pub const UNIT_BITS: f64 = 1.678_071_905_112_637_4;
/// Differential: an active 8-cell column costs at least 8 - log2 56 bits.
pub const COLUMN_DIFF_BITS: f64 = 2.192_645_077_942_396;
/// Linear: an active 8-cell column has |correlation| at most 1/2, so costs
/// at least 2 bits of -2 log2 |correlation|.
pub const COLUMN_LIN_BITS: f64 = 2.0;

/// Which kind of trail a bound is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Differential,
    Linear,
}

/// Bits per unit for a design and trail kind.
pub fn unit_bits(p: &Params, kind: Kind) -> f64 {
    match (p.columns_only, kind) {
        (true, Kind::Differential) => COLUMN_DIFF_BITS,
        (true, Kind::Linear) => COLUMN_LIN_BITS,
        (false, Kind::Differential) => UNIT_BITS,
        (false, Kind::Linear) => core::panic!("linear bounds need the columns-only design"),
    }
}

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
    /// `y <-> OR(xs)`.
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
    /// `y == XOR(xs)` as a chain of two-input XORs.
    fn xor_eq(&mut self, y: i32, xs: &[i32]) {
        match xs.len() {
            0 => self.add(vec![-y]),
            _ => {
                let mut acc = xs[0];
                for &x in &xs[1..] {
                    let t = self.var();
                    // t = acc ^ x
                    self.add(vec![-t, acc, x]);
                    self.add(vec![-t, -acc, -x]);
                    self.add(vec![t, -acc, x]);
                    self.add(vec![t, acc, -x]);
                    acc = t;
                }
                self.add(vec![-y, acc]);
                self.add(vec![y, -acc]);
            }
        }
    }
    /// At most `k` of `xs` true (sequential counter, Sinz 2005).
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
        // s[i][j]: at least j+1 of xs[0..=i] are true.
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

/// Which input cells each output cell of the linear layer XORs together
/// (`transpose`: of its transpose, the map that carries linear masks back).
fn linear_rows(p: &Params, transpose: bool) -> Vec<Vec<usize>> {
    let mut rows = vec![Vec::new(); 512];
    for k in 0..512 {
        let mut e: State = [0; ROWS];
        e[k / 64] = 1 << (k % 64);
        p.linear(&mut e);
        for o in 0..512 {
            if (e[o / 64] >> (o % 64)) & 1 == 1 {
                if transpose { rows[k].push(o) } else { rows[o].push(k) }
            }
        }
    }
    rows
}

/// The model for `rounds` rounds starting with a round of `parity`
/// (0 = columns), with at most `k` units. Returns the CNF and the unit
/// variables. For linear trails, `a[t]` is the mask at round t's κ input
/// and `e` the mask at its output, linked by `e[t] = L^T a[t+1]`.
fn model(p: &Params, rounds: usize, parity: usize, k: usize, kind: Kind) -> (Cnf, Vec<i32>) {
    let mut f = Cnf { vars: 0, clauses: Vec::new() };
    let linear = kind == Kind::Linear;
    assert!(!linear || p.columns_only, "linear bounds need the columns-only design");
    let lin = linear_rows(p, false);
    let lin_t = linear_rows(p, true);
    let cell = |i: usize, j: usize| i * 64 + (j % 64);
    let a: Vec<Vec<i32>> = (0..rounds).map(|_| f.vars(512)).collect();
    let mut units = Vec::new();
    // Nonzero input difference.
    f.add(a[0].clone());
    for t in 0..rounds {
        let columns = p.columns(parity + t);
        // Units for this round's κ layer.
        if columns {
            for j in 0..64 {
                let col: Vec<i32> = (0..ROWS).map(|i| a[t][cell(i, j)]).collect();
                units.push(f.or(&col));
            }
        } else {
            for i in 0..ROWS {
                for j in 0..64 {
                    let s = f.var();
                    let mut c = vec![-a[t][cell(i, j)], s];
                    for d in 1..=7 {
                        c.push(a[t][cell(i, j + 64 - d)]);
                    }
                    f.add(c);
                    units.push(s);
                }
            }
        }
        if t + 1 == rounds {
            break;
        }
        // κ output, relaxed.
        let e = f.vars(512);
        if columns {
            for j in 0..64 {
                let ci: Vec<i32> = (0..ROWS).map(|i| a[t][cell(i, j)]).collect();
                let co: Vec<i32> = (0..ROWS).map(|i| e[cell(i, j)]).collect();
                let (x, y) = (f.or(&ci), f.or(&co));
                f.add(vec![-x, y]);
                f.add(vec![x, -y]);
            }
        } else {
            for i in 0..ROWS {
                let ri: Vec<i32> = (0..64).map(|j| a[t][cell(i, j)]).collect();
                let ro: Vec<i32> = (0..64).map(|j| e[cell(i, j)]).collect();
                let (x, y) = (f.or(&ri), f.or(&ro));
                f.add(vec![-x, y]);
                f.add(vec![x, -y]);
                for j in 0..64 {
                    let mut c = vec![-e[cell(i, j)]];
                    for d in 0..5 {
                        c.push(a[t][cell(i, j + d)]);
                    }
                    f.add(c);
                }
            }
        }
        // Linear layer, exact.
        for o in 0..512 {
            if linear {
                let xs: Vec<i32> = lin_t[o].iter().map(|&c| a[t + 1][c]).collect();
                f.xor_eq(e[o], &xs);
            } else {
                let xs: Vec<i32> = lin[o].iter().map(|&c| e[c]).collect();
                f.xor_eq(a[t + 1][o], &xs);
            }
        }
    }
    f.at_most(&units, k);
    (f, units)
}

/// Path to CaDiCaL: `$CADICAL`, else the copy bundled with the Lean toolchain.
fn cadical() -> String {
    if let Ok(p) = std::env::var("CADICAL") {
        return p;
    }
    let home = std::env::var("HOME").unwrap_or_default();
    let dir = format!("{home}/.elan/toolchains");
    if let Ok(rd) = std::fs::read_dir(&dir) {
        for e in rd.flatten() {
            let c = e.path().join("bin/cadical");
            if c.exists() {
                return c.to_string_lossy().into_owned();
            }
        }
    }
    "cadical".into()
}

/// Solve; `Some(true units)` if satisfiable.
fn solve(f: &Cnf, units: &[i32], scratch: &std::path::Path) -> Option<usize> {
    let path = scratch.join(format!("bound-{}.cnf", std::process::id()));
    std::fs::write(&path, f.dimacs()).unwrap();
    let out = Command::new(cadical()).arg("-q").arg(&path).output().expect("run cadical");
    let _ = std::fs::remove_file(&path);
    match out.status.code() {
        Some(10) => {
            let text = String::from_utf8_lossy(&out.stdout);
            let mut val = vec![false; f.vars as usize + 1];
            for l in text.lines().filter(|l| l.starts_with("v ")) {
                for t in l[2..].split_whitespace() {
                    let n: i64 = t.parse().unwrap();
                    if n > 0 {
                        val[n as usize] = true;
                    }
                }
            }
            Some(units.iter().filter(|&&u| val[u as usize]).count())
        }
        Some(20) => None,
        c => core::panic!("cadical exit {c:?}"),
    }
}

/// Proven minimum number of units over `rounds` rounds starting at
/// `parity`, searching downwards from `start` (an upper bound or a guess).
/// Every trail has at least this many units.
pub fn min_units(
    p: &Params,
    rounds: usize,
    parity: usize,
    start: usize,
    kind: Kind,
    scratch: &std::path::Path,
) -> usize {
    let mut k = start;
    loop {
        let (f, units) = model(p, rounds, parity, k, kind);
        match solve(&f, &units, scratch) {
            Some(0) => return 0,
            Some(found) => k = found - 1,
            None => return k + 1,
        }
    }
}
