//! Proven lower bounds on the number of active columns, by SAT.
//!
//! Not part of the specification. [`crate::wide`] proves the bounds for the
//! spec's mix by the wide-trail theorem; this module checks them by machine
//! and can bound other linear layers (cheaper mixes) that have no theorem.
//!
//! The model is a *relaxation*: κ on a column is replaced by "active at the
//! output iff active at the input" (κ is a bijection), and the linear layer
//! is exact. Every real trail satisfies it, so "no trail with at most k
//! active columns" (UNSAT) holds for every real trail. Each active column
//! costs at least [`COLUMN_DIFF_BITS`] (differential) or [`COLUMN_LIN_BITS`]
//! (linear).

use crate::wide::Matrix;
use std::prelude::rust_2024::*;
use std::{format, process::Command, vec};

/// Differential: κ on 8 cells has maximum differential probability 56/256,
/// so an active column costs at least `8 - log2 56` bits.
pub const COLUMN_DIFF_BITS: f64 = 2.192_645_077_942_396;
/// Linear: κ on 8 cells has maximum |correlation| 1/2, so an active column
/// costs at least 2 bits of `-2 log2 |correlation|`.
pub const COLUMN_LIN_BITS: f64 = 2.0;

/// Which kind of trail a bound is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Differential,
    Linear,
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
        let Some((&first, rest)) = xs.split_first() else {
            return self.add(vec![-y]);
        };
        let mut acc = first;
        for &x in rest {
            let t = self.var();
            self.add(vec![-t, acc, x]);
            self.add(vec![-t, -acc, -x]);
            self.add(vec![t, -acc, x]);
            self.add(vec![t, acc, -x]);
            acc = t;
        }
        self.add(vec![-y, acc]);
        self.add(vec![y, -acc]);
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

fn support(row: &[u64; 8]) -> Vec<usize> {
    (0..512)
        .filter(|&k| (row[k / 64] >> (k % 64)) & 1 == 1)
        .collect()
}

/// The model for `rounds` rounds with at most `k` active columns.
/// Differential: `a[t+1] = L e[t]`. Linear (masks run backwards):
/// `e[t] = L^T a[t+1]`, where `a` is a κ input and `e` a κ output.
fn model(fwd: &Matrix, tr: &Matrix, rounds: usize, k: usize, kind: Kind) -> (Cnf, Vec<i32>) {
    let mut f = Cnf {
        vars: 0,
        clauses: Vec::new(),
    };
    let a: Vec<Vec<i32>> = (0..rounds).map(|_| f.vars(512)).collect();
    let mut units = Vec::new();
    f.add(a[0].clone());
    for t in 0..rounds {
        let active: Vec<i32> = (0..64)
            .map(|j| f.or(&(0..8).map(|i| a[t][i * 64 + j]).collect::<Vec<_>>()))
            .collect();
        units.extend_from_slice(&active);
        if t + 1 == rounds {
            break;
        }
        let e = f.vars(512);
        for j in 0..64 {
            let out = f.or(&(0..8).map(|i| e[i * 64 + j]).collect::<Vec<_>>());
            f.add(vec![-active[j], out]);
            f.add(vec![active[j], -out]);
        }
        for o in 0..512 {
            match kind {
                Kind::Differential => {
                    let xs: Vec<i32> = support(&fwd[o]).into_iter().map(|c| e[c]).collect();
                    f.xor_eq(a[t + 1][o], &xs);
                }
                Kind::Linear => {
                    let xs: Vec<i32> = support(&tr[o]).into_iter().map(|c| a[t + 1][c]).collect();
                    f.xor_eq(e[o], &xs);
                }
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

/// Solve; `Some(active units)` of a solution if satisfiable.
fn solve(f: &Cnf, units: &[i32], scratch: &std::path::Path) -> Option<usize> {
    let path = scratch.join(format!("bound-{}.cnf", std::process::id()));
    std::fs::write(&path, f.dimacs()).unwrap();
    let out = Command::new(cadical())
        .arg("-q")
        .arg(&path)
        .output()
        .expect("run cadical");
    let _ = std::fs::remove_file(&path);
    match out.status.code() {
        Some(10) => {
            let mut val = vec![false; f.vars as usize + 1];
            for l in String::from_utf8_lossy(&out.stdout)
                .lines()
                .filter(|l| l.starts_with("v "))
            {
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

/// Proven minimum number of active columns over `rounds` rounds of a
/// columns-only design with linear layer `fwd` (transpose `tr`), searching
/// down from `start`.
pub fn min_active(
    fwd: &Matrix,
    tr: &Matrix,
    rounds: usize,
    start: usize,
    kind: Kind,
    scratch: &std::path::Path,
) -> usize {
    let mut k = start;
    loop {
        let (f, units) = model(fwd, tr, rounds, k, kind);
        match solve(&f, &units, scratch) {
            Some(0) => return 0,
            Some(found) => k = found - 1,
            None => return k + 1,
        }
    }
}
