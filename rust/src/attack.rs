//! Reduced-round attack experiments on PH-32.unconfirmed: the pieces that
//! `examples/attack.rs` runs. Everything measured with this module is
//! **evidence, never proof**, and it is about PH-32.unconfirmed with the
//! round count reduced to rounds `0..n-1` of the real permutation (same
//! constants) and nothing else.
//!
//! Contents: reduced-round permutation and sponge, a table-driven inverse
//! round, the exact difference table of κ, and a CNF encoding of the real
//! round function (bit for bit, not the trail model of `eco.rs`) for the
//! CaDiCaL bundled with Lean.

use crate::{DOMAIN_XOF, HUNTS, JUMP, LEAK, LEAK_DRIFT, Move, RATE, RC, ROWS, SIDE, SPREAD, SPREAD_DRIFT, State};
use crate::{hunt, kappa_ring, leak, react, round, spread};
use std::fmt::Write as _;
use std::prelude::rust_2024::*;
use std::{format, process::Command, vec};

/// Number of cells.
pub const CELLS: usize = 16;

/// Rounds `0..n-1` of the permutation.
pub fn permute_n(s: &mut State, n: usize) {
    for r in 0..n {
        round(s, r);
    }
}

/// Rounds `0..n-2`, then the react of round `n-1`: `n` rounds without the
/// last hunt, leak, spread and constant. That last layer is a public
/// bijection of the state, so anyone who sees the output of `n` full
/// rounds can undo it: a distinguisher on this window is one on `n` rounds.
/// It is also exactly what an `n`-round trail of the model covers.
pub fn window(s: &mut State, n: usize) {
    permute_n(s, n - 1);
    react(s);
}

/// The 8 chemicals of cell `c`: bit `i` is row `i`.
pub fn cell(s: &State, c: usize) -> usize {
    (0..ROWS).fold(0, |v, i| v | (((s[i] >> c) & 1) as usize) << i)
}

/// Cells with a nonzero value, as a 16-bit set.
pub fn active(s: &State) -> u16 {
    s.iter().fold(0, |a, &w| a | w)
}

/// xorshift64, as in `eco::next_rand`.
pub fn rand(seed: &mut u64) -> u64 {
    crate::eco::next_rand(seed)
}

/// A random state.
pub fn rand_state(seed: &mut u64) -> State {
    let (a, b) = (rand(seed), rand(seed));
    core::array::from_fn(|i| ((if i < 4 { a } else { b }) >> (16 * (i % 4))) as u16)
}

/// The difference table of κ on one cell: `ddt[a][b]` is the number of the
/// 256 values `x` with `κ(x) ^ κ(x ^ a) == b` (exact, exhaustive).
pub fn kappa_ddt() -> Vec<[u16; 256]> {
    let k: Vec<usize> = (0..256u64).map(|x| kappa_ring(x, 8) as usize).collect();
    let mut t = vec![[0u16; 256]; 256];
    for a in 0..256 {
        for x in 0..256 {
            t[a][k[x] ^ k[x ^ a]] += 1;
        }
    }
    t
}

/// The cell that `mv(_, m)` fills cell `c` from.
fn from(c: usize, m: Move) -> usize {
    let (x, y) = (c as i32 % SIDE, c as i32 / SIDE);
    ((x - m.0).rem_euclid(SIDE) + SIDE * (y - m.1).rem_euclid(SIDE)) as usize
}

fn drifted(m: Move, d: Move, r: usize) -> Move {
    (m.0 + (r as i32 % SIDE) * d.0, m.1 + (r as i32 % SIDE) * d.1)
}

/// The inverse round with κ inverted by a table (`crate::round_inverse`
/// searches; a test checks the two agree).
pub struct Inverse {
    kappa: [u8; 256],
}

impl Default for Inverse {
    fn default() -> Self {
        Self::new()
    }
}

impl Inverse {
    pub fn new() -> Self {
        let mut kappa = [0u8; 256];
        for x in 0..256u64 {
            kappa[kappa_ring(x, 8) as usize] = x as u8;
        }
        Inverse { kappa }
    }

    /// Inverse of `crate::round(_, r)`.
    pub fn round(&self, s: &mut State, r: usize) {
        for i in 0..ROWS {
            s[i] ^= RC[r][i];
        }
        for _ in 0..3 {
            spread(s, r);
        }
        for k in (0..ROWS).rev() {
            let src = s[k];
            for &m in LEAK[k] {
                s[(k + JUMP) % ROWS] ^= crate::mv(src, drifted(m, LEAK_DRIFT[k], r));
            }
        }
        for h in HUNTS.iter().rev() {
            s[h.prey] ^= crate::mv(s[h.predator], h.predator_move) & !crate::mv(s[h.other], h.other_move);
        }
        let mut out = [0u16; ROWS];
        for c in 0..CELLS {
            let x = self.kappa[cell(s, c)];
            for i in 0..ROWS {
                out[i] |= (((x >> i) & 1) as u16) << c;
            }
        }
        *s = out;
    }
}

/// Hunt, leak and spread of round `r` (a round without κ and the constant).
pub fn pheromone(s: &mut State, r: usize) {
    hunt(s);
    leak(s, r);
    spread(s, r);
}

// ---------------------------------------------------------------------------
// Reduced-round sponge
// ---------------------------------------------------------------------------

fn xor_byte(s: &mut State, pos: usize, b: u8) {
    s[pos / 2] ^= (b as u16) << (8 * (pos % 2));
}

/// The rate (rows 0 to 3) as 8 bytes.
pub fn rate_bytes(s: &State) -> [u8; RATE] {
    core::array::from_fn(|pos| (s[pos / 2] >> (8 * (pos % 2))) as u8)
}

/// `crate::xof` with the permutation cut to rounds `0..n-1`.
pub fn xof_n(msg: &[u8], out: &mut [u8], n: usize) {
    let mut s: State = [0; ROWS];
    let mut pos = 0;
    for &b in msg {
        xor_byte(&mut s, pos, b);
        pos += 1;
        if pos == RATE {
            permute_n(&mut s, n);
            pos = 0;
        }
    }
    xor_byte(&mut s, pos, DOMAIN_XOF);
    xor_byte(&mut s, RATE - 1, 0x80);
    permute_n(&mut s, n);
    for (j, o) in out.iter_mut().enumerate() {
        if j > 0 && j % RATE == 0 {
            permute_n(&mut s, n);
        }
        *o = rate_bytes(&s)[j % RATE];
    }
}

// ---------------------------------------------------------------------------
// CNF of the real round function
// ---------------------------------------------------------------------------

/// A CNF under construction. Variable 1 is the constant true, so `1` and
/// `-1` are the literals for the bits 1 and 0.
pub struct Sat {
    pub vars: u32,
    pub clauses: Vec<Vec<i32>>,
    /// Encode a bit of κ as four gates instead of its truth table.
    pub gates: bool,
}

/// What the solver said.
pub enum Verdict {
    /// A model: `val[v]` is the value of variable `v`.
    Sat(Vec<bool>),
    Unsat,
    Timeout,
}

/// A symbolic state: the literal of bit `c` of row `i` is at `i * 16 + c`.
pub type Lits = Vec<i32>;

impl Default for Sat {
    fn default() -> Self {
        Self::new()
    }
}

impl Sat {
    pub fn new() -> Self {
        Sat { vars: 1, clauses: vec![vec![1]], gates: false }
    }
    pub fn var(&mut self) -> i32 {
        self.vars += 1;
        self.vars as i32
    }
    pub fn add(&mut self, c: &[i32]) {
        self.clauses.push(c.to_vec());
    }
    /// A literal equal to `a ^ b`.
    pub fn xor(&mut self, a: i32, b: i32) -> i32 {
        let t = self.var();
        self.add(&[-t, a, b]);
        self.add(&[-t, -a, -b]);
        self.add(&[t, -a, b]);
        self.add(&[t, a, -b]);
        t
    }
    /// A literal equal to `a & b`.
    pub fn and(&mut self, a: i32, b: i32) -> i32 {
        let t = self.var();
        self.add(&[-t, a]);
        self.add(&[-t, b]);
        self.add(&[t, -a, -b]);
        t
    }
    /// `a == b`.
    pub fn equal(&mut self, a: i32, b: i32) {
        self.add(&[-a, b]);
        self.add(&[a, -b]);
    }
    /// A literal equal to `x0 ^ (!x1 & x2) ^ (!x1 & !x3 & x4)`, one bit of
    /// κ: one clause per value of the five inputs (or gates, see `gates`).
    pub fn kappa_bit(&mut self, x: [i32; 5]) -> i32 {
        if self.gates {
            // x0 ^ (!x1 & (x2 ^ (!x3 & x4)))
            let u = self.and(-x[3], x[4]);
            let v = self.xor(x[2], u);
            let w = self.and(-x[1], v);
            return self.xor(x[0], w);
        }
        let y = self.var();
        for v in 0..32u32 {
            let b = |j: u32| (v >> j) & 1 == 1;
            let out = b(0) ^ (!b(1) & b(2)) ^ (!b(1) & !b(3) & b(4));
            let mut c: Vec<i32> = (0..5).map(|j| if b(j as u32) { -x[j] } else { x[j] }).collect();
            c.push(if out { y } else { -y });
            self.clauses.push(c);
        }
        y
    }
    /// Fresh variables for a whole state.
    pub fn state(&mut self) -> Lits {
        (0..ROWS * CELLS).map(|_| self.var()).collect()
    }
    /// The literals of a known state.
    pub fn constant(s: &State) -> Lits {
        (0..ROWS * CELLS).map(|b| if (s[b / CELLS] >> (b % CELLS)) & 1 == 1 { 1 } else { -1 }).collect()
    }
    /// Force the bits of `lits` to those of `s` in the rows `rows`.
    pub fn fix(&mut self, lits: &Lits, s: &State, rows: core::ops::Range<usize>) {
        for b in rows.start * CELLS..rows.end * CELLS {
            let l = lits[b];
            self.add(&[if (s[b / CELLS] >> (b % CELLS)) & 1 == 1 { l } else { -l }]);
        }
    }
    /// The state a model assigns to `lits`.
    pub fn read(val: &[bool], lits: &Lits) -> State {
        let mut s = [0u16; ROWS];
        for (b, &l) in lits.iter().enumerate() {
            if val[l.unsigned_abs() as usize] == (l > 0) {
                s[b / CELLS] |= 1 << (b % CELLS);
            }
        }
        s
    }

    /// Round `r` of the real permutation applied to `s`: react, hunt, leak,
    /// spread, constant, step for step as `crate::round`.
    pub fn round(&mut self, s: &Lits, r: usize) -> Lits {
        let at = |i: usize, c: usize| (i % ROWS) * CELLS + c;
        let mut t: Lits = vec![0; ROWS * CELLS];
        for i in 0..ROWS {
            for c in 0..CELLS {
                t[at(i, c)] = self.kappa_bit(core::array::from_fn(|j| s[at(i + j, c)]));
            }
        }
        for h in &HUNTS {
            for c in 0..CELLS {
                let p = t[at(h.predator, from(c, h.predator_move))];
                let o = t[at(h.other, from(c, h.other_move))];
                let z = self.and(p, -o);
                t[at(h.prey, c)] = self.xor(t[at(h.prey, c)], z);
            }
        }
        for k in 0..ROWS {
            let src: Vec<i32> = t[at(k, 0)..at(k, 0) + CELLS].to_vec();
            for &m in LEAK[k] {
                let m = drifted(m, LEAK_DRIFT[k], r);
                for c in 0..CELLS {
                    t[at(k + JUMP, c)] = self.xor(t[at(k + JUMP, c)], src[from(c, m)]);
                }
            }
        }
        for i in 0..ROWS {
            let old: Vec<i32> = t[at(i, 0)..at(i, 0) + CELLS].to_vec();
            for &m in SPREAD[i] {
                let m = drifted(m, SPREAD_DRIFT[i], r);
                for c in 0..CELLS {
                    t[at(i, c)] = self.xor(t[at(i, c)], old[from(c, m)]);
                }
            }
        }
        for i in 0..ROWS {
            for c in 0..CELLS {
                if (RC[r][i] >> c) & 1 == 1 {
                    t[at(i, c)] = -t[at(i, c)];
                }
            }
        }
        t
    }

    /// Rounds `0..n-1` applied to `s`.
    pub fn permute_n(&mut self, s: &Lits, n: usize) -> Lits {
        (0..n).fold(s.clone(), |s, r| self.round(&s, r))
    }

    pub fn dimacs(&self) -> String {
        let mut out = format!("p cnf {} {}\n", self.vars, self.clauses.len());
        for c in &self.clauses {
            for l in c {
                let _ = write!(out, "{l} ");
            }
            out.push_str("0\n");
        }
        out
    }

    /// Run the CaDiCaL bundled with Lean for at most `timeout` seconds.
    pub fn solve(&self, timeout: u32) -> Verdict {
        static N: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let id = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("attack-{}-{id}.cnf", std::process::id()));
        std::fs::write(&path, self.dimacs()).unwrap();
        let out = Command::new(crate::eco::cadical()).args(["-q", "-t", &timeout.to_string()]).arg(&path).output().expect("run cadical");
        let _ = std::fs::remove_file(&path);
        match out.status.code() {
            Some(10) => {
                let mut val = vec![false; self.vars as usize + 1];
                for l in String::from_utf8_lossy(&out.stdout).lines().filter(|l| l.starts_with("v ")) {
                    for t in l[2..].split_whitespace() {
                        let n: i64 = t.parse().unwrap();
                        if n > 0 {
                            val[n as usize] = true;
                        }
                    }
                }
                Verdict::Sat(val)
            }
            Some(20) => Verdict::Unsat,
            _ => Verdict::Timeout,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reduced_sponge_at_full_rounds_is_the_hash() {
        let msg: Vec<u8> = (0..40u8).collect();
        for len in [0, 3, 7, 8, 9, 16, 40] {
            let (mut a, mut b) = ([0u8; 24], [0u8; 24]);
            xof_n(&msg[..len], &mut a, crate::ROUNDS);
            crate::xof(&msg[..len], &mut b);
            assert_eq!(a, b, "length {len}");
        }
    }

    #[test]
    fn table_inverse_is_the_inverse() {
        let inv = Inverse::new();
        let mut seed = 5;
        for r in 0..crate::ROUNDS {
            let x = rand_state(&mut seed);
            let (mut a, mut b) = (x, x);
            inv.round(&mut a, r);
            crate::round_inverse(&mut b, r);
            assert_eq!(a, b);
            round(&mut a, r);
            assert_eq!(a, x);
        }
    }

    #[test]
    fn window_is_rounds_without_the_last_pheromone() {
        let mut seed = 9;
        for n in 1..6 {
            let x = rand_state(&mut seed);
            let (mut a, mut b) = (x, x);
            window(&mut a, n);
            pheromone(&mut a, n - 1);
            for i in 0..ROWS {
                a[i] ^= RC[n - 1][i];
            }
            permute_n(&mut b, n);
            assert_eq!(a, b);
        }
    }

    /// The CNF of the round is the round: with the input fixed, the only
    /// model is the real output (5 rounds, so every drift is used), and
    /// asking for any other output is unsatisfiable.
    #[test]
    fn cnf_is_the_real_permutation() {
        let mut seed = 77;
        for gates in [false, true, false, true] {
            let x = rand_state(&mut seed);
            let mut want = x;
            permute_n(&mut want, 5);
            let mut f = Sat::new();
            f.gates = gates;
            let out = f.permute_n(&Sat::constant(&x), 5);
            let Verdict::Sat(val) = f.solve(60) else { core::panic!("no model") };
            assert_eq!(Sat::read(&val, &out), want);
            let b = (rand(&mut seed) % 128) as usize;
            let bit = (want[b / CELLS] >> (b % CELLS)) & 1 == 1;
            f.add(&[if bit { -out[b] } else { out[b] }]);
            assert!(matches!(f.solve(60), Verdict::Unsat));
        }
    }

    /// Backward too: with the output fixed the model is the real input.
    #[test]
    fn cnf_inverts_one_round() {
        let mut seed = 78;
        let x = rand_state(&mut seed);
        let mut y = x;
        permute_n(&mut y, 1);
        let mut f = Sat::new();
        let inp = f.state();
        let out = f.permute_n(&inp, 1);
        f.fix(&out, &y, 0..ROWS);
        let Verdict::Sat(val) = f.solve(60) else { core::panic!("no model") };
        assert_eq!(Sat::read(&val, &inp), x);
    }
}
