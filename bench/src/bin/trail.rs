//! The differential trail model of `rust/src/eco.rs`, for any torus and any
//! number of chemicals, to see whether the solver copes with
//! PH-256's 1024-bit state. Model evidence only: no PH-256
//! security result is established.
//!
//! It ports `Design::model` (differential kind, no known-window caps, no
//! cubes), with the grid and row count read from the design file. Both
//! published instances reset the drift phase at four rounds, separately
//! from the torus's coordinate wrap. For PH-32 the CNF is byte-for-byte
//! identical to what
//! `cargo run --example eco -- cnf 2 diff W` writes (checked by `check`).
//!
//! ```sh
//! cargo run --release --bin trail -- cnf DESIGN ROUNDS W > f.cnf   # "a trail of weight <= W-1 exists"
//! ```

use std::env;

type Mv = [i32; 2];

// Match the actual PH-32/PH-256 round functions and generated NEON code.
// Coordinate wrap is a separate operation in Design::add.
const DRIFT_PHASES: usize = 4;

struct Hunt {
    prey: usize,
    pred: usize,
    pm: Mv,
    other: usize,
    om: Mv,
}

struct Design {
    dims: [u32; 2],
    rows: usize,
    jump: usize,
    leak: Vec<Vec<Mv>>,
    ldrift: Vec<Mv>,
    spread: Vec<Vec<Mv>>,
    sdrift: Vec<Mv>,
    hunts: Vec<Hunt>,
}

fn mvp(t: &str) -> Mv {
    let v: Vec<i32> = t.split('.').map(|x| x.parse().unwrap()).collect();
    [v[0], v[1]]
}
fn list(t: &str) -> Vec<Mv> {
    if t.is_empty() { vec![] } else { t.split(',').map(mvp).collect() }
}

impl Design {
    fn decode(s: &str) -> Design {
        let mut d = Design { dims: [0, 0], rows: 8, jump: 0, leak: vec![], ldrift: vec![], spread: vec![], sdrift: vec![], hunts: vec![] };
        for kv in s.split_whitespace() {
            let (k, v) = kv.split_once('=').unwrap();
            match k {
                "geo" => {
                    let x: Vec<u32> = v.split('x').map(|t| t.parse().unwrap()).collect();
                    d.dims = [x[0], x[1]];
                }
                "chem" => d.rows = v.parse().unwrap(),
                "jump" => d.jump = v.parse().unwrap(),
                "leak" => d.leak = v.split(';').map(list).collect(),
                "ldrift" => d.ldrift = v.split(';').map(mvp).collect(),
                "spread" => d.spread = v.split(';').map(list).collect(),
                "sdrift" => d.sdrift = v.split(';').map(mvp).collect(),
                "hunt" => {
                    d.hunts = v
                        .split(';')
                        .map(|h| {
                            let p: Vec<&str> = h.split('/').collect();
                            Hunt { prey: p[0].parse().unwrap(), pred: p[1].parse().unwrap(), pm: mvp(p[2]), other: p[3].parse().unwrap(), om: mvp(p[4]) }
                        })
                        .collect()
                }
                _ => panic!("unknown key {k}"),
            }
        }
        d
    }
    fn cells(&self) -> usize {
        (self.dims[0] * self.dims[1]) as usize
    }
    fn add(&self, c: usize, m: &Mv) -> usize {
        let k: [u32; 2] = core::array::from_fn(|d| m[d].rem_euclid(self.dims[d] as i32) as u32);
        let (mut out, mut b, mut rest) = (0, 1, c as u32);
        for (d, &n) in self.dims.iter().enumerate() {
            out += b * ((rest % n + k[d]) % n);
            rest /= n;
            b *= n;
        }
        out as usize
    }
    fn leak_moves(&self, k: usize, r: usize) -> Vec<Mv> {
        let phase = (r % DRIFT_PHASES) as i32;
        self.leak[k].iter().map(|m| [m[0] + self.ldrift[k][0] * phase, m[1] + self.ldrift[k][1] * phase]).collect()
    }
    fn spread_moves(&self, i: usize, r: usize) -> Vec<Mv> {
        let phase = (r % DRIFT_PHASES) as i32;
        self.spread[i].iter().map(|m| [m[0] + self.sdrift[i][0] * phase, m[1] + self.sdrift[i][1] * phase]).collect()
    }
}

fn neg(a: &Mv) -> Mv {
    [-a[0], -a[1]]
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
    fn maybe(&mut self, xs: &[i32]) -> i32 {
        let z = self.var();
        let mut c = vec![-z];
        c.extend_from_slice(xs);
        self.add(c);
        z
    }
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

type Sym = Vec<i32>;

impl Design {
    /// `eco::Design::sym_forward_with(.., exact = true)`.
    fn sym_forward(&self, f: &mut Cnf, mut s: Sym, r: usize, cost: &mut Vec<i32>) -> Sym {
        let nc = self.cells();
        let mut readers: std::collections::HashMap<(usize, usize), (i32, i32, i32, bool)> = Default::default();
        let mut written = vec![false; self.rows];
        for h in &self.hunts {
            assert!(!written[h.pred] || !readers.keys().any(|k| k.0 == h.pred), "pairing argument does not apply");
            assert!(!written[h.other] || !readers.keys().any(|k| k.0 == h.other), "pairing argument does not apply");
            for c in 0..nc {
                let (pc, oc) = (self.add(c, &neg(&h.pm)), self.add(c, &neg(&h.om)));
                let (p, o) = (s[h.pred * nc + pc], s[h.other * nc + oc]);
                let active = f.or(&[p, o]);
                let z = f.maybe(&[active]);
                let mut charge = active;
                for (key, mine, theirs, is_other) in [((h.pred, pc), p, o, false), ((h.other, oc), o, p, true)] {
                    if written[key.0] {
                        continue;
                    }
                    if let Some(&(bit, their_other, their_z, their_is_other)) = readers.get(&key) {
                        assert_eq!(bit, mine);
                        let not_tied = f.or(&[mine, -theirs, -their_other]);
                        let x = f.xor(&[z, their_z]);
                        f.add(vec![not_tied, if is_other != their_is_other { x } else { -x }]);
                        let off = f.or(&[-charge, -not_tied]);
                        charge = f.or(&[-off]);
                    } else {
                        readers.insert(key, (mine, theirs, z, is_other));
                    }
                }
                cost.push(charge);
                s[h.prey * nc + c] = f.xor(&[s[h.prey * nc + c], z]);
            }
            written[h.prey] = true;
        }
        for k in 0..self.rows {
            let dst = (k + self.jump) % self.rows;
            let ms = self.leak_moves(k, r);
            if ms.is_empty() {
                continue;
            }
            let src: Vec<i32> = s[k * nc..(k + 1) * nc].to_vec();
            for c in 0..nc {
                let mut xs = vec![s[dst * nc + c]];
                xs.extend(ms.iter().map(|m| src[self.add(c, &neg(m))]));
                s[dst * nc + c] = f.xor(&xs);
            }
        }
        for i in 0..self.rows {
            let ms = self.spread_moves(i, r);
            let old: Vec<i32> = s[i * nc..(i + 1) * nc].to_vec();
            for c in 0..nc {
                let mut xs = vec![old[c]];
                xs.extend(ms.iter().map(|m| old[self.add(c, &neg(m))]));
                s[i * nc + c] = f.xor(&xs);
            }
        }
        s
    }

    /// `eco::Design::model(n, start, k, Differential)`.
    fn model(&self, n: usize, start: usize, k: usize) -> Cnf {
        let (nc, rows) = (self.cells(), self.rows);
        let mut f = Cnf::default();
        let cell_or = |f: &mut Cnf, s: &Sym| -> Vec<i32> {
            (0..nc).map(|c| f.or(&(0..rows).map(|i| s[i * nc + c]).collect::<Vec<_>>())).collect()
        };
        let mut a: Vec<Sym> = vec![f.vars(rows * nc)];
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
            let e = f.vars(rows * nc);
            let next = self.sym_forward(&mut f, e.clone(), start + t, &mut units);
            let out = cell_or(&mut f, &e);
            for c in 0..nc {
                f.add(vec![-act[c], out[c]]);
                f.add(vec![act[c], -out[c]]);
            }
            a.push(next);
        }
        f.at_most(&units, k);
        f
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("cnf") => {
            let d = Design::decode(&std::fs::read_to_string(&args[1]).unwrap());
            let n: usize = args[2].parse().unwrap();
            let w: usize = args[3].parse().unwrap();
            let start: usize = env::var("ECO_START").map(|s| s.parse().unwrap()).unwrap_or(0);
            print!("{}", d.model(n, start, w - 1).dimacs());
        }
        _ => eprintln!("usage: trail cnf DESIGN ROUNDS W"),
    }
}


#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ph256_phase_wrap_matches_implementation() {
        let d = Design::decode(include_str!("../../../designs/ph-256.txt"));
        assert_eq!(d.dims, [8, 8]);
        // Both nonzero drifts distinguish phase three from phase zero.
        assert_ne!(d.leak_moves(15, 3), d.leak_moves(15, 0));
        assert_ne!(d.spread_moves(1, 3), d.spread_moves(1, 0));
        assert_eq!(d.leak_moves(15, 4), d.leak_moves(15, 0));
        assert_eq!(d.spread_moves(1, 4), d.spread_moves(1, 0));
        // The full multi-round model, including a 3 -> 0 transition,
        // repeats after four rounds, not merely after eight.
        assert_eq!(d.model(3, 3, 16).dimacs(), d.model(3, 7, 16).dimacs());
        assert_eq!(d.model(3, 0, 16).dimacs(), d.model(3, 4, 16).dimacs());
    }

    #[test]
    fn ph32_phase_wrap_matches_torus() {
        let d = Design::decode(include_str!("../../../designs/ph-32.txt"));
        assert_eq!(d.dims, [4, 4]);
        assert_eq!(d.model(3, 3, 16).dimacs(), d.model(3, 7, 16).dimacs());
    }
}
