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
    // Test-only witness instrumentation. Production clause generation
    // and variable allocation remain byte-for-byte unchanged.
    #[cfg(test)]
    witness: Option<Witness>,
}

#[cfg(test)]
#[derive(Default)]
struct Witness {
    free: std::collections::VecDeque<bool>,
    values: Vec<bool>,
    weight: usize,
    inputs: Vec<Vec<bool>>,
}

impl Cnf {
    fn var(&mut self) -> i32 {
        self.vars += 1;
        #[cfg(test)]
        if let Some(w) = &mut self.witness { w.values.push(false); }
        self.vars as i32
    }
    fn vars(&mut self, n: usize) -> Vec<i32> {
        (0..n).map(|_| self.var()).collect()
    }
    fn free_vars(&mut self, n: usize) -> Vec<i32> {
        let xs = self.vars(n);
        #[cfg(test)]
        for &x in &xs { self.set_free(x); }
        xs
    }
    #[cfg(test)]
    fn set_free(&mut self, x: i32) {
        if let Some(w) = &mut self.witness {
            w.values[x as usize - 1] = w.free.pop_front().expect("missing witness bit");
        }
    }
    #[cfg(test)]
    fn eval(&self, x: i32) -> bool {
        self.witness.as_ref().unwrap().values[x.unsigned_abs() as usize - 1] ^ (x < 0)
    }
    #[cfg(test)]
    fn set_value(&mut self, x: i32, value: bool) {
        self.witness.as_mut().unwrap().values[x as usize - 1] = value;
    }
    fn add(&mut self, c: Vec<i32>) {
        self.clauses.push(c);
    }
    fn or(&mut self, xs: &[i32]) -> i32 {
        let y = self.var();
        #[cfg(test)]
        if self.witness.is_some() { self.set_value(y, xs.iter().any(|&x| self.eval(x))); }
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
            #[cfg(test)]
            if self.witness.is_some() { self.set_value(t, self.eval(acc) ^ self.eval(x)); }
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
        #[cfg(test)]
        self.set_free(z);
        let mut c = vec![-z];
        c.extend_from_slice(xs);
        self.add(c);
        z
    }
    fn at_most(&mut self, xs: &[i32], k: usize) {
        let n = xs.len();
        #[cfg(test)]
        if self.witness.is_some() {
            let weight = xs.iter().filter(|&&x| self.eval(x)).count();
            self.witness.as_mut().unwrap().weight = weight;
        }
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
        #[cfg(test)]
        if self.witness.is_some() {
            let mut count = 0;
            for i in 0..n {
                count += usize::from(self.eval(xs[i]));
                for j in 0..k { self.set_value(s[i][j], count > j); }
            }
        }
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
        self.model_into(n, start, k, Cnf::default())
    }

    fn model_into(&self, n: usize, start: usize, k: usize, mut f: Cnf) -> Cnf {
        let (nc, rows) = (self.cells(), self.rows);
        let cell_or = |f: &mut Cnf, s: &Sym| -> Vec<i32> {
            (0..nc).map(|c| f.or(&(0..rows).map(|i| s[i * nc + c]).collect::<Vec<_>>())).collect()
        };
        let mut a: Vec<Sym> = vec![f.free_vars(rows * nc)];
        let mut units = Vec::new();
        for t in 0..n {
            #[cfg(test)]
            if f.witness.is_some() {
                let values = a[t].iter().map(|&v| f.eval(v)).collect();
                f.witness.as_mut().unwrap().inputs.push(values);
            }
            let act = cell_or(&mut f, &a[t]);
            if t == 0 {
                f.add(vec![act[0]]);
            }
            units.extend_from_slice(&act);
            units.extend_from_slice(&act);
            if t + 1 == n {
                break;
            }
            let e = f.free_vars(rows * nc);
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
    // A slow bit-index reference, intentionally independent of the CNF's
    // coordinate lookup, and a translation of the observed differences
    // (not of the concrete state trajectory).
    fn move_word(x: u64, m: Mv) -> u64 {
        let mut out = 0;
        for y in 0..8i32 {
            for c in 0..8i32 {
                let dst = (c + m[0]).rem_euclid(8) + 8 * (y + m[1]).rem_euclid(8);
                out |= ((x >> (c + 8*y)) & 1) << dst;
            }
        }
        out
    }

    fn ref_react(s: &mut [u64; 16]) {
        let x = *s;
        for i in 0..16 {
            s[i] = x[i] ^ (!x[(i+1)%16] & x[(i+2)%16]) ^
                (!x[(i+1)%16] & !x[(i+3)%16] & x[(i+4)%16]);
        }
    }

    fn ref_tail(d: &Design, s: &mut [u64;16], r: usize, rc: &[u64;16]) {
        for i in 0..16 {
            let src = s[i];
            for m in &d.leak[i] {
                let v = [m[0]+d.ldrift[i][0]*(r%4) as i32, m[1]+d.ldrift[i][1]*(r%4) as i32];
                s[(i+d.jump)%16] ^= move_word(src, v);
            }
        }
        for i in 0..16 {
            let src = s[i];
            for m in &d.spread[i] {
                let v = [m[0]+d.sdrift[i][0]*(r%4) as i32, m[1]+d.sdrift[i][1]*(r%4) as i32];
                s[i] ^= move_word(src, v);
            }
            s[i] ^= rc[i];
        }
    }

    fn ref_constants() -> [[u64;16];44] {
        let mut s = 0x6A09_E667_F3BC_C908u64;
        core::array::from_fn(|_| core::array::from_fn(|_| {
            for _ in 0..64 { s = (s << 1) ^ if s >> 63 != 0 { 0x1B } else { 0 }; }
            s
        }))
    }

    fn xor_states(x: &[u64;16], y: &[u64;16]) -> [u64;16] {
        core::array::from_fn(|i| x[i]^y[i])
    }

    fn push_bits(q: &mut std::collections::VecDeque<bool>, x: u64, trans: Mv) {
        let x = move_word(x, trans);
        q.extend((0..64).map(|i| (x >> i) & 1 != 0));
    }

    fn push_state(q: &mut std::collections::VecDeque<bool>, x: &[u64;16], trans: Mv) {
        for &row in x { push_bits(q, row, trans); }
    }

    // Explicit five tie flags in the independently Lean-checked aligned
    // coordinates. The row-15 difference is supplied after gate 1.
    fn ref_hunt_cost(seen: &[u64;16]) -> usize {
        let align = [[6,4],[0,0],[0,0],[6,3],[2,0],[4,7],[0,0],[2,5],
                     [3,0],[0,0],[5,5],[0,0],[0,0],[0,0],[3,0],[0,0]];
        let x: [u64;16] = core::array::from_fn(|i| move_word(seen[i], neg(&align[i])));
        let gates = [(14,9),(8,3),(10,15),(5,14),(0,3),(4,1),(5,0),(7,10)];
        let active: usize = gates.iter().map(|&(a,b)| (x[a]|x[b]).count_ones() as usize).sum();
        let ties = [!x[14]&x[9]&x[5], !x[3]&x[8]&x[0], !x[10]&x[15]&x[7],
                    !x[5]&x[14]&x[0], !x[0]&x[3]&x[5]];
        active - ties.iter().map(|t| t.count_ones() as usize).sum::<usize>()
    }

    fn actual_witness(d: &Design, start: usize, n: usize, mut x: [u64;16], delta: [u64;16])
        -> (std::collections::VecDeque<bool>, usize, Vec<Vec<bool>>)
    {
        let mut y = xor_states(&x, &delta);
        let first = delta.iter().fold(0, |a,b| a|b).trailing_zeros() as i32;
        assert!(first < 64);
        let trans = [-(first%8), -(first/8)];
        let mut free = std::collections::VecDeque::new();
        push_state(&mut free, &delta, trans);
        let rc = ref_constants();
        let mut cost = 0;
        let mut inputs = Vec::new();
        for t in 0..n {
            let a = xor_states(&x, &y);
            let mut bits = std::collections::VecDeque::new();
            push_state(&mut bits, &a, trans);
            inputs.push(bits.into_iter().collect());
            cost += 2*a.iter().fold(0u64, |a,b| a|b).count_ones() as usize;
            if t+1 == n { break; }
            ref_react(&mut x);
            ref_react(&mut y);
            let b = xor_states(&x, &y);
            push_state(&mut free, &b, trans);
            let mut seen = b;
            for (j,h) in d.hunts.iter().enumerate() {
                let gx = move_word(x[h.pred],h.pm) & !move_word(x[h.other],h.om);
                let gy = move_word(y[h.pred],h.pm) & !move_word(y[h.other],h.om);
                let z = gx^gy;
                push_bits(&mut free,z,trans);
                x[h.prey] ^= gx;
                y[h.prey] ^= gy;
                if j == 1 { seen[15] ^= z; }
            }
            cost += ref_hunt_cost(&seen);
            ref_tail(d,&mut x,start+t,&rc[start+t]);
            ref_tail(d,&mut y,start+t,&rc[start+t]);
        }
        (free,cost,inputs)
    }

    #[test]
    fn ph256_actual_traces_satisfy_emitted_clauses() {
        let d = Design::decode(include_str!("../../../designs/ph-256.txt"));
        let mut seed = 0x123456789abcdef0u64;
        let mut rng = || {seed ^= seed<<13; seed ^= seed>>7; seed ^= seed<<17; seed};
        // All drift starts, a 3→0 boundary, and different first active cells.
        for start in 0..4 {
            let x = core::array::from_fn(|_| rng());
            let mut delta = [0u64;16];
            delta[(start*5+3)%16] = 1u64 << (start*11+7);
            delta[(start*5+4)%16] = 1u64 << (start*11+7);
            let n = if start == 3 { 3 } else { 2 };
            let (bits,cost,inputs) = actual_witness(&d,start,n,x,delta);
            let cnf = d.model_into(n,start,cost,Cnf {
                witness: Some(Witness { free: bits.clone(), ..Default::default() }),
                ..Default::default()
            });
            let w = cnf.witness.as_ref().unwrap();
            assert!(w.free.is_empty());
            assert_eq!(w.weight,cost,"phase {start}");
            assert_eq!(w.inputs,inputs,"phase {start}: exact round inputs");
            assert_eq!(w.values.len(),cnf.vars as usize);
            assert!(cnf.clauses.iter().all(|c| c.iter().any(|&l| cnf.eval(l))),"phase {start}");
            drop(cnf);
            // The very same trace must violate the lower weight threshold.
            let lower = d.model_into(n,start,cost-1,Cnf {
                witness: Some(Witness { free: bits, ..Default::default() }),
                ..Default::default()
            });
            assert!(lower.clauses.iter().any(|c| !c.iter().any(|&l| lower.eval(l))));
        }
        // Dense differences give substantial coverage of repeated-read
        // ties without allocating an enormous cardinality counter.
        for start in 0..4 {
            for _ in 0..2 {
                let x = core::array::from_fn(|_| rng());
                let delta = core::array::from_fn(|_| rng());
                let (bits,cost,inputs) = actual_witness(&d,start,4,x,delta);
                let cnf = d.model_into(4,start,usize::MAX,Cnf {
                    witness: Some(Witness { free: bits, ..Default::default() }),
                    ..Default::default()
                });
                let w = cnf.witness.as_ref().unwrap();
                assert!(w.free.is_empty());
                assert_eq!(w.weight,cost);
                assert_eq!(w.inputs,inputs);
                assert!(cnf.clauses.iter().all(|c| c.iter().any(|&l| cnf.eval(l))));
            }
        }

    }

}
