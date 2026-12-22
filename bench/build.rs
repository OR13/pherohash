//! Writes PH-256.unconfirmed's tables from designs/ph-256.txt, and links
//! OpenSSL's libcrypto for the reference SHAKE256 (OPENSSL_DIR, default
//! /opt/homebrew/opt/openssl).
use std::{env, fs, path::Path};

fn mv(s: &str) -> String {
    let (a, b) = s.split_once('.').unwrap();
    format!("({a}, {b})")
}

fn main() {
    let design = "../designs/ph-256.txt";
    println!("cargo:rerun-if-changed={design}");
    println!("cargo:rerun-if-env-changed=OPENSSL_DIR");
    let text = fs::read_to_string(design).unwrap();
    let kv: std::collections::HashMap<&str, &str> =
        text.split_whitespace().map(|t| t.split_once('=').unwrap()).collect();
    let lists = |k: &str| {
        kv[k].split(';').map(|e| format!("&[{}]", e.split(',').map(mv).collect::<Vec<_>>().join(", ")))
            .collect::<Vec<_>>().join(", ")
    };
    let moves = |k: &str| kv[k].split(';').map(mv).collect::<Vec<_>>().join(", ");
    let hunts = kv["hunt"].split(';').map(|h| {
        let f: Vec<&str> = h.split('/').collect();
        format!("Hunt {{ prey: {}, predator: {}, predator_move: {}, other: {}, other_move: {} }}",
                f[0], f[1], mv(f[2]), f[3], mv(f[4]))
    }).collect::<Vec<_>>();
    let out = format!(
        "pub const JUMP: usize = {};\n\
         pub const LEAK: [&[Move]; 16] = [{}];\n\
         pub const LEAK_DRIFT: [Move; 16] = [{}];\n\
         pub const SPREAD: [&[Move]; 16] = [{}];\n\
         pub const SPREAD_DRIFT: [Move; 16] = [{}];\n\
         pub const HUNTS: [Hunt; {}] = [{}];\n",
        kv["jump"], lists("leak"), moves("ldrift"), lists("spread"), moves("sdrift"), hunts.len(), hunts.join(", "));
    fs::write(Path::new(&env::var("OUT_DIR").unwrap()).join("ph256_tables.rs"), out).unwrap();

    // Straight-line rounds, one per drift phase K = r mod 4, every move a
    // constant (a mod 8, b mod 8).
    let pm = |s: &str| -> (i32, i32) { let (a, b) = s.split_once('.').unwrap(); (a.parse().unwrap(), b.parse().unwrap()) };
    let leak: Vec<Vec<(i32, i32)>> = kv["leak"].split(';').map(|e| e.split(',').map(pm).collect()).collect();
    let spread: Vec<Vec<(i32, i32)>> = kv["spread"].split(';').map(|e| e.split(',').map(pm).collect()).collect();
    let ld: Vec<(i32, i32)> = kv["ldrift"].split(';').map(pm).collect();
    let sd: Vec<(i32, i32)> = kv["sdrift"].split(';').map(pm).collect();
    let jump: usize = kv["jump"].parse().unwrap();
    let c = |m: (i32, i32), d: (i32, i32), k: i32| format!("mvc::<{}, {}>", (m.0 + k * d.0).rem_euclid(8), (m.1 + k * d.1).rem_euclid(8));
    let mut code = String::new();
    for k in 0..4 {
        code += &format!("#[inline(always)]\nfn round_c{k}(s: &mut State, rc: &[u64; ROWS]) {{\n    react(s);\n");
        for h in kv["hunt"].split(';') {
            let f: Vec<&str> = h.split('/').collect();
            code += &format!("    s[{}] ^= {}(s[{}]) & !{}(s[{}]);\n", f[0], c(pm(f[2]), (0, 0), 0), f[1], c(pm(f[4]), (0, 0), 0), f[3]);
        }
        for (i, ms) in leak.iter().enumerate() {
            code += &format!("    let src = s[{i}];\n");
            for &m in ms {
                code += &format!("    s[{}] ^= {}(src);\n", (i + jump) % 16, c(m, ld[i], k));
            }
        }
        for (i, ms) in spread.iter().enumerate() {
            code += &format!("    let x = s[{i}];\n    s[{i}] ^= {}(x) ^ {}(x);\n", c(ms[0], sd[i], k), c(ms[1], sd[i], k));
        }
        code += "    for i in 0..ROWS {\n        s[i] ^= rc[i];\n    }\n}\n";
    }
    fs::write(Path::new(&env::var("OUT_DIR").unwrap()).join("ph256_rounds.rs"), code).unwrap();

    let hunts: Vec<(usize, usize, (i32, i32), usize, (i32, i32))> = kv["hunt"].split(';').map(|h| {
        let f: Vec<&str> = h.split('/').collect();
        (f[0].parse().unwrap(), f[1].parse().unwrap(), pm(f[2]), f[3].parse().unwrap(), pm(f[4]))
    }).collect();
    let neon = gen_neon(&hunts, &leak, &ld, &spread, &sd, jump);
    fs::write(Path::new(&env::var("OUT_DIR").unwrap()).join("ph256_neon_rounds.rs"), neon).unwrap();

    let dir = env::var("OPENSSL_DIR").unwrap_or_else(|_| "/opt/homebrew/opt/openssl".into());
    println!("cargo:rustc-link-search=native={dir}/lib");
    println!("cargo:rustc-link-lib=dylib=crypto");
}

type M = (i32, i32);

/// The constants of `mv2` for a pair of rows: lane 0 moved by `m0`, lane 1
/// by `m1` (each `(a, b)`, any sign): per-byte left and right shift counts
/// and the table that rotates each 64-bit lane by `b` bytes.
fn mv2(x: &str, m0: M, m1: M) -> String {
    let (a0, b0, a1, b1) = (m0.0.rem_euclid(8), m0.1.rem_euclid(8), m1.0.rem_euclid(8), m1.1.rem_euclid(8));
    // Rotate each byte: immediate shifts when both lanes agree, else
    // per-byte shift counts (the right shift derived from the left).
    let rot = if a0 == a1 {
        if a0 == 0 { x.to_string() } else { format!("rotb::<{a0}, {}>({x})", 8 - a0) }
    } else {
        let l: Vec<String> = (0..16).map(|i| if i < 8 { a0 } else { a1 }.to_string()).collect();
        format!("rotv({x}, [{}])", l.join(", "))
    };
    if b0 == 0 && b1 == 0 {
        return rot;
    }
    let t: Vec<String> = (0..16).map(|i| {
        let (lane, d) = (i / 8, i % 8);
        let b = if lane == 0 { b0 } else { b1 };
        (8 * lane + (d - b).rem_euclid(8)).to_string()
    }).collect();
    format!("vqtbl1q_u8({rot}, vld1q_u8([{}u8].as_ptr()))", t.join(", "))
}

/// The vector with row `a` in lane 0 and row `b` in lane 1.
fn pair(a: usize, b: usize) -> String {
    format!("pr::<{}, {}>(v[{}], v[{}])", a % 2, b % 2, a / 2, b / 2)
}

/// XOR lane `lane` of `t` into row `row`.
fn into_row(row: usize, t: &str, lane: usize) -> String {
    format!("    v[{}] = veorq_u8(v[{}], put::<{}, {}>({t}));\n", row / 2, row / 2, row % 2, lane)
}

/// NEON rounds: the state as 8 vectors of two rows each (rows 2j, 2j + 1).
fn gen_neon(hunts: &[(usize, usize, M, usize, M)], leak: &[Vec<M>], ld: &[M], spread: &[Vec<M>], sd: &[M], jump: usize) -> String {
    let dr = |m: M, d: M, k: i32| (m.0 + k * d.0, m.1 + k * d.1);
    let mut code = String::new();
    for k in 0..4i32 {
        code += &format!("#[inline(always)]\nunsafe fn nround_c{k}(v: &mut [V; 8], rc: &[u64; ROWS]) {{ unsafe {{\n");
        // React: new row i from old rows i .. i + 4.
        code += "    let o = *v;\n";
        for j in 0..8 {
            let (j1, j2) = ((j + 1) % 8, (j + 2) % 8);
            code += &format!("    {{ let b1 = pr::<1, 0>(o[{j}], o[{j1}]); let b3 = pr::<1, 0>(o[{j1}], o[{j2}]);\n      v[{j}] = veorq_u8(veorq_u8(o[{j}], vbicq_u8(o[{j1}], b1)), vbicq_u8(vbicq_u8(o[{j2}], b1), b3)); }}\n");
        }
        // Hunts, two at a time when the second does not read the first's prey.
        let mut i = 0;
        while i < hunts.len() {
            let a = hunts[i];
            let pairable = i + 1 < hunts.len() && {
                let b = hunts[i + 1];
                b.1 != a.0 && b.3 != a.0 && b.0 != a.0
            };
            if pairable {
                let b = hunts[i + 1];
                code += &format!("    {{ let t = vbicq_u8({}, {});\n", mv2(&pair(a.1, b.1), a.2, b.2), mv2(&pair(a.3, b.3), a.4, b.4));
                code += &into_row(a.0, "t", 0);
                code += &into_row(b.0, "t", 1);
                code += "    }\n";
                i += 2;
            } else {
                code += &format!("    {{ let t = vbicq_u8({}, {});\n", mv2(&pair(a.1, a.1), a.2, a.2), mv2(&pair(a.3, a.3), a.4, a.4));
                code += &into_row(a.0, "t", 0);
                code += "    }\n";
                i += 1;
            }
        }
        // Leak: steps k = 0 .. 15 in order, step k XORing L_k(row k) into
        // row k + jump. Steps are grouped in levels: a step's level is one
        // more than that of the step that last wrote its source row. All
        // reads of a level happen before its writes.
        let mut written_at = [None::<usize>; 16]; // row -> (step) last writer
        let mut level = [0usize; 16];
        for s in 0..16 {
            level[s] = written_at[s].map_or(0, |w| level[w] + 1);
            written_at[(s + jump) % 16] = Some(s);
        }
        // Check: no step reads a row that a later step (in order) writes at
        // a lower level (that write would become visible too early).
        for s in 0..16 {
            for w in s + 1..16 {
                if (w + jump) % 16 == s {
                    assert!(level[w] >= level[s], "leak cannot be levelled");
                }
            }
        }
        let maxl = *level.iter().max().unwrap();
        for l in 0..=maxl {
            let steps: Vec<usize> = (0..16).filter(|&s| level[s] == l).collect();
            // Pair the steps whose destination rows share a vector, so the
            // result is XORed in whole; the rest go one at a time.
            let mut groups: Vec<Vec<usize>> = vec![];
            for m in 0..8 {
                let g: Vec<usize> = steps.iter().copied().filter(|&s| (s + jump) % 16 / 2 == m).collect();
                if g.len() == 2 {
                    groups.push(vec![g.iter().copied().find(|&s| (s + jump) % 2 == 0).unwrap(),
                                     g.iter().copied().find(|&s| (s + jump) % 2 == 1).unwrap()]);
                } else if g.len() == 1 {
                    groups.push(g);
                }
            }
            code += "    {\n";
            let mut writes = String::new();
            for (n, ch) in groups.iter().enumerate() {
                let (s0, s1) = (ch[0], *ch.get(1).unwrap_or(&ch[0]));
                let src = pair(s0, s1);
                let m = |s: usize, q: usize| dr(leak[s][q], ld[s], k);
                code += &format!("      let t{n} = veorq_u8({}, {});\n", mv2(&src, m(s0, 0), m(s1, 0)), mv2(&src, m(s0, 1), m(s1, 1)));
                if ch.len() == 2 {
                    let d = (s0 + jump) % 16 / 2;
                    writes += &format!("    v[{d}] = veorq_u8(v[{d}], t{n});\n");
                } else {
                    writes += &into_row((s0 + jump) % 16, &format!("t{n}"), 0);
                }
            }
            code += &writes;
            code += "    }\n";
        }
        // Spread: every row from its own old value.
        for j in 0..8 {
            let (r0, r1) = (2 * j, 2 * j + 1);
            let m = |r: usize, q: usize| dr(spread[r][q], sd[r], k);
            code += &format!("    {{ let x = v[{j}]; v[{j}] = veorq_u8(x, veorq_u8({}, {})); }}\n",
                             mv2("x", m(r0, 0), m(r1, 0)), mv2("x", m(r0, 1), m(r1, 1)));
        }
        for j in 0..8 {
            code += &format!("    v[{j}] = veorq_u8(v[{j}], vreinterpretq_u8_u64(vld1q_u64(rc[{}..].as_ptr())));\n", 2 * j);
        }
        code += "}}\n";
    }
    code
}
