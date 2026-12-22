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

    let dir = env::var("OPENSSL_DIR").unwrap_or_else(|_| "/opt/homebrew/opt/openssl".into());
    println!("cargo:rustc-link-search=native={dir}/lib");
    println!("cargo:rustc-link-lib=dylib=crypto");
}
