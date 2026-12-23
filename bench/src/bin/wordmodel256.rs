//! Cross-check transitions and XOF against the verified Lean model.
//! Accept bounded synthetic state/message fixtures.
#![allow(dead_code)]
#[path = "../ph256.rs"]
mod ph256;
#[cfg(target_arch = "aarch64")]
#[path = "../ph256_neon.rs"]
mod ph256_neon;

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (xof, path) = match args.as_slice() {
        [path] => (false, path),
        [flag, path] if flag == "--xof" => (true, path),
        _ => panic!("usage: wordmodel256 [--xof] FILE"),
    };
    let raw = std::fs::read_to_string(path).expect("read vectors");
    for line in raw.lines().filter(|l| !l.is_empty()) {
        let ws: Vec<u64> = line.split(' ').map(|s| s.parse().expect("decimal word")).collect();
        let n = usize::try_from(ws[0]).unwrap();
        if xof {
            assert!(n <= 1024 && ws.len() <= 1025);
            let msg: Vec<u8> = ws[1..].iter().map(|&b| u8::try_from(b).unwrap()).collect();
            let mut out = vec![0; n];
            let mut h = ph256::Hasher::<ph256::Scalar>::new();
            h.update(&msg);
            h.finalize(&mut out);
            for chunk in [1, 7, 63, 64, 65] {
                let mut h = ph256::Hasher::<ph256::Scalar>::new();
                for part in msg.chunks(chunk) {
                    h.update(part);
                }
                let mut streamed = vec![0; n];
                h.finalize(&mut streamed);
                assert_eq!(streamed, out);
            }
            println!("{}", out.iter().map(u8::to_string).collect::<Vec<_>>().join(" "));
        } else {
            assert_eq!(ws.len(), 17);
            assert!((1..=ph256::ROUNDS).contains(&n));
            let mut s: ph256::State = ws[1..].try_into().unwrap();
            for r in 0..n {
                ph256::round(&mut s, r);
            }
            println!("{}", s.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
        }
    }
}
