//! Print the test vectors used in the draft and in the Lean reference model.

use pherohash::*;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let mut s: State = [0; ROWS];
    permute(&mut s);
    println!("P(0):");
    for (i, w) in s.iter().enumerate() {
        println!("  row {i}: {w:016x}");
    }

    println!("RC[0]:");
    for (i, w) in RC[0].iter().enumerate() {
        println!("  row {i}: {w:016x}");
    }

    let seq: Vec<u8> = (0..=255u8).collect();
    let cases: [(&str, &[u8], usize); 5] = [
        ("empty", b"", 64),
        ("\"abc\"", b"abc", 32),
        ("31 bytes 00..1e", &seq[..31], 32),
        ("32 bytes 00..1f", &seq[..32], 32),
        ("256 bytes 00..ff", &seq[..], 32),
    ];
    for (name, msg, len) in cases {
        let mut out = vec![0u8; len];
        xof(msg, &mut out);
        println!("XOF({name}, {len}) = {}", hex(&out));
    }
}
