//! Print the test vectors (the content of `designs/ph-32-vectors.txt`).
//!   cargo run --release --example vectors > ../designs/ph-32-vectors.txt
use pherohash::*;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    let mut s: State = [0; ROWS];
    permute(&mut s);
    let words: Vec<String> = s.iter().map(|w| format!("{w:04x}")).collect();
    println!("permute_zero {}", words.join(" "));
    let seq: Vec<u8> = (0..=255u8).collect();
    let cases: [(&str, &[u8], usize); 5] = [
        ("xof_empty_32", b"", 32),
        ("xof_abc_16", b"abc", 16),
        ("xof_seq7_16", &seq[..7], 16),
        ("xof_seq8_16", &seq[..8], 16),
        ("xof_seq64_16", &seq[..64], 16),
    ];
    for (name, msg, len) in cases {
        let mut out = vec![0u8; len];
        xof(msg, &mut out);
        println!("{name} {}", hex(&out));
    }
}
