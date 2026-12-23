//! Reproduce the PH-256 known-answer vectors. On ARM64 also require the
//! actual accelerated implementation to agree with the scalar reference.
#![allow(dead_code)]
#[path = "../ph256.rs"]
mod ph256;
#[cfg(target_arch = "aarch64")]
#[path = "../ph256_neon.rs"]
mod ph256_neon;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    for (message, length) in [
        (vec![], 32),
        (b"abc".to_vec(), 32),
        ((0..63).collect(), 32),
        ((0..64).collect(), 32),
        ((0..65).collect(), 80),
    ] {
        let mut out = vec![0; length];
        ph256::xof_with::<ph256::Scalar>(&message, &mut out);
        #[cfg(target_arch = "aarch64")]
        {
            let mut accelerated = vec![0; length];
            ph256::xof_with::<ph256::Neon>(&message, &mut accelerated);
            assert_eq!(out, accelerated, "PH-256 vector mismatch");
        }
        let input = if message.is_empty() { "-".to_owned() } else { hex(&message) };
        println!("{input} {length} {}", hex(&out));
    }
}
