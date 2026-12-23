//! Tiny, deterministic PUBLIC cross-implementation research fixture.
//! Not a key generator or a secure parameter set.
#![allow(dead_code)]
#[path = "../ph256.rs"]
mod ph256;
#[cfg(target_arch = "aarch64")]
#[path = "../ph256_neon.rs"]
mod ph256_neon;

type Digest = [u16; 2];

fn compress(bits: &[bool; 1024]) -> Digest {
    let mut state = [0u64; 16];
    for (j, bit) in bits.iter().enumerate() {
        if *bit {
            state[j / 64] |= 1 << (j % 64);
        }
    }
    ph256::permute(&mut state);
    std::array::from_fn(|i| {
        let mut sum = 0u32;
        for j in 0..1024usize {
            if (state[j / 64] >> (j % 64)) & 1 != 0 {
                sum += ((17 + 29 * i + 13 * j + j * j) % 257) as u32;
            }
        }
        (sum % 257) as u16
    })
}

fn leaf(b: Option<&[u8]>) -> Digest {
    let mut block = [false; 1024];
    if let Some(b) = b {
        assert_eq!(b.len(), 127);
        block[1] = true;
        for (j, byte) in b.iter().enumerate() {
            for h in 0..8 {
                block[2 + 8 * j + h] = (byte >> h) & 1 != 0;
            }
        }
    }
    compress(&block)
}

fn branch(a: Digest, b: Digest) -> Digest {
    let mut block = [false; 1024];
    block[0] = true;
    for (j, x) in a.into_iter().chain(b).enumerate() {
        for k in 0..9 {
            block[1 + 9 * j + k] = (x >> k) & 1 != 0;
        }
    }
    compress(&block)
}

fn hash_bytes(m: &[u8]) -> Digest {
    let mut padded = m.to_vec();
    let pad = 127 - m.len() % 127;
    if pad == 1 {
        padded.push(0x9f);
    } else {
        padded.push(0x1f);
        padded.resize(padded.len() + pad - 2, 0);
        padded.push(0x80);
    }
    let mut acc = leaf(None);
    for chunk in padded.chunks_exact(127).rev() {
        acc = branch(leaf(Some(chunk)), acc);
    }
    acc
}

fn main() {
    for n in [0, 1, 126, 127, 128, 255, 256, 513] {
        let msg: Vec<u8> = (0..n).map(|i| (i * 251 + 7) as u8).collect();
        let d = hash_bytes(&msg);
        println!("{n} {} {}", d[0], d[1]);
    }
}
