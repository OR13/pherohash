//! A plain portable SHAKE256 (Keccak-f[1600], FIPS 202), written in the same
//! style as the PheroHash code: no SIMD, no assembly. Checked against
//! OpenSSL in `main.rs`.

const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];
const RHO: [u32; 24] = [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44];
const PI: [usize; 24] = [10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1];

pub fn keccak_f(a: &mut [u64; 25]) {
    for rc in RC {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                a[x + 5 * y] ^= d;
            }
        }
        let mut t = a[1];
        for i in 0..24 {
            let j = PI[i];
            let tmp = a[j];
            a[j] = t.rotate_left(RHO[i]);
            t = tmp;
        }
        for y in 0..5 {
            let row = [a[5 * y], a[5 * y + 1], a[5 * y + 2], a[5 * y + 3], a[5 * y + 4]];
            for x in 0..5 {
                a[5 * y + x] = row[x] ^ (!row[(x + 1) % 5] & row[(x + 2) % 5]);
            }
        }
        a[0] ^= rc;
    }
}

pub const RATE: usize = 136;

pub fn shake256(msg: &[u8], out: &mut [u8]) {
    let mut a = [0u64; 25];
    let absorb = |a: &mut [u64; 25], block: &[u8]| {
        for i in 0..RATE / 8 {
            a[i] ^= u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
        }
        keccak_f(a);
    };
    let mut chunks = msg.chunks_exact(RATE);
    for b in &mut chunks {
        absorb(&mut a, b);
    }
    let rest = chunks.remainder();
    let mut b = [0u8; RATE];
    b[..rest.len()].copy_from_slice(rest);
    b[rest.len()] ^= 0x1F;
    b[RATE - 1] ^= 0x80;
    absorb(&mut a, &b);
    let mut it = out.chunks_mut(RATE).peekable();
    while let Some(c) = it.next() {
        for (j, o) in c.iter_mut().enumerate() {
            *o = (a[j / 8] >> (8 * (j % 8))) as u8;
        }
        if it.peek().is_some() {
            keccak_f(&mut a);
        }
    }
}
