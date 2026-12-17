//! The spec's linear layer (shift and mix) as a byte-level reference and as
//! GF(2) matrices, and the trail bounds the wide-trail theorem proves for it.
//!
//! The 64 columns are the cells of an S-box layer (κ on 8 cells, one byte
//! each: bit r of byte j is row r, column j). Group them as 8 groups of 8:
//! byte `j = 8g + i` is entry `i` of group `g`. One linear layer is:
//!
//! 1. **shift**: byte (g, i) moves to group (g + i) mod 8, same entry. Each
//!    group's 8 bytes land in 8 different groups (like AES ShiftRows).
//! 2. **mix**: each group is multiplied by the circulant matrix
//!    `cir(1, 1, 4, 1, 8, 5, 2, 9)` over GF(2^8) mod x^8+x^4+x^3+x^2+1 (the
//!    Whirlpool matrix), which is MDS: branch number 9.
//!
//! The wide-trail theorem (Daemen and Rijmen) then gives at least 9 active
//! S-boxes in any 2 rounds and 9^2 = 81 in any 4, for differential and for
//! linear trails (the transpose of an MDS matrix is MDS and the inverse
//! shift is also diffusion-optimal).

use crate::{ROWS, State};
use std::prelude::rust_2024::*;
use std::sync::OnceLock;
use std::vec;

/// Field polynomial x^8 + x^4 + x^3 + x^2 + 1.
pub const POLY: u16 = 0x11D;
/// First row of the circulant mixing matrix.
pub const CIRC: [u8; 8] = [1, 1, 4, 1, 8, 5, 2, 9];
/// Branch number of the mixing matrix (checked by a test).
pub const BRANCH: usize = 9;

/// Multiplication in GF(2^8) mod [`POLY`].
pub fn gmul(mut a: u8, mut b: u8) -> u8 {
    let mut r = 0u8;
    while b != 0 {
        if b & 1 == 1 {
            r ^= a;
        }
        let hi = a & 0x80;
        a <<= 1;
        if hi != 0 {
            a ^= (POLY & 0xff) as u8;
        }
        b >>= 1;
    }
    r
}

fn to_bytes(s: &State) -> [u8; 64] {
    core::array::from_fn(|j| (0..ROWS).fold(0u8, |acc, r| acc | ((((s[r] >> j) & 1) as u8) << r)))
}

fn from_bytes(b: &[u8; 64]) -> State {
    core::array::from_fn(|r| (0..64).fold(0u64, |acc, j| acc | ((((b[j] >> r) & 1) as u64) << j)))
}

/// The layer, byte by byte (reference implementation).
pub fn layer_ref(s: &mut State) {
    let b = to_bytes(s);
    let mut t = [0u8; 64];
    for g in 0..8 {
        for i in 0..8 {
            t[8 * ((g + i) % 8) + i] = b[8 * g + i];
        }
    }
    let mut m = [0u8; 64];
    for g in 0..8 {
        for i in 0..8 {
            m[8 * g + i] = (0..8).fold(0u8, |acc, k| {
                acc ^ gmul(CIRC[(k + 8 - i) % 8], t[8 * g + k])
            });
        }
    }
    *s = from_bytes(&m);
}

/// A 512 x 512 matrix over GF(2): row `o` is the mask of input cells that
/// output cell `o` (= row * 64 + column) XORs together.
pub type Matrix = Vec<[u64; ROWS]>;

/// The layer, its transpose and its inverse as matrices.
pub struct Mats {
    pub fwd: Matrix,
    pub tr: Matrix,
    pub inv: Matrix,
}

/// Apply a matrix to a state.
pub fn apply(m: &Matrix, s: &mut State) {
    let x = *s;
    let mut y = [0u64; ROWS];
    for (o, row) in m.iter().enumerate() {
        let par = row
            .iter()
            .zip(&x)
            .fold(0u32, |acc, (a, b)| acc ^ (a & b).count_ones())
            & 1;
        y[o / 64] |= (par as u64) << (o % 64);
    }
    *s = y;
}

/// Build (once) the matrices of the layer.
pub fn mats() -> &'static Mats {
    static M: OnceLock<Mats> = OnceLock::new();
    M.get_or_init(|| {
        let mut fwd = vec![[0u64; ROWS]; 512];
        let mut tr = vec![[0u64; ROWS]; 512];
        for k in 0..512 {
            let mut e = [0u64; ROWS];
            e[k / 64] = 1 << (k % 64);
            layer_ref(&mut e);
            for o in 0..512 {
                if (e[o / 64] >> (o % 64)) & 1 == 1 {
                    fwd[o][k / 64] |= 1 << (k % 64);
                    tr[k][o / 64] |= 1 << (o % 64);
                }
            }
        }
        let inv = invert(&fwd);
        Mats { fwd, tr, inv }
    })
}

/// Gauss-Jordan inversion over GF(2).
fn invert(m: &Matrix) -> Matrix {
    let mut a: Vec<[u64; 16]> = m
        .iter()
        .enumerate()
        .map(|(i, r)| {
            let mut row = [0u64; 16];
            row[..8].copy_from_slice(r);
            row[8 + i / 64] |= 1 << (i % 64);
            row
        })
        .collect();
    for col in 0..512 {
        let bit = |r: &[u64; 16]| (r[col / 64] >> (col % 64)) & 1 == 1;
        let piv = (col..512).find(|&r| bit(&a[r])).expect("layer is singular");
        a.swap(col, piv);
        let p = a[col];
        for r in 0..512 {
            if r != col && bit(&a[r]) {
                for w in 0..16 {
                    a[r][w] ^= p[w];
                }
            }
        }
    }
    a.into_iter()
        .map(|r| core::array::from_fn(|w| r[8 + w]))
        .collect()
}

/// Proven minimum number of active S-boxes (columns) in any trail over `n`
/// rounds: 81 per 4 rounds by the wide-trail theorem, plus 1, 9 or 10 for 1,
/// 2 or 3 leftover rounds (1 round: a nonzero difference or mask stays
/// nonzero; 2 rounds: the branch number; 3 rounds: 2 rounds plus 1).
pub fn min_active(n: usize) -> usize {
    BRANCH * BRANCH * (n / 4) + [0, 1, BRANCH, BRANCH + 1][n % 4]
}

/// Fewest rounds whose proven bound reaches `target` bits at `bits` per
/// active S-box.
pub fn proven_rounds(bits: f64, target: f64) -> usize {
    (1..)
        .find(|&n| min_active(n) as f64 * bits >= target)
        .unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analysis::next_rand;

    fn det_nonzero(m: &[Vec<u8>]) -> bool {
        // Gaussian elimination over GF(2^8).
        let n = m.len();
        let mut a: Vec<Vec<u8>> = m.to_vec();
        let inv = |x: u8| (1..=255u8).find(|&y| gmul(x, y) == 1).unwrap();
        for c in 0..n {
            let Some(p) = (c..n).find(|&r| a[r][c] != 0) else {
                return false;
            };
            a.swap(c, p);
            let f = inv(a[c][c]);
            for r in c + 1..n {
                let t = gmul(a[r][c], f);
                for k in c..n {
                    a[r][k] ^= gmul(t, a[c][k]);
                }
            }
        }
        true
    }

    /// Every square submatrix is nonsingular, so the matrix is MDS.
    #[test]
    fn circulant_is_mds() {
        let m: Vec<Vec<u8>> = (0..8)
            .map(|i| (0..8).map(|k| CIRC[(k + 8 - i) % 8]).collect())
            .collect();
        for size in 1..=8usize {
            for rows in 0u32..256 {
                if rows.count_ones() as usize != size {
                    continue;
                }
                for cols in 0u32..256 {
                    if cols.count_ones() as usize != size {
                        continue;
                    }
                    let sub: Vec<Vec<u8>> = (0..8)
                        .filter(|r| rows >> r & 1 == 1)
                        .map(|r| {
                            (0..8)
                                .filter(|c| cols >> c & 1 == 1)
                                .map(|c| m[r][c])
                                .collect()
                        })
                        .collect();
                    assert!(det_nonzero(&sub), "singular {rows:08b} x {cols:08b}");
                }
            }
        }
    }

    #[test]
    fn matrices_agree_with_reference() {
        let m = mats();
        let mut seed = 3;
        let dot = |a: &State, b: &State| {
            a.iter()
                .zip(b)
                .map(|(x, y)| (x & y).count_ones())
                .sum::<u32>()
                % 2
        };
        for _ in 0..50 {
            let x: State = core::array::from_fn(|_| next_rand(&mut seed));
            let u: State = core::array::from_fn(|_| next_rand(&mut seed));
            let (mut a, mut b) = (x, x);
            layer_ref(&mut a);
            apply(&m.fwd, &mut b);
            assert_eq!(a, b);
            apply(&m.inv, &mut b);
            assert_eq!(b, x);
            let mut tu = u;
            apply(&m.tr, &mut tu);
            assert_eq!(dot(&u, &a), dot(&tu, &x));
        }
    }

    #[test]
    fn bound_arithmetic() {
        assert_eq!(min_active(4), 81);
        assert_eq!(min_active(2), 9);
        // Differential: 2.19 bits per active column.
        assert_eq!(proven_rounds(crate::bounds::COLUMN_DIFF_BITS, 512.0), 12);
        // Linear: 2 bits per active column.
        assert_eq!(proven_rounds(crate::bounds::COLUMN_LIN_BITS, 512.0), 16);
    }
}
