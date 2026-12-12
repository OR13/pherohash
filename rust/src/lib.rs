//! PheroHash: an experimental extendable-output hash function.
//!
//! The permutation is a wide-trail design on an 8 by 64 grid of bits, held
//! as eight 64-bit rows: the degree-3 cellular automaton rule κ (kappa) runs
//! across each 8-cell column as an S-box, then a column shift and an MDS mix
//! over GF(2^8) spread differences between columns. A SHAKE-style sponge
//! turns it into an XOF. See `draft-steele-pherohash.md` at the repository
//! root for the specification.
//!
//! **Do not use this to protect real data.** PheroHash has had no public
//! cryptanalysis. Its trail bounds are proven, but that is not a proof of
//! security.

#![no_std]
#![forbid(unsafe_code)]
// Index loops and `% 2 == 0` are kept to mirror the specification text.
#![allow(clippy::needless_range_loop, clippy::manual_is_multiple_of)]

#[cfg(feature = "std")]
extern crate std;

#[cfg(feature = "std")]
pub mod analysis;
#[cfg(feature = "std")]
pub mod bounds;
#[cfg(feature = "std")]
pub mod wide;

/// Number of 64-bit rows in the state.
pub const ROWS: usize = 8;
/// Number of rounds of the permutation (placeholder).
pub const ROUNDS: usize = 24;
/// Sponge rate in bytes (rows 0 to 3).
pub const RATE: usize = 32;
/// Domain-separation byte for the XOF.
pub const DOMAIN_XOF: u8 = 0x1F;

/// The 512-bit permutation state: row `i`, bit `j` is the cell at row `i`, column `j`.
pub type State = [u64; ROWS];

/// Low byte of the field polynomial x^8 + x^4 + x^3 + x^2 + 1 of the mix.
pub const GF_POLY: u8 = 0x1D;
/// First row of the circulant mixing matrix (the Whirlpool matrix, MDS).
pub const MIX: [u8; 8] = [1, 1, 4, 1, 8, 5, 2, 9];
/// First row of its inverse, also circulant.
pub const MIX_INV: [u8; 8] = [4, 175, 14, 164, 194, 194, 203, 62];

/// One bit in every 8-bit lane of a row.
const LANE: u64 = 0x0101_0101_0101_0101;

/// Seed of the round-constant shift register: the first 64 bits of the
/// fractional part of the square root of 2.
pub const RC_SEED: u64 = 0x6A09_E667_F3BC_C908;
/// Feedback taps of the round-constant shift register: x^64 + x^4 + x^3 + x + 1.
pub const RC_POLY: u64 = 0x1B;

/// `rot(x, a)`: cell `j` of the result is cell `(j + a) mod 64` of `x`.
#[inline(always)]
pub const fn rot(x: u64, a: i32) -> u64 {
    x.rotate_right(a.rem_euclid(64) as u32)
}

/// Multiply the shift-register state by x modulo `RC_POLY`.
const fn lfsr_step(s: u64) -> u64 {
    (s << 1) ^ if s >> 63 == 1 { RC_POLY } else { 0 }
}

const fn make_round_constants() -> [[u64; ROWS]; ROUNDS] {
    let mut rc = [[0u64; ROWS]; ROUNDS];
    let mut s = RC_SEED;
    let mut r = 0;
    while r < ROUNDS {
        let mut i = 0;
        while i < ROWS {
            let mut k = 0;
            while k < 64 {
                s = lfsr_step(s);
                k += 1;
            }
            rc[r][i] = s;
            i += 1;
        }
        r += 1;
    }
    rc
}

/// Round constants: `RC[r][i]` is XORed into row `i` in round `r`.
pub const RC: [[u64; ROWS]; ROUNDS] = make_round_constants();

/// κ along a 64-cell row (not used by the permutation; kept for experiments): `y_j = x_j + (1+x_{j+1}) x_{j+2} + (1+x_{j+1})(1+x_{j+3}) x_{j+4}`.
#[inline(always)]
pub const fn kappa_row(x: u64) -> u64 {
    let n1 = !rot(x, 1);
    x ^ (n1 & rot(x, 2)) ^ (n1 & !rot(x, 3) & rot(x, 4))
}

/// κ across the 8 rows of every column at once (a ring of 8 cells per column).
#[inline(always)]
pub fn kappa_columns(s: &mut State) {
    let x = *s;
    for i in 0..ROWS {
        let n1 = !x[(i + 1) % ROWS];
        s[i] = x[i] ^ (n1 & x[(i + 2) % ROWS]) ^ (n1 & !x[(i + 3) % ROWS] & x[(i + 4) % ROWS]);
    }
}

/// Shift: the cell in column `8g + i` moves to column `8((g + i) mod 8) + i`,
/// so the 8 columns of each group go to 8 different groups.
#[inline(always)]
pub fn shift(s: &mut State) {
    for row in s.iter_mut() {
        let x = *row;
        *row = (0..8).fold(0, |y, i| y | (x & (LANE << i)).rotate_left(8 * i));
    }
}

/// Inverse of [`shift`].
pub fn shift_inverse(s: &mut State) {
    for row in s.iter_mut() {
        let x = *row;
        *row = (0..8).fold(0, |y, i| y | (x & (LANE << i)).rotate_right(8 * i) & (LANE << i));
    }
}

/// Rotate every 8-bit lane of `x` so that lane bit `i` takes lane bit
/// `(i + d) mod 8`.
#[inline(always)]
const fn lane_rot(x: u64, d: u32) -> u64 {
    if d == 0 {
        return x;
    }
    let lo = LANE * ((1u64 << (8 - d)) - 1);
    ((x >> d) & lo) | ((x << (8 - d)) & !lo)
}

/// Multiply every column (a byte whose bit `r` is row `r`) by 2 in GF(2^8).
#[inline(always)]
const fn xtime(p: &State) -> State {
    let t = p[7];
    [t, p[0], p[1] ^ t, p[2] ^ t, p[3] ^ t, p[4], p[5], p[6]]
}

/// Mix each group of 8 columns by the circulant matrix whose first row is
/// `coeffs`: column `8g + i` becomes the sum over `d` of
/// `coeffs[d] * column 8g + ((i + d) mod 8)`.
#[inline(always)]
pub fn mix_with(s: &mut State, coeffs: &[u8; 8]) {
    let mut out = [0u64; ROWS];
    for d in 0..8u32 {
        let mut v: State = core::array::from_fn(|r| lane_rot(s[r], d));
        let mut c = coeffs[d as usize];
        while c != 0 {
            if c & 1 == 1 {
                for r in 0..ROWS {
                    out[r] ^= v[r];
                }
            }
            v = xtime(&v);
            c >>= 1;
        }
    }
    *s = out;
}

/// The mix step.
#[inline(always)]
pub fn mix(s: &mut State) {
    mix_with(s, &MIX);
}

/// One round `r` of the permutation: react, shift, mix, add constant.
#[inline(always)]
pub fn round(s: &mut State, r: usize) {
    kappa_columns(s);
    shift(s);
    mix(s);
    for i in 0..ROWS {
        s[i] ^= RC[r][i];
    }
}

/// The PheroHash permutation P.
pub fn permute(s: &mut State) {
    for r in 0..ROUNDS {
        round(s, r);
    }
}

// ---------------------------------------------------------------------------
// Inverse permutation (used for testing invertibility, not for hashing).
// ---------------------------------------------------------------------------

/// Invert κ on a ring of `n` cells (4 <= n <= 64, n not a multiple of 6).
///
/// Since `x_j = y_j + f(x_{j+1}, ..., x_{j+4})`, guessing the top four cells
/// determines every other cell going down; the one guess that wraps around
/// consistently is the preimage.
pub fn kappa_ring_inverse(y: u64, n: u32) -> u64 {
    assert!((4..=64).contains(&n) && n % 6 != 0);
    let bit = |v: u64, j: u32| (v >> j) & 1;
    for guess in 0..16u64 {
        let mut x = guess << (n - 4);
        for j in (0..n - 4).rev() {
            let (a, b, c, d) = (bit(x, j + 1), bit(x, j + 2), bit(x, j + 3), bit(x, j + 4));
            let f = ((1 ^ a) & b) ^ ((1 ^ a) & (1 ^ c) & d);
            x |= (bit(y, j) ^ f) << j;
        }
        if kappa_ring(x, n) == y {
            return x;
        }
    }
    unreachable!("kappa is a bijection on rings whose size is not a multiple of 6")
}

/// κ on a ring of `n` cells held in the low `n` bits of a word.
pub fn kappa_ring(x: u64, n: u32) -> u64 {
    let bit = |j: u32| (x >> (j % n)) & 1;
    let mut y = 0;
    for j in 0..n {
        let v = bit(j) ^ ((1 ^ bit(j + 1)) & bit(j + 2)) ^ ((1 ^ bit(j + 1)) & (1 ^ bit(j + 3)) & bit(j + 4));
        y |= v << j;
    }
    y
}

/// Inverse of [`kappa_columns`].
pub fn kappa_columns_inverse(s: &mut State) {
    let y = *s;
    *s = [0; ROWS];
    for j in 0..64 {
        let mut col = 0u64;
        for i in 0..ROWS {
            col |= ((y[i] >> j) & 1) << i;
        }
        let x = kappa_ring_inverse(col, ROWS as u32);
        for i in 0..ROWS {
            s[i] |= ((x >> i) & 1) << j;
        }
    }
}

/// Inverse of round `r`.
pub fn round_inverse(s: &mut State, r: usize) {
    for i in 0..ROWS {
        s[i] ^= RC[r][i];
    }
    mix_with(s, &MIX_INV);
    shift_inverse(s);
    kappa_columns_inverse(s);
}

/// The inverse permutation P⁻¹.
pub fn permute_inverse(s: &mut State) {
    for r in (0..ROUNDS).rev() {
        round_inverse(s, r);
    }
}

// ---------------------------------------------------------------------------
// Sponge.
// ---------------------------------------------------------------------------

#[inline(always)]
fn xor_byte(s: &mut State, pos: usize, b: u8) {
    s[pos / 8] ^= (b as u64) << (8 * (pos % 8));
}

#[inline(always)]
fn get_byte(s: &State, pos: usize) -> u8 {
    (s[pos / 8] >> (8 * (pos % 8))) as u8
}

/// Incremental PheroHash absorber.
#[derive(Clone)]
pub struct Hasher {
    state: State,
    pos: usize,
    domain: u8,
}

impl Default for Hasher {
    fn default() -> Self {
        Self::new()
    }
}

impl Hasher {
    /// A new XOF instance.
    pub fn new() -> Self {
        Self::with_domain(DOMAIN_XOF)
    }

    /// A new instance with a custom domain-separation byte (must be nonzero
    /// and below 0x80).
    pub fn with_domain(domain: u8) -> Self {
        assert!(domain != 0 && domain < 0x80);
        Hasher { state: [0; ROWS], pos: 0, domain }
    }

    /// Absorb more message bytes.
    pub fn update(&mut self, data: &[u8]) -> &mut Self {
        for &b in data {
            xor_byte(&mut self.state, self.pos, b);
            self.pos += 1;
            if self.pos == RATE {
                permute(&mut self.state);
                self.pos = 0;
            }
        }
        self
    }

    /// Pad, finish absorbing, and return a reader for the output stream.
    pub fn finalize_xof(mut self) -> Reader {
        xor_byte(&mut self.state, self.pos, self.domain);
        xor_byte(&mut self.state, RATE - 1, 0x80);
        permute(&mut self.state);
        Reader { state: self.state, pos: 0 }
    }
}

/// Squeezing side of the sponge.
#[derive(Clone)]
pub struct Reader {
    state: State,
    pos: usize,
}

impl Reader {
    /// Fill `out` with the next output bytes.
    pub fn read(&mut self, out: &mut [u8]) {
        for o in out {
            if self.pos == RATE {
                permute(&mut self.state);
                self.pos = 0;
            }
            *o = get_byte(&self.state, self.pos);
            self.pos += 1;
        }
    }
}

/// PheroHash-XOF: write `out.len()` bytes of output for `msg`.
pub fn xof(msg: &[u8], out: &mut [u8]) {
    let mut h = Hasher::new();
    h.update(msg);
    h.finalize_xof().read(out);
}

/// PheroHash-256: the first 32 bytes of PheroHash-XOF.
pub fn hash256(msg: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    xof(msg, &mut out);
    out
}
