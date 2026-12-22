//! PH-256.unconfirmed's permutation with NEON: the same function as
//! `ph256::permute`, checked against it in `main.rs`. The bit-sliced state
//! (16 rows of 64 bits) is held as 8 vectors of two rows; a move is two
//! byte rotation and a table lookup, on both rows at once. Two hunts, two
//! leak steps and two spread rows run per vector operation.
#![allow(unsafe_op_in_unsafe_fn)]
use crate::ph256::{ROUNDS, ROWS, RC, State};
use core::arch::aarch64::*;

type V = uint8x16_t;

/// Rotate every byte left by `A` (`B = 8 - A`).
#[inline(always)]
unsafe fn rotb<const A: i32, const B: i32>(x: V) -> V {
    vsriq_n_u8::<B>(vshlq_n_u8::<A>(x), x)
}

/// Rotate each byte left by its own count in `l` (0 to 7).
#[inline(always)]
unsafe fn rotv(x: V, l: [i8; 16]) -> V {
    let l = vld1q_s8(l.as_ptr());
    vorrq_u8(vshlq_u8(x, l), vshlq_u8(x, vsubq_s8(l, vdupq_n_s8(8))))
}

/// Lane `LA` of `x` in lane 0, lane `LB` of `y` in lane 1.
#[inline(always)]
unsafe fn pr<const LA: i32, const LB: i32>(x: V, y: V) -> V {
    let (x, y) = (vreinterpretq_u64_u8(x), vreinterpretq_u64_u8(y));
    let z = vcopyq_laneq_u64::<0, LA>(x, x);
    vreinterpretq_u8_u64(vcopyq_laneq_u64::<1, LB>(z, y))
}

/// Lane `SL` of `t` in lane `TL`, the other lane zero.
#[inline(always)]
unsafe fn put<const TL: i32, const SL: i32>(t: V) -> V {
    vreinterpretq_u8_u64(vcopyq_laneq_u64::<TL, SL>(vdupq_n_u64(0), vreinterpretq_u64_u8(t)))
}

include!(concat!(env!("OUT_DIR"), "/ph256_neon_rounds.rs"));

pub fn permute(s: &mut State) {
    unsafe {
        let mut v: [V; 8] = core::array::from_fn(|j| vreinterpretq_u8_u64(vld1q_u64(s[2 * j..].as_ptr())));
        for q in 0..ROUNDS / 4 {
            nround_c0(&mut v, &RC[4 * q]);
            nround_c1(&mut v, &RC[4 * q + 1]);
            nround_c2(&mut v, &RC[4 * q + 2]);
            nround_c3(&mut v, &RC[4 * q + 3]);
        }
        for j in 0..8 {
            vst1q_u64(s[2 * j..].as_mut_ptr(), vreinterpretq_u64_u8(v[j]));
        }
    }
    let _ = ROWS;
}

/// Two independent permutations interleaved (diagnosis only: shows how
/// much of a round's time is waiting on its own dependency chain).
pub fn permute2(s: &mut State, t: &mut State) {
    unsafe {
        let mut v: [V; 8] = core::array::from_fn(|j| vreinterpretq_u8_u64(vld1q_u64(s[2 * j..].as_ptr())));
        let mut w: [V; 8] = core::array::from_fn(|j| vreinterpretq_u8_u64(vld1q_u64(t[2 * j..].as_ptr())));
        for q in 0..ROUNDS / 4 {
            nround_c0(&mut v, &RC[4 * q]);
            nround_c0(&mut w, &RC[4 * q]);
            nround_c1(&mut v, &RC[4 * q + 1]);
            nround_c1(&mut w, &RC[4 * q + 1]);
            nround_c2(&mut v, &RC[4 * q + 2]);
            nround_c2(&mut w, &RC[4 * q + 2]);
            nround_c3(&mut v, &RC[4 * q + 3]);
            nround_c3(&mut w, &RC[4 * q + 3]);
        }
        for j in 0..8 {
            vst1q_u64(s[2 * j..].as_mut_ptr(), vreinterpretq_u64_u8(v[j]));
            vst1q_u64(t[2 * j..].as_mut_ptr(), vreinterpretq_u64_u8(w[j]));
        }
    }
}
