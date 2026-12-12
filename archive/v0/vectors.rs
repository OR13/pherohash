//! Known-answer tests. The same values appear in the draft's appendix and in
//! `lean/PheroHash/Vectors.lean`; all three must agree.

use pherohash::*;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn xof_hex(msg: &[u8], len: usize) -> String {
    let mut out = vec![0u8; len];
    xof(msg, &mut out);
    hex(&out)
}

#[test]
fn permutation_of_zero() {
    let mut s: State = [0; ROWS];
    permute(&mut s);
    assert_eq!(
        s,
        [
            0xfbe6547747d1542b,
            0x8065f6c0e3fab986,
            0x01ae8805461d965f,
            0x79faa7152d3c5f7b,
            0xdfd07d4350c5606a,
            0xeeaa3788b164065e,
            0xd973ce2b691da115,
            0x3326e51f2708471a,
        ]
    );
}

#[test]
fn xof_known_answers() {
    let seq: Vec<u8> = (0..=255u8).collect();
    assert_eq!(
        xof_hex(b"", 64),
        "81e8aef6b44a1fab39cbb4423b4fa4690bb1e06e64e658ddf2b2e3bd0388e7da\
         57db5b5db2ba094ac39bb8c9a48b2c3cd853211f207a3c047d498df0fa70ab80"
    );
    assert_eq!(
        xof_hex(b"abc", 32),
        "4e3f594b12102c9120aba9fca52cc4c0ba3cbf8b979f6799fd0023be58cbdcca"
    );
    assert_eq!(
        xof_hex(&seq[..31], 32),
        "f9464b718a613cca46a8eb3ff8c9f20f3884f5099002376b33891963397a837d"
    );
    assert_eq!(
        xof_hex(&seq[..32], 32),
        "042fdab28e90e310484da17acb753b747ec80a5efdddd4a417a8468fcc89cfb6"
    );
    assert_eq!(
        xof_hex(&seq, 32),
        "a6c70ad35f8b5ecfe5fbc59c034a72b0903af387427b79371914fc164009220a"
    );
}
