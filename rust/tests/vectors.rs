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
            0x4176a9e898d15b21,
            0x51a201da83ee2f34,
            0x21e7404f579e4562,
            0x729164ea6d2ef41b,
            0xcaafdfbff42f8374,
            0x9036b09bb923333f,
            0xd2d2b2f0d5536dfd,
            0x34a1ce2c55b0a86e,
        ]
    );
}

#[test]
fn xof_known_answers() {
    let seq: Vec<u8> = (0..=255u8).collect();
    assert_eq!(
        xof_hex(b"", 64),
        "40ac22747fddbf64c1147096ee344cfa8b7dd86ab6181066e62aef18d149d612\
         dc166c8d8f2ecae5414c316cd775499bdcc309c40eca0f88b8dc660f34249cc2"
    );
    assert_eq!(
        xof_hex(b"abc", 32),
        "57f5756e36ba5cec5d08d265a186eca7219b3394c1e0af7396e45f62e4233ccd"
    );
    assert_eq!(
        xof_hex(&seq[..31], 32),
        "b331d087017ba4521a59e0ba63dd32496aaa905536e6a33bd9c71620c0776b2e"
    );
    assert_eq!(
        xof_hex(&seq[..32], 32),
        "d94f72052004ab04f0dfbada6e01d8a03eb613c9c43eb53dbdac17933485875f"
    );
    assert_eq!(
        xof_hex(&seq, 32),
        "5eede91aff68ffb59ba17a206459ee5c947d5ed3a893928e097cb16280371833"
    );
}
