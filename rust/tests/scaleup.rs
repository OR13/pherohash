//! The 512-bit scale-up design (`designs/scaleup-8x8.txt`): it parses, is
//! invertible by construction, and its round function is pinned by a
//! known-answer value, so the design the stored certificates are about
//! cannot change unnoticed. It is not a hash and has no round count.
use pherohash::eco::Design;

#[test]
fn scaleup_design_is_pinned() {
    let d = Design::decode(include_str!("../../designs/scaleup-8x8.txt").trim()).unwrap();
    d.check().unwrap();
    assert_eq!((d.geo.name().as_str(), d.period()), ("8x8", 8));
    let mut s = [0u64; 8];
    for r in 0..24 {
        d.round(&mut s, r);
    }
    assert_eq!(
        s,
        [
            0x3f120a2bf980fe88, 0x62e2486231bebc31, 0xd06d564d2536a820, 0xbdde1b2875632a19,
            0xdd0e15f74cf5884f, 0x417eadafead8896c, 0xceba641bbad961c1, 0xf683f59d323ea7d9
        ]
    );
}
