//! Known-answer test for the candidate (hillclimb/candidate.txt): the same
//! vectors as the appendix of draft-steele-pherohash-analysis.md. Regenerate
//! with `cargo run --release --example candidate`.
use pherohash::eco::Design;

fn run(mut s: [u64; 8], rounds: usize) -> [u64; 8] {
    let d = Design::decode(include_str!("../../hillclimb/candidate.txt").trim()).unwrap();
    d.check().unwrap();
    for r in 0..rounds {
        d.round(&mut s, r);
    }
    s
}

#[test]
fn candidate_vectors() {
    let zero = [0u64; 8];
    let count: [u64; 8] = core::array::from_fn(|i| 0x0123456789abcdefu64.wrapping_mul(i as u64 + 1));
    assert_eq!(run(zero, 1), [0x4ecb7fe8b2ef83af, 0x49b181f76eb4a323, 0x0c4692d42d32ce17, 0xb2960c9fcdedc3f1, 0x6a6ab8a2e7846412, 0x4b4186de6ce9cdf1, 0x33d6d0771ce8e6d1, 0xf7a0f4500cf070dd]);
    assert_eq!(run(zero, 2), [0x55006ede5e961f22, 0xe0517e6ad7400c11, 0xdb9a3e85d6e459b6, 0x2dc611e037c507f1, 0x00c14d051ce29c3c, 0x173a5d8a5b01930e, 0x3d55dba4d147c437, 0xe5b80b838611e0c2]);
    assert_eq!(run(zero, 24), [0x3f120a2bf980fe88, 0x62e2486231bebc31, 0xd06d564d2536a820, 0xbdde1b2875632a19, 0xdd0e15f74cf5884f, 0x417eadafead8896c, 0xceba641bbad961c1, 0xf683f59d323ea7d9]);
    assert_eq!(run(zero, 112), [0x1818353536560740, 0x29628bf65ca464b6, 0xe7a6d0c8b26f37f1, 0x91aff8bd4fc1a3ff, 0xea7aa664fccd112d, 0xd11a24b4d8fb2229, 0x2db62d4c32625953, 0xb493528a9e02c9cf]);
    assert_eq!(run(count, 1), [0x9e93480c55d837a4, 0xb51e8a3da908734d, 0xaeed35df10162139, 0xf3fc95bf5e11c079, 0x3bfbbf6b741805c1, 0xb5763b8b25ae18e9, 0x85318d0c46465fdc, 0x85b35052dde26efb]);
    assert_eq!(run(count, 2), [0x1915849bddb8cd09, 0x8e78d57d541b2691, 0xd885af2926e98ba5, 0x4f746667049c220f, 0x2847751d01d2037c, 0x97146d7fba1afe14, 0x0c249cd97203dba8, 0xa162eaac969fc54d]);
    assert_eq!(run(count, 24), [0x7037d8f523afb4e5, 0x1b7d3852f06ba6db, 0x4d00c05dd04b1654, 0x8ec6cc811d1d41e6, 0x9d28f9674953b532, 0xa18846993e95b6d6, 0x9e85cdd7ca5b2a86, 0x53b4b86b4bf38fb6]);
    assert_eq!(run(count, 112), [0xacb5f797168f705b, 0xb7bfc9ee8014712a, 0xb9ed395af240bc59, 0xabbc334ceedc2534, 0x1bfbc4d415f5bd05, 0x91d119fbe3b67b34, 0xe5de45a800c9ca25, 0x24455bed65511054]);
}
