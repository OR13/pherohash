//! Test vectors for a pheromone design (default: hillclimb/candidate.txt):
//! the state after 1, 2, 24 and 112 rounds, from the all-zero state and from
//! a counting state. `--rc` also prints the round constants.
//!   cargo run --release --example candidate [-- DESIGN_FILE] [--rc]
use pherohash::eco::Design;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let file = args.iter().find(|a| !a.starts_with("--")).cloned().unwrap_or("../hillclimb/candidate.txt".into());
    let text = std::fs::read_to_string(&file).expect("read design file");
    let d = Design::decode(text.trim()).expect("parse design");
    d.check().expect("design is invertible");
    if args.iter().any(|a| a == "--rc") {
        for (r, row) in pherohash::RC.iter().enumerate() {
            for (i, w) in row.iter().enumerate() {
                println!("rc {r} {i} {w:016x}");
            }
        }
    }
    let zero = [0u64; 8];
    let count: [u64; 8] = core::array::from_fn(|i| 0x0123456789abcdefu64.wrapping_mul(i as u64 + 1));
    for (name, start) in [("zero", zero), ("count", count)] {
        let mut s = start;
        for r in 0..112 {
            d.round(&mut s, r);
            if [1, 2, 24, 112].contains(&(r + 1)) {
                let words: Vec<String> = s.iter().map(|w| format!("{w:016x}")).collect();
                println!("{name} {} {}", r + 1, words.join(" "));
            }
        }
    }
}
