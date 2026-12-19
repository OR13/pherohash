//! `pherohash [-l BYTES] [FILE...]`: print PheroHash output in hex (32 bytes by default).
//! Reads standard input when no file is given.

use std::io::Read;
use std::{env, fs, io, process};

fn digest<R: Read>(mut r: R, len: usize) -> io::Result<String> {
    let mut h = pherohash::Hasher::new();
    let mut buf = [0u8; 8192];
    loop {
        let n = r.read(&mut buf)?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    let mut out = vec![0u8; len];
    h.finalize_xof().read(&mut out);
    Ok(out.iter().map(|b| format!("{b:02x}")).collect())
}

fn main() {
    let mut args = env::args().skip(1).peekable();
    let mut len = 32;
    let mut files = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "-l" => {
                len = args.next().and_then(|v| v.parse().ok()).unwrap_or_else(|| {
                    eprintln!("-l needs a byte count");
                    process::exit(2)
                })
            }
            "-h" | "--help" => {
                println!("usage: pherohash [-l BYTES] [FILE...]");
                return;
            }
            _ => files.push(a),
        }
    }
    let result = if files.is_empty() {
        digest(io::stdin().lock(), len).map(|d| println!("{d}  -"))
    } else {
        files
            .iter()
            .try_for_each(|f| digest(fs::File::open(f)?, len).map(|d| println!("{d}  {f}")))
    };
    if let Err(e) = result {
        eprintln!("pherohash: {e}");
        process::exit(1);
    }
}
