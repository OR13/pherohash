#!/usr/bin/env python3
"""Conformance test of the verified word model and generated Rust scalar
rounds. All vectors are synthetic, reproducible and compare full states."""
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    rng = random.Random(0x5048323536)
    vectors = []
    full = (1 << 64) - 1
    # Check every prefix, and therefore every round constant and phase.
    for n in range(1, 45):
        vectors.extend([(n, [0]*16), (n, [full]*16),
                        (n, [rng.getrandbits(64) for _ in range(16)])])
    # Single-bit basis for every row/cell; four drift phases.
    for k in range(1024):
        s = [0]*16
        s[k//64] = 1 << (k % 64)
        vectors.append((1 + k % 4, s))
    for _ in range(64):
        vectors.append((44, [rng.getrandbits(64) for _ in range(16)]))
    def compare(vectors, mode):
        with tempfile.TemporaryDirectory(prefix="ph-wordmodel-") as d:
            src = Path(d)/"vectors.txt"
            src.write_text("".join(" ".join(map(str, [n,*s])) + "\n" for n,s in vectors))
            lean = subprocess.check_output([ROOT/"lean/.lake/build/bin/wordmodel256", *mode, src], timeout=120)
            rust = subprocess.check_output([ROOT/"bench/target/release/wordmodel256", *mode, src], timeout=30)
            assert len(lean.splitlines()) == len(vectors) == len(rust.splitlines())
            for i, (a,b) in enumerate(zip(lean.splitlines(),rust.splitlines())):
                assert a == b, f"mismatch at fixture {i}, mode {mode}"
    compare(vectors, [])
    print(f"Lean word model and generated Rust scalar: all {len(vectors)} full states match")
    xof = []
    for mlen in [0,1,7,8,63,64,65,127,128,129,511,512,513]:
        m = [rng.randrange(256) for _ in range(mlen)]
        for n in [0,1,32,63,64,65,128,129]:
            xof.append((n,m))
    compare(xof, ["--xof"])
    print(f"All {len(xof)} XOF fixtures match, including five Rust streaming chunk sizes")


if __name__ == "__main__":
    main()
