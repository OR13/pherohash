#!/usr/bin/env python3
"""Bounded, reproducible two-bit direction certificate sweep.

Enumerate each unordered mask exactly once; require solver UNSAT and
Lean checker success for every direction. Optional range permits resuming
a bounded split sweep; no skipped mask is reported as checked.
"""
import argparse
import itertools
import os
from pathlib import Path
import resource
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
GEN = ROOT / "lean/.lake/build/bin/gencapacitydiff256"
PAIRS = list(itertools.combinations(range(384, 448), 2))
LIMIT = 16 * 1024 * 1024


def limit_file():
    resource.setrlimit(resource.RLIMIT_FSIZE, (LIMIT, LIMIT))


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--start", type=int, default=0)
    args.add_argument("--end", type=int, default=len(PAIRS))
    args.add_argument("--seconds", type=int, default=600)
    options = args.parse_args()
    assert 0 <= options.start < options.end <= len(PAIRS)
    assert 0 < options.seconds <= 900
    cadical = os.environ.get("CADICAL") or next(
        iter(sorted(Path.home().glob(".elan/toolchains/*/bin/cadical"))), "cadical")
    start = time.monotonic()
    max_bytes = 0
    with tempfile.TemporaryDirectory(prefix="ph-packing-") as d:
        stem = Path(d) / "diff"
        cnf, cert, log = [stem.with_suffix(s) for s in (".cnf", ".lrat", ".log")]
        for k in range(options.start, options.end):
            if time.monotonic() - start >= options.seconds:
                raise SystemExit(f"Wall bound reached: checked [{options.start},{k}); resume at {k}")
            a, b = PAIRS[k]
            query = ["384", "448", f"{a},{b}", "2"]
            with cnf.open("wb") as out:
                subprocess.run([GEN, *query], stdout=out, check=True, timeout=5,
                               preexec_fn=limit_file)
            with log.open("wb") as out:
                result = subprocess.run(
                    [cadical, "-q", "-t", "4", "--lrat=true", "--binary=false", cnf, cert],
                    stdout=out, timeout=6, preexec_fn=limit_file)
            if result.returncode == 10:
                states = stem.with_suffix(".states")
                subprocess.run(["python3", ROOT / "tools/check_capacity_model.py",
                                "--flip", "384", "448", f"{a},{b}", cnf, log, states],
                               check=True, timeout=5)
                subprocess.run([ROOT / "bench/target/release/capacity256",
                                "--verify-pair", "2", states], check=True, timeout=10)
                print(states.read_text())
                raise SystemExit(f"Independently verified SAT direction: {a},{b}")
            if result.returncode != 20:
                raise SystemExit(f"Inconclusive solver result {result.returncode}: {a},{b}")
            subprocess.run([GEN, "--check", *query, stem], check=True, timeout=5,
                           stdout=subprocess.DEVNULL, preexec_fn=limit_file)
            max_bytes = max(max_bytes, cert.stat().st_size)
            cert.unlink()
            if (k + 1) % 128 == 0:
                print(f"Checked [{options.start},{k+1}); largest proof {max_bytes} bytes", flush=True)
    print(f"Checked [{options.start},{options.end}): {options.end-options.start} exact two-bit "
          f"LRAT certificates; max {max_bytes} bytes; {time.monotonic()-start:.1f}s")


if __name__ == "__main__":
    main()
