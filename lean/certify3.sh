#!/bin/sh
# 3-round differential >= 31 for the 512-bit scale-up design
# (designs/scaleup-8x8.txt), one start round at a time:
# solve every cube (eco cubes), check in Lean (checkcubes), log, delete proofs.
#   lean/certify3.sh START...   (needs up to ~170 GB free per start)
set -eu
here=$(cd "$(dirname "$0")" && pwd)
design_file="$here/../designs/scaleup-8x8.txt"
design=$(cat "$design_file")
dsha=$(printf %s "$design" | shasum -a 256 | cut -c1-16)
(cd "$here/../rust" && cargo build -q --release --example eco)
(cd "$here" && lake build -q checkcubes)
for s in "$@"; do
  dir="$here/certs/cubes3-s$s"
  rm -rf "$dir"
  t0=$(date +%s)
  ECO_KNOWN=2,16 ECO_JOBS=6 ECO_START=$s "$here/../rust/target/release/examples/eco" cubes 3 diff 31 "$dir" "$design" > "$dir.solve.log" 2>&1 || true
  t1=$(date +%s)
  out=$("$here/.lake/build/bin/checkcubes" 3 31 16 "$dir" 2>&1 | tail -1) || out="check failed"
  t2=$(date +%s)
  printf '%s\tdiff\t3\t31\t%s\t%s\t%s\t%s\t%s\n' "$dsha" "$s" "$(tail -1 "$dir.solve.log" | tr '\t' ' ')" "$((t1-t0))" "$((t2-t1))" "$out" >> "$here/../designs/scaleup-8x8-certs3.tsv"
  rm -rf "$dir"
done
