#!/bin/sh
# Reproduce and check the SAT bounds of a design, one certificate per start
# round of its period.
#
#   lean/certify.sh ROUNDS diff|lin W DESIGN_FILE OUT_DIR [START...]
#
# For each start round (default: all of 0..period-1, i.e. every round the
# hash can begin a trail on), `eco cert` writes OUT_DIR/<k><n>-w<W>-s<S>.cnf
# ("some trail weighs at most W-1 bits") and CaDiCaL's LRAT proof, then
# `checkcert` (Lean's verified checker, PheroHash.Certs.check_sound) checks
# it. One TSV line per start goes to OUT_DIR/manifest.tsv:
#   design_sha kind rounds w start cnf_sha256 lrat_bytes solve_s check_s verdict
# The proof is deleted after a successful check (it is GBs and can be
# regenerated); the CNF is kept. Set KEEP_LRAT=1 to keep proofs.
set -eu
n=$1 kind=$2 w=$3 design_file=$4 out=$5
shift 5
here=$(cd "$(dirname "$0")" && pwd)
design=$(cat "$design_file")
dsha=$(printf %s "$design" | shasum -a 256 | cut -c1-16)
mkdir -p "$out"
(cd "$here/../rust" && cargo build -q --release --example eco)
(cd "$here" && lake build -q checkcert)
eco="$here/../rust/target/release/examples/eco"
checkcert="$here/.lake/build/bin/checkcert"
period=$("$eco" period "$design")
starts=${*:-$(seq 0 $((period - 1)))}
k=$(printf %s "$kind" | cut -c1)
for s in $starts; do
  stem="$out/$k$n-w$w-s$s"
  t0=$(date +%s)
  if ECO_START=$s "$eco" cert "$n" "$kind" "$w" "$stem" "$design" | grep -q "UNSAT, proof written"; then
    t1=$(date +%s)
    bytes=$(wc -c < "$stem.lrat" | tr -d ' ')
    if "$checkcert" "$stem" | grep -q "UNSAT proof checked"; then verdict=checked; else verdict=REJECTED; fi
    t2=$(date +%s)
    [ "$verdict" = checked ] && [ "${KEEP_LRAT:-0}" != 1 ] && rm -f "$stem.lrat"
  else
    t1=$(date +%s) t2=$t1 bytes=0 verdict=not-unsat
  fi
  csha=$(shasum -a 256 "$stem.cnf" | cut -c1-16)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$dsha" "$kind" "$n" "$w" "$s" "$csha" "$bytes" $((t1 - t0)) $((t2 - t1)) "$verdict" | tee -a "$out/manifest.tsv"
done
