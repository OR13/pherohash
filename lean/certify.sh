#!/bin/sh
# Reproduce and check the SAT bounds of PH-32.unconfirmed, one certificate
# per start round of its period.
#
#   lean/certify.sh ROUNDS diff|lin W DESIGN_FILE OUT_DIR [START...]
#
# For each start round (default: all of 0..3, i.e. every round the hash can
# begin a trail on), `gencnf` (the Lean encoder, PheroHash/Encoder.lean)
# writes OUT_DIR/<k><n>-w<W>-s<S>.cnf ("some trail weighs at most W-1
# bits"), CaDiCaL writes its LRAT proof, and `checkcert --gen` checks the
# proof against the formula Lean defines for these parameters
# (PheroHash.Encoder.check_sound); it also rejects the certificate if the
# CNF file is not the one Lean generates. One TSV line per start goes to
# OUT_DIR/manifest.tsv:
#   design_sha kind rounds w start cnf_sha256 lrat_bytes solve_s check_s verdict
# The proof is deleted after a successful check (it is GBs and can be
# regenerated); the CNF is kept. Set KEEP_LRAT=1 to keep proofs.
#
# The Lean encoder reads the design from PheroHash/Spec.lean, which
# tools/gen.py writes from designs/ph-32.txt (`tools/gen.py --check`
# compares them); DESIGN_FILE is used for the design_sha column only.
#
# ENCODER=rust gives the earlier behaviour: the Rust tool (`eco cert`)
# writes the CNF from DESIGN_FILE and the proof, and `checkcert` checks
# only that this file is unsatisfiable.
set -eu
n=$1 kind=$2 w=$3 design_file=$4 out=$5
shift 5
here=$(cd "$(dirname "$0")" && pwd)
design=$(cat "$design_file")
dsha=$(printf %s "$design" | shasum -a 256 | cut -c1-16)
encoder=${ENCODER:-lean}
mkdir -p "$out"
checkcert="$here/.lake/build/bin/checkcert"
if [ "$encoder" = rust ]; then
  (cd "$here/../rust" && cargo build -q --release --example eco)
  (cd "$here" && lake build -q checkcert)
  eco="$here/../rust/target/release/examples/eco"
  period=$("$eco" period "$design")
else
  (cd "$here" && lake build -q checkcert gencnf)
  gencnf="$here/.lake/build/bin/gencnf"
  period=4
  cadical=${CADICAL:-$(ls "$HOME"/.elan/toolchains/*/bin/cadical 2>/dev/null | head -1)}
  cadical=${cadical:-cadical}
fi
starts=${*:-$(seq 0 $((period - 1)))}
k=$(printf %s "$kind" | cut -c1)
for s in $starts; do
  stem="$out/$k$n-w$w-s$s"
  t0=$(date +%s)
  if [ "$encoder" = rust ]; then
    if ECO_START=$s "$eco" cert "$n" "$kind" "$w" "$stem" "$design" | grep -q "UNSAT, proof written"; then unsat=1; else unsat=0; fi
  else
    "$gencnf" "$n" "$kind" "$w" "$s" > "$stem.cnf"
    rc=0
    "$cadical" -q --lrat=true --binary=false "$stem.cnf" "$stem.lrat" > /dev/null || rc=$?
    if [ "$rc" = 20 ]; then unsat=1; else unsat=0; fi
  fi
  if [ "$unsat" = 1 ]; then
    t1=$(date +%s)
    bytes=$(wc -c < "$stem.lrat" | tr -d ' ')
    if [ "$encoder" = rust ]; then
      if "$checkcert" "$stem" | grep -q "UNSAT proof checked"; then verdict=checked; else verdict=REJECTED; fi
    else
      if "$checkcert" --gen "$n" "$kind" "$w" "$s" "$stem" | grep -q "UNSAT proof checked against the Lean-generated CNF"; then verdict=checked; else verdict=REJECTED; fi
    fi
    t2=$(date +%s)
    [ "$verdict" = checked ] && [ "${KEEP_LRAT:-0}" != 1 ] && rm -f "$stem.lrat"
  else
    t1=$(date +%s) t2=$t1 bytes=0 verdict=not-unsat
  fi
  csha=$(shasum -a 256 "$stem.cnf" | cut -c1-16)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$dsha" "$kind" "$n" "$w" "$s" "$csha" "$bytes" $((t1 - t0)) $((t2 - t1)) "$verdict" | tee -a "$out/manifest.tsv"
done
