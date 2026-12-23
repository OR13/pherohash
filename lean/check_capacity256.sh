#!/bin/sh
# Exact anchored capacity-query regression. Neither a restricted
# UNSAT certificate nor a bounded batch is a full security proof.
set -eu
full=${1:-}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd "$here" && lake build -q gencapacity256 checkcapacitybatch)
(cd "$here/../bench" && cargo build --release --quiet --bin capacity256)
gen="$here/.lake/build/bin/gencapacity256"
batch="$here/.lake/build/bin/checkcapacitybatch"
reference="$here/../bench/target/release/capacity256"
cadical=${CADICAL:-$(ls "$HOME"/.elan/toolchains/*/bin/cadical 2>/dev/null | head -1)}
cadical=${cadical:-cadical}
"$gen" 384 448 1 > "$tmp/one.cnf"
rc=0
"$cadical" -q -t 20 "$tmp/one.cnf" > "$tmp/one.log" || rc=$?
[ "$rc" = 10 ]
python3 "$here/../tools/check_capacity_model.py" 384 448 "$tmp/one.cnf" "$tmp/one.log" "$tmp/one.state"
"$reference" --verify 1 "$tmp/one.state"
# Two rounds: all 64 free bits of row 6, anchored at the zero input.
# Full 44 rounds: one free bit, an independent exact SAT/certificate check.
for args in "384 448 2" "384 385 44"; do
  set -- $args
  "$gen" "$@" > "$tmp/cap.cnf"
  rc=0
  (ulimit -f 262144; "$cadical" -q -t 20 --lrat=true --binary=false "$tmp/cap.cnf" "$tmp/cap.lrat" >/dev/null) || rc=$?
  [ "$rc" = 20 ]
  "$gen" --check "$@" "$tmp/cap"
  rm -f "$tmp/cap.lrat"
done
# A verified bit-sliced evaluation, checked independently by the
# scalar Rust implementation on identical lane sets.
for args in "384 8 1" "384 8 2" "384 8 44" "384 16 44"; do
  set -- $args
  a=0; b=0
  "$batch" "$@" > "$tmp/a" || a=$?
  "$reference" --batch "$@" > "$tmp/b" || b=$?
  [ "$a" = "$b" ]
  case "$3" in 1) [ "$a" = 1 ];; *) [ "$a" = 0 ];; esac
  diff "$tmp/a" "$tmp/b"
  cat "$tmp/a"
done
if [ "$full" = "--full-slices" ]; then
  lo=0
  while [ "$lo" -lt 512 ]; do
    "$batch" "$lo" 16 44 > "$tmp/a"
    "$reference" --batch "$lo" 16 44 > "$tmp/b"
    diff "$tmp/a" "$tmp/b"
    echo "slice $lo: $(cat "$tmp/a")"
    lo=$((lo+16))
  done
fi
