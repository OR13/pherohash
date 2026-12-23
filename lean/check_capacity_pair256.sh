#!/bin/sh
# Validate unanchored arbitrary-pair restricted capacity queries and a
# verified finite cross-slice fingerprint check. No unrestricted claim.
set -eu
full=${1:-}
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd "$here" && lake build -q gencapacitypair256 checkcapacityunion)
(cd "$here/../bench" && cargo build --release --quiet --bin capacity256)
gen="$here/.lake/build/bin/gencapacitypair256"
batch="$here/.lake/build/bin/checkcapacityunion"
reference="$here/../bench/target/release/capacity256"
cadical=${CADICAL:-$(ls "$HOME"/.elan/toolchains/*/bin/cadical 2>/dev/null | head -1)}
cadical=${cadical:-cadical}
for mode in original cut folded; do
  flag=
  if [ "$mode" = cut ]; then flag=--cut; fi
  if [ "$mode" = folded ]; then flag=--folded; fi
  "$gen" $flag 384 448 384 448 1 > "$tmp/pair.cnf"
  rc=0
  "$cadical" -q -t 20 "$tmp/pair.cnf" > "$tmp/pair.log" || rc=$?
  [ "$rc" = 10 ]
  python3 "$here/../tools/check_capacity_model.py" --pair 384 448 384 448 "$tmp/pair.cnf" "$tmp/pair.log" "$tmp/one.states"
  "$reference" --verify-pair 1 "$tmp/one.states"
  # Two-round eight-bit slice, full-round cross-slice one-bit
  # separation, with and without the lossless last-tail reduction.
  for args in "384 392 384 392 2" "384 385 385 386 44"; do
    set -- $args
    "$gen" $flag "$@" > "$tmp/pair.cnf"
    rc=0
    (ulimit -f 262144; "$cadical" -q -t 20 --lrat=true --binary=false "$tmp/pair.cnf" "$tmp/pair.lrat" >/dev/null) || rc=$?
    [ "$rc" = 20 ]
    "$gen" --check $flag "$@" "$tmp/pair"
    rm -f "$tmp/pair.lrat"
  done
done
"$reference" --verify-pair 1 "$here/../designs/ph-256-capacity-pair-one-round-witness.txt"
for args in "8 1 0 384" "8 2 2 384" "8 44 0 384 392" "16 44 0 384 400"; do
  set -- $args
  a=0; b=0
  "$batch" "$@" > "$tmp/a" || a=$?
  "$reference" --union "$@" > "$tmp/b" || b=$?
  [ "$a" = "$b" ]
  case "$2" in 1) [ "$a" = 1 ];; *) [ "$a" = 0 ];; esac
  diff "$tmp/a" "$tmp/b"
  cat "$tmp/a"
done
if [ "$full" = "--full-slices" ]; then
  set -- 16 44 0
  lo=0
  while [ "$lo" -lt 512 ]; do
    set -- "$@" "$lo"
    lo=$((lo+16))
  done
  "$batch" "$@" > "$tmp/a"
  "$reference" --union "$@" > "$tmp/b"
  diff "$tmp/a" "$tmp/b"
  cat "$tmp/a"
fi
