#!/bin/sh
# Every single-bit neighbor on the 64-dimensional row-6 plane after
# two rounds, plus a restricted full-round differential check.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd "$here" && lake build -q gencapacitydiff256)
(cd "$here/../bench" && cargo build --release --quiet --bin capacity256)
gen="$here/.lake/build/bin/gencapacitydiff256"
reference="$here/../bench/target/release/capacity256"
cadical=${CADICAL:-$(ls "$HOME"/.elan/toolchains/*/bin/cadical 2>/dev/null | head -1)}
cadical=${cadical:-cadical}
"$gen" 384 448 384 1 > "$tmp/diff.cnf"
rc=0
"$cadical" -q -t 10 "$tmp/diff.cnf" > "$tmp/diff.log" || rc=$?
[ "$rc" = 10 ]
python3 "$here/../tools/check_capacity_model.py" --flip 384 448 384 "$tmp/diff.cnf" "$tmp/diff.log" "$tmp/diff.states"
"$reference" --verify-pair 1 "$tmp/diff.states"
bit=384
while [ "$bit" -lt 448 ]; do
  "$gen" 384 448 "$bit" 2 > "$tmp/diff.cnf"
  rc=0
  (ulimit -f 32768; "$cadical" -q -t 10 --lrat=true --binary=false "$tmp/diff.cnf" "$tmp/diff.lrat" >/dev/null) || rc=$?
  [ "$rc" = 20 ]
  "$gen" --check 384 448 "$bit" 2 "$tmp/diff" >/dev/null
  rm -f "$tmp/diff.lrat"
  bit=$((bit+1))
done
echo "All 64 row-6 direction certificates checked (all 64 input bits free)."
"$gen" 384 386 384 44 > "$tmp/diff.cnf"
rc=0
(ulimit -f 262144; "$cadical" -q -t 20 --lrat=true --binary=false "$tmp/diff.cnf" "$tmp/diff.lrat" >/dev/null) || rc=$?
[ "$rc" = 20 ]
"$gen" --check 384 386 384 44 "$tmp/diff"
