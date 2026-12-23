#!/bin/sh
# Exercise the exact full-state projection query on the known one-round
# five-state witness and the same pinned inputs at two rounds.
# This is a regression, not an unpinned full-round proof.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd "$here" && lake build -q genprojection256)
gen="$here/.lake/build/bin/genprojection256"
cadical=${CADICAL:-$(ls "$HOME"/.elan/toolchains/*/bin/cadical 2>/dev/null | head -1)}
cadical=${cadical:-cadical}
"$gen" --example 0 1 > "$tmp/one.cnf"
rc=0
"$cadical" -q -t "${TIME_LIMIT:-20}" "$tmp/one.cnf" > "$tmp/one.log" || rc=$?
[ "$rc" = 10 ]
python3 "$here/../tools/check_projection_model.py" "$tmp/one.cnf" "$tmp/one.log" "$tmp/one.states"

"$gen" --example 0 2 > "$tmp/two.cnf"
rc=0
(ulimit -f 1048576; "$cadical" -q -t "${TIME_LIMIT:-20}" --lrat=true --binary=false "$tmp/two.cnf" "$tmp/two.lrat" >/dev/null) || rc=$?
[ "$rc" = 20 ]
"$gen" --check --example 0 2 "$tmp/two"
echo "The same pinned inputs at two rounds cannot satisfy the generated query."
