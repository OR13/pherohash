#!/bin/sh
# Exercise the exact full-state projection query on the known one-round
# five-state witness and the same pinned inputs at two rounds.
# This is a regression, not top-level semantic coverage or full-round proof.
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
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
assignment = {}
for line in (p / 'one.log').open():
    if line.startswith('v '):
        for raw in line.split()[1:]:
            lit = int(raw)
            if lit:
                assert abs(lit) not in assignment or assignment[abs(lit)] == (lit > 0)
                assignment[abs(lit)] = lit > 0
with (p / 'one.cnf').open() as f:
    _, _, n, c = next(f).split()
    n, c = int(n), int(c)
    assert len(assignment) == n
    assert set(assignment) == set(range(1, n + 1))
    count = 0
    for line in f:
        lits = list(map(int, line.split()))
        assert lits[-1] == 0
        assert any(assignment[abs(x)] == (x > 0) for x in lits[:-1]), count
        count += 1
    assert count == c
print(f"Known five-state witness: complete assignment satisfies all {c} clauses ({n} variables).")
PY

"$gen" --example 0 2 > "$tmp/two.cnf"
rc=0
(ulimit -f 1048576; "$cadical" -q -t "${TIME_LIMIT:-20}" --lrat=true --binary=false "$tmp/two.cnf" "$tmp/two.lrat" >/dev/null) || rc=$?
[ "$rc" = 20 ]
"$gen" --check --example 0 2 "$tmp/two"
echo "The same pinned inputs at two rounds cannot satisfy the generated query."
