#!/bin/sh
# Compare the Rust and Lean PH-256 differential encoders, and optionally
# regenerate the bounded two-round model certificates and check LRAT.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root="$here/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd "$here" && lake build -q gencnf256)
gen="$here/.lake/build/bin/gencnf256"
rustc --edition=2024 -O "$root/bench/src/bin/trail.rs" -o "$tmp/trail"
for start in 0 1 2 3; do
  for n in 1 2 3; do
    for w in 1 17; do
      "$gen" "$n" "$w" "$start" > "$tmp/lean.cnf"
      ECO_START=$start "$tmp/trail" cnf "$root/designs/ph-256.txt" "$n" "$w" > "$tmp/rust.cnf"
      cmp "$tmp/lean.cnf" "$tmp/rust.cnf"
    done
  done
done
echo "24 PH-256 Rust/Lean CNFs match byte for byte"
if [ "${1:-}" = "--certify" ]; then
  cadical=${CADICAL:-$(ls "$HOME"/.elan/toolchains/*/bin/cadical 2>/dev/null | head -1)}
  cadical=${cadical:-cadical}
  while IFS='	' read -r n w start sha; do
    [ "$n" = rounds ] && continue
    stem="$tmp/cert"
    "$gen" "$n" "$w" "$start" > "$stem.cnf"
    ECO_START=$start "$tmp/trail" cnf "$root/designs/ph-256.txt" "$n" "$w" > "$tmp/rust.cnf"
    cmp "$stem.cnf" "$tmp/rust.cnf"
    got=$(shasum -a 256 "$stem.cnf" | cut -d' ' -f1)
    [ "$got" = "$sha" ]
    rc=0
    (ulimit -f "${PROOF_BLOCK_LIMIT:-1048576}"; "$cadical" -q -t "${TIME_LIMIT:-90}" --lrat=true --binary=false "$stem.cnf" "$stem.lrat" >/dev/null) || rc=$?
    if [ "$rc" != 20 ]; then
      echo "FAIL: solver did not establish UNSAT for n=$n w=$w start=$start (exit $rc)" >&2
      exit 1
    fi
    "$gen" --check "$n" "$w" "$start" "$stem"
    rm -f "$stem.lrat"
  done < "$root/designs/ph-256-certs.tsv"
fi
