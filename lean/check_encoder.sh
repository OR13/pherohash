#!/bin/sh
# Check that the Lean encoder (PheroHash/Encoder.lean, `gencnf`) writes the
# CNFs the certificates are about: for every line of
# designs/ph-32-certs.tsv, the SHA-256 of `gencnf ROUNDS KIND W START` must
# begin with the recorded cnf_sha16. If the Rust tool is built
# (rust/target/release/examples/eco), its `cnf` output is also compared
# byte for byte.
#
#   lean/check_encoder.sh [CERTS_TSV]
set -eu
here=$(cd "$(dirname "$0")" && pwd)
certs=${1:-$here/../designs/ph-32-certs.tsv}
(cd "$here" && lake build -q gencnf)
gencnf="$here/.lake/build/bin/gencnf"
eco="$here/../rust/target/release/examples/eco"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bad=0 total=0
while IFS='	' read -r dsha kind n w s csha rest; do
  [ "$dsha" = design_sha16 ] && continue
  total=$((total + 1))
  "$gencnf" "$n" "$kind" "$w" "$s" > "$tmp/lean.cnf"
  got=$(shasum -a 256 "$tmp/lean.cnf" | cut -c1-16)
  verdict=match
  [ "$got" = "$csha" ] || verdict=MISMATCH
  if [ -x "$eco" ]; then
    ECO_START=$s "$eco" cnf "$n" "$kind" "$w" > "$tmp/rust.cnf"
    if cmp -s "$tmp/lean.cnf" "$tmp/rust.cnf"; then verdict="$verdict, same bytes as Rust"; else verdict="MISMATCH with Rust"; fi
  fi
  case $verdict in *MISMATCH*) bad=$((bad + 1)) ;; esac
  printf '%s %s rounds w=%s start %s: lean %s recorded %s: %s\n' "$kind" "$n" "$w" "$s" "$got" "$csha" "$verdict"
done < "$certs"
echo "$((total - bad)) of $total match"
[ "$bad" = 0 ] && [ "$total" -gt 0 ]
