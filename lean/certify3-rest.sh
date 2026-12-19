#!/bin/sh
# Finish the candidate's 3-round differential certificates (>= 31) at start
# rounds 1-7. Safe to start while lean/certify3.sh is still running: it waits
# until no certify3.sh is running, then runs certify3.sh for every start round
# that has no fully checked row in hillclimb/certs3.tsv. Start round 0 was
# checked on 2026-12-17 (lean/certs/8x8-3r-check.log, JOURNAL.md).
#   caffeinate -i nohup lean/certify3-rest.sh > lean/certs/certify3-rest.out 2>&1 &
set -eu
here=$(cd "$(dirname "$0")" && pwd)
log="$here/../hillclimb/certs3.tsv"
while pgrep -f 'certify3\.sh' > /dev/null; do
  echo "$(date): waiting for the running certify3.sh"
  sleep 300
done
todo=""
for s in 1 2 3 4 5 6 7; do
  if ! awk -F'\t' -v s="$s" 'NR > 1 && $5 == s && $9 ~ /^[0-9]+ cubes kept, 0 without a checked proof$/ { f = 1 } END { exit !f }' "$log"; then
    todo="$todo $s"
  fi
done
echo "$(date): start rounds to certify:${todo:- none}"
[ -n "$todo" ] && "$here/certify3.sh" $todo
echo "$(date): done"
tail -n +2 "$log"
