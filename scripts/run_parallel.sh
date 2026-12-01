#!/bin/sh
# Run the enumerator for N pulleys in parallel slices and merge the results.
# Usage: scripts/run_parallel.sh N g|p [jobs]
# Writes data/gen<N>.txt or data/pra<N>.txt in the same format as a single run.
set -e
N=$1; MODE=$2; JOBS=${3:-8}
cd "$(dirname "$0")/.."
TMP=$(mktemp -d)
for F in $(seq 0 "$N"); do
  for B in $(seq 0 $((2 * F + 2))); do echo "$F $B"; done
done | xargs -P "$JOBS" -L 1 sh -c './enumerator/pulley '"$N $MODE"' v $0 $1 > '"$TMP"'/slice_$0_$1.txt'
PREFIX=gen; [ "$MODE" = p ] && PREFIX=pra
python3 scripts/merge_slices.py "$N" "$MODE" "$TMP" > "data/$PREFIX$N.txt"
rm -rf "$TMP"
head -1 "data/$PREFIX$N.txt"
