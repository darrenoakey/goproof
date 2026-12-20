#!/usr/bin/env bash
# Regenerate every sample output in docs/OUTPUTS.md and the terminal recording,
# from real runs. Needs goproof on PATH and `goproof setup` done once.
# usage: scripts/sample-outputs.sh OUTDIR
set -uo pipefail
out=${1:?usage: scripts/sample-outputs.sh OUTDIR}
root="$(cd "$(dirname "$0")/.." && pwd)"
mkdir -p "$out"
cd "$root/examples"

run() { # name dir...
  local name=$1; shift
  local t0 t1 code
  t0=$(date +%s)
  { echo "\$ goproof $*"; goproof "$@"; } > "$out/$name.txt" 2>&1
  code=$?
  t1=$(date +%s)
  echo "(exit $code, wall $((t1 - t0))s)" >> "$out/$name.txt"
  echo "$name: exit $code ($((t1 - t0))s)"
}

goproof version > "$out/version.txt"
run wrong        check -dir samples/wrong
run missing      check -dir samples/missing
run trusted      check -dir samples/trusted
run unsupported  check -dir samples/unsupported
run ranking      check -dir ranking
python3 "$root/scripts/record.py" "$out/timeout.cast" 100 30 \
  "GoProof: the same contract rejects the broken timeout and proves the fixed one" \
  -- bash timeout/run.sh
