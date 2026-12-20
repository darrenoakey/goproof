#!/usr/bin/env bash
# Prove the same timeout contract against two implementations.
#   broken/  the natural one-liner: rejected (integer overflow)
#   fixed/   saturates at the largest representable second: proved
# Needs `goproof` on PATH and `goproof setup` done once.
set -uo pipefail
cd "$(dirname "$0")"
command -v goproof >/dev/null || { echo "goproof is not on PATH (see the README quickstart)" >&2; exit 2; }

echo "\$ goproof check -dir broken"
goproof check -dir broken
broken=$?
echo
echo "\$ goproof check -dir fixed"
goproof check -dir fixed
fixed=$?
echo
if [ "$broken" -eq 1 ] && [ "$fixed" -eq 0 ]; then
  echo "as expected: broken/ rejected, fixed/ proved"
  exit 0
fi
echo "unexpected: broken exit $broken (want 1), fixed exit $fixed (want 0)" >&2
exit 1
