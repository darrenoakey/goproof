#!/usr/bin/env bash
# Prove the same timeout contract against two implementations.
#   broken/  the natural one-liner: rejected (integer overflow)
#   fixed/   saturates at the largest representable second: proved
# Needs `goproof setup` done once. Uses `goproof` from PATH, or else from the
# directory `go install` writes to (GOBIN, or the first GOPATH entry + /bin).
set -uo pipefail
cd "$(dirname "$0")"
if ! command -v goproof >/dev/null; then
  bin="$(go env GOBIN 2>/dev/null)"
  bin="${bin:-$(go env GOPATH 2>/dev/null | cut -d: -f1)/bin}"
  [ -x "$bin/goproof" ] || { echo "goproof not found on PATH or in $bin (see the README quickstart)" >&2; exit 2; }
  PATH="$bin:$PATH"
fi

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
