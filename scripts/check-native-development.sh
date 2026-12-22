#!/bin/sh
# Optional developer gate for an unreleased native/solver pair. Neither the
# native binary nor the published Go modules require a shell at runtime.
set -eu
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/goproof-dev.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT HUP INT TERM
cd "$root"
export GOWORK=off CGO_ENABLED=0
cp go.mod "$tmp/native.mod"
cp go.sum "$tmp/native.sum"
go mod edit -modfile "$tmp/native.mod" -replace "github.com/darrenoakey/goproof/solver=$root/solver"

(cd solver && go mod verify && go vet -p 1 ./... && go test -p 1 -count=1 ./...)
go vet -modfile "$tmp/native.mod" -p 1 ./...
go test -modfile "$tmp/native.mod" -p 1 -count=1 ./cmd/goproof-native ./cmd/goproof-parity ./internal/...
go build -modfile "$tmp/native.mod" -p 1 -o "$tmp/goproof-native" ./cmd/goproof-native
go build -modfile "$tmp/native.mod" -p 1 -o "$tmp/goproof-parity" ./cmd/goproof-parity
mkdir "$tmp/empty-bin"
PATH="$tmp/empty-bin" "$tmp/goproof-native" doctor
PATH="$tmp/empty-bin" "$tmp/goproof-native" version

# Preserve the strict tool's nonzero status. A green unit gate is not full
# parity. A caller collecting the fixture report must see the real verdict.
case "${1-}" in
    '') ;;
    --strict) PATH="$tmp/empty-bin" "$tmp/goproof-parity" -fixtures docs/parity-fixtures -json ;;
    --expanded) PATH="$tmp/empty-bin" "$tmp/goproof-parity" -expanded -json ;;
    --arrays) PATH="$tmp/empty-bin" "$tmp/goproof-parity" -arrays -json ;;
    *) printf 'usage: %s [--strict|--expanded|--arrays]\n' "$0" >&2; exit 2 ;;
esac
