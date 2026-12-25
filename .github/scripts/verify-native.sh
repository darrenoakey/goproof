#!/usr/bin/env bash
set -eu
goversion=$(go env GOVERSION)
printf 'Verifying with %s\n' "$goversion"
case "${1:?expected Go lane}:$goversion" in
  1.23.x:go1.23.*|stable:go[0-9]*) ;;
  *) echo "Unexpected Go version: $goversion" >&2; exit 1 ;;
esac
if [[ "$1" == stable && "$goversion" == go1.23.* ]]; then
  echo "Stable lane did not switch Go versions" >&2; exit 1
fi
scratch=$(mktemp -d)
trap '/bin/rm -rf "$scratch"' EXIT
mkdir "$scratch/build"
go mod verify
test -z "$(gofmt -l cmd internal examples/native-ranking)"
go vet ./...
go build -o "$scratch/build/" ./cmd/...
go test -count=1 ./cmd/goproof-native ./internal/...
(cd examples/native-ranking && go test -count=1 ./...)
mkdir "$scratch/bin"
ln -s "$(go env GOROOT)/bin/go" "$scratch/bin/go"
go build -o "$scratch/goproof-native" ./cmd/goproof-native
export PATH="$scratch/bin"
"$scratch/goproof-native" -dir examples/timeout/fixed
code=0
"$scratch/goproof-native" -dir examples/timeout/broken || code=$?
test "$code" -eq 1
"$scratch/goproof-native" -dir examples/native-ranking
code=0
"$scratch/goproof-native" -dir examples/ranking || code=$?
test "$code" -eq 2
