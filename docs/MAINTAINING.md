# Maintaining GoProof

> This is the archived v0.1.0 JVM build and release checklist, not current
> release guidance. The [all-Go preview](NATIVE.md) has its own Go-only gates.

## Principles

- **Fail closed.** Nothing is `proved` unless Gobra reported zero errors for the obligation's own staged package
  *and* its statistics show the target body was verified. Audit findings, refusals, timeouts and load deferrals are
  never cached and never count as success.
- **Real tests.** The suite runs the pinned toolchain. Tests fail, rather than skip, when it is missing.
- **Pinned upstreams.** Every downloaded byte is checked against a sha256 compiled into the binary.

## Test suite

`go test ./...` runs 16 tests in `cmd/goproof`. On an Apple-silicon laptop under other load, v0.1.0 took about
5 minutes with `-parallel 2`. The tests cover:

- proof plus cache reuse, and re-proving only the edited obligation;
- a wrong ranking candidate being rejected while its caller still proves modularly;
- a missing obligation, an obligation excluded by build tags, spec and requirements drift, unregistered contracts;
- a call into unspecified code failing closed;
- a deadline producing `timeout`, never cached; load backpressure producing `deferred`;
- line-preserving staging;
- the named-integer guard: exact rewrites, untouched controls, refusals, 12 deliberately unguarded operations all
  caught, the broken/fixed timeout, cache-schema isolation, and unchecked passes never reused.

## Releasing

1. `gofmt -l .`, `go vet ./...` and `go test ./...` against a fresh `goproof setup -home DIR`.
2. Run `scripts/sample-outputs.sh OUTDIR` and refresh `docs/OUTPUTS.md` and `docs/assets/timeout.{cast,svg}` from it
   (`scripts/cast2svg.py`). Never edit recorded output by hand.
3. Tag `vX.Y.Z`. Build release binaries with
   `CGO_ENABLED=0 go build -trimpath -ldflags "-s -w -X main.version=vX.Y.Z" ./cmd/goproof` for each platform in
   `toolchain.go`, and publish them with `SHA256SUMS`.
4. On a clean machine or account: `go install github.com/darrenoakey/goproof/cmd/goproof@vX.Y.Z && goproof setup`,
   then `examples/timeout/run.sh`.
5. Mark platforms you did not exercise as "pinned, not verified" in `toolchain.go` and the README.
