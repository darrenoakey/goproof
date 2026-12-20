# GoProof development

The JVM `v0.1.0` snapshot is historical and must not be used as a fallback
for the all-Go verifier. The `solver/` module is versioned with `solver/`
tag prefixes and must be tested with `GOWORK=off CGO_ENABLED=0` both there
and from an independent module. At the same version the historical command
may still exist as archival source; don't use it to certify native results.
Never count an unsupported construct, an inconsistent precondition, or a
solver timeout as a native proof.

Run native checks with `CGO_ENABLED=0 GOWORK=off go test ./cmd/goproof-native ./internal/...`.
The historical `cmd/goproof` integration suite requires the old JVM toolchain;
it is not a native verification gate. See `docs/NATIVE.md` for exact scope.

For staged work that imports a not-yet-released solver package,
`scripts/check-native-development.sh` uses a temporary `-modfile` to select
the local submodule and verifies both modules. `--strict` reports every
pinned fixture and propagates the acceptance verdict (nonzero while incomplete).
Do not commit a `replace` directive or change published version pins until
that independent solver increment passes its release gate.
