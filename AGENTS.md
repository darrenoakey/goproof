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

Never run a long `go build` + `goproof-parity` replay chain in the foreground
of an agent turn. Each native fixture replay is fast, but a sequence of
edit/build/replay cycles is not. Start the build and both replays detached
(`nohup ... &` with the status written to a file) and check the status file
in a later turn; do not hold the turn on it.

Never run `goproof-native check` against more than one spec module inside a
turn's foreground for long; each check is fast, but a `lock`+`check` cycle
across several modules plus a build is not. Build once, then run checks
detached with a status file (`nohup ... &`) and read the status in a later
turn. A turn that holds on a build/check chain is killed at the 10-minute wall.
