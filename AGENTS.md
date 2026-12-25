# GoProof development

Keep the supported verifier and solver entirely in Go. Do not introduce Java,
cgo or a foreign verifier or solver as a dependency or fallback. Historical
qualification data can be used as a reference, not as a required build step.
The `solver/` module is versioned with `solver/` tag prefixes and must be tested
with `GOWORK=off CGO_ENABLED=0` both there and from an independent module.
Never count unsupported constructs, inconsistent preconditions or solver
timeouts as native proofs.

Run native checks with `CGO_ENABLED=0 GOWORK=off go test ./...`.
See `docs/NATIVE.md` for the current proof boundary.
