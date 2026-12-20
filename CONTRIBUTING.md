# Contributing

Thanks for looking. Small, focused changes are the easiest to review.

**Good first contributions**

- A new example under `examples/` that proves something real and generic: a backoff ladder, a pagination bound, a
  state machine guard, a budget calculation. Include `REQUIREMENTS.md`, a locked `goproof.spec.json`, and a plain
  Go test.
- A report of a wrong verdict: something proved that should not be, or rejected that should prove. Please include
  the smallest package that shows it. These are the most valuable reports of all.
- Clearer docs or error messages.

**Before you open a pull request**

For the all-Go port, run the native and solver suites without installing a
historical toolchain:

```sh
CGO_ENABLED=0 go test ./cmd/goproof-native ./internal/...
(cd solver && CGO_ENABLED=0 go test ./...)
go vet ./...
```

The old `cmd/goproof` integration tests intentionally require the archived
JVM toolchain. They are not native onboarding or a fallback. See the [native
preview guide](docs/NATIVE.md) and its CI workflow.

**Ground rules**

- GoProof must fail closed. Any change that could make something report `proved` without every required condition being discharged
  needs a test that shows it cannot.
- Every result must stay honest about its [boundaries](docs/NATIVE.md#contract-and-proof-boundary).
- New upstream artifacts must be pinned by sha256 and their licenses reviewed ([docs/UPDATING.md](docs/UPDATING.md)).
  Do not commit third-party binaries to this repository.

By contributing you agree that your contribution is licensed under the [Apache License 2.0](LICENSE).
