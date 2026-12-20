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

```sh
go run ./cmd/goproof setup          # once; installs the pinned toolchain
gofmt -l . && go vet ./...
go test ./...                       # real proofs; takes several minutes
```

The tests use the real Gobra toolchain and fail if it is not installed. Please don't add mocks or skips.
`GOPROOF_TEST_HOME=DIR` points the tests at a toolchain installed with `-home DIR`.

**Ground rules**

- GoProof must fail closed. Any change that could make something report `proved` without Gobra having proved it
  needs a test that shows it cannot.
- Every result must stay honest about its [boundaries](docs/SOUNDNESS.md).
- New upstream artifacts must be pinned by sha256 and their licenses reviewed ([docs/UPDATING.md](docs/UPDATING.md)).
  Do not commit third-party binaries to this repository.

By contributing you agree that your contribution is licensed under the [Apache License 2.0](LICENSE).
