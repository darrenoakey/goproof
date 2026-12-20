# How GoProof works

> This describes the historical JVM-backed v0.1.0 implementation. See the
> [native preview architecture and limits](NATIVE.md) for the all-Go port.

GoProof is a single Go program that wraps three upstream tools it installs and pins:
[Gobra](https://github.com/viperproject/gobra) (the Go verifier from the Viper project at ETH Zurich),
a Java 21 runtime (Eclipse Temurin) to run it, and the [Z3](https://github.com/Z3Prover/z3) SMT solver.
GoProof adds the parts a team needs to use Gobra on existing code:

- **Exact file selection.** It proves the files `go build` would compile for the stated target.
- **Locked specs.** Contracts and requirements are pinned by hash, so they change only through review.
- **Modular staging.** Each obligation is proved separately against the contracts of the functions it calls.
- **Named-integer overflow checking.** This fills a gap in Gobra's own overflow checks.
- **Per-obligation caching, bounded resources and plain reports.**

## 1. Build and proof are separate

`goproof gate` runs your normal build and the proof side by side. A proof result never changes whether the build
passes or fails, and `-mode report` lets the proof inform without blocking anything.

```mermaid
flowchart TB
  accTitle: Build and proof run side by side
  accDescr: goproof gate starts go build and the proof concurrently. A failed build always fails the gate. The proof result fails the gate only in enforce mode; in report mode it is recorded without failing.
  S["goproof gate -dir PKG"] --> B["go build<br/>(unchanged, same GOOS/GOARCH/tags)"]
  S --> P["proof of PKG's obligations"]
  B -->|fails| X["exit 1<br/>(proof mode never softens a build failure)"]
  B -->|ok| J{"join"}
  P --> J
  J -->|"-mode enforce and not all proved"| X2["exit 1"]
  J -->|"-mode report, or all proved"| OK["exit 0<br/>report written either way"]
```

## 2. From one Go function to one Gobra input

```mermaid
flowchart LR
  accTitle: How one obligation becomes a Gobra input
  accDescr: go list selects the package files. The audit compares markers and contracts with the locked spec. For each obligation a staged copy keeps the target body, keeps only contracts for other listed functions, removes unlisted functions and rewrites named-integer arithmetic. The staged copy is type-checked again, hashed into a cache key, and verified by Gobra, Viper and Z3.
  A["go list<br/>-tags, GOOS, GOARCH"] --> B["parse + go/types"]
  B --> C["audit<br/>markers ↔ spec<br/>contract hashes"]
  C --> D["stage obligation X"]
  subgraph staged ["staged package for X (line numbers preserved)"]
    D1["X: body kept"]
    D2["other listed funcs:<br/>contract only"]
    D3["unlisted funcs:<br/>removed"]
    D4["d * 2 on time.Duration<br/>→ time.Duration(int64(d) * int64(2))"]
  end
  D --> staged
  staged --> E["re-type-check + re-scan<br/>(fail closed)"]
  E --> F["cache key = sha256(toolchain, target,<br/>flags, staged bytes)"]
  F --> G["Gobra → Viper → Silicon → Z3"]
```

Three choices keep this sound and predictable:

- **Unlisted functions are removed, not trusted.** If proved code calls a helper with no contract, the proof fails;
  it never quietly assumes the helper behaves.
- **Proofs are modular.** Obligation X sees the *contracts* of the other listed functions, not their bodies. Editing
  one function's body re-proves only that function. Editing a contract re-proves everything that depends on it.
- **Line numbers are preserved.** Removed text is replaced by the same number of newlines, so every message points
  at your source.

## 3. Failure and cache paths

```mermaid
flowchart TB
  accTitle: Failure and cache paths
  accDescr: Audit findings stop before proving. Refused constructs stop before proving. A cache hit is reused only when the exact key was proved before. Cache misses run in a bounded JVM; proved results are cached, while not-proved, timeout, deferred and error results are never cached.
  A["check"] --> B{"audit findings?"}
  B -->|yes| F1["audit-failed, exit 1<br/>nothing proved, nothing cached"]
  B -->|no| C{"construct supported?"}
  C -->|no| F2["error: refused with reason<br/>never cached"]
  C -->|yes| D{"key in cache<br/>as proved?"}
  D -->|yes| H["proved (cache=hit)<br/>prover not started"]
  D -->|no| L{"load over<br/>-max-load-per-cpu?"}
  L -->|yes| F3["deferred, never cached"]
  L -->|no| G["Gobra in a bounded JVM<br/>nice, -Xmx, package timeout,<br/>hard deadline kills the process group"]
  G -->|0 errors and the stats<br/>show the body verified| P["proved → written to cache"]
  G -->|error at line| N["not-proved, never cached"]
  G -->|deadline| T["timeout, never cached"]
```

A cache entry is reused only when everything the verdict depends on is byte-identical:

- the cache schema
- the toolchain identity (gobra.jar sha256 and the exact `java -version` and `z3 --version` output)
- semantic flags (overflow checking, the named-integer policy)
- the target (GOOS, GOARCH, sorted build tags, CGO_ENABLED)
- the package name and obligation ID
- the staged files

Only `proved` results are stored.

## Repository layout

| Path | What it is |
|---|---|
| `cmd/goproof/main.go` | command line, report, `check` / `gate` / `lock` |
| `cmd/goproof/source.go` | `go list` selection, parsing, contract extraction |
| `cmd/goproof/spec.go` | `goproof.spec.json`, audit, lock |
| `cmd/goproof/prove.go` | staging, cache keys, running Gobra, parsing verdicts |
| `cmd/goproof/namedint.go` | named-integer overflow guard |
| `cmd/goproof/toolchain.go` | pinned upstream artifacts, verified setup, uninstall |
| `cmd/goproof/commands.go` | `setup`, `doctor`, `version`, `uninstall`; embedded doctor samples |
| `cmd/goproof/testdata/` | fixtures for the test suite |
| `examples/` | the public examples shown in the README and [OUTPUTS.md](OUTPUTS.md) |
| `scripts/` | recording and sample-output scripts |
