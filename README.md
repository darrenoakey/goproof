# GoProof

GoProof verifies ordinary Go functions against Gobra-style contracts. The
current all-Go release checks a restricted, loop-free scalar subset. It does
not yet support the full Gobra language or proof semantics.

## Install the Go-only verifier

```sh
go install github.com/darrenoakey/goproof/cmd/goproof-native@v0.2.0-alpha.1
```

**Use the explicit pin, not `@latest`.** Go module version selection can still
choose the withdrawn JVM-backed prototype, which does not contain the native
command. The verifier needs Go 1.23 or newer on `PATH` but does not
run Java, cgo, or an external solver.

[Install and PATH help](docs/INSTALL.md) · [Run the examples](docs/NATIVE.md) ·
[Proof boundaries](docs/NATIVE.md#contract-and-proof-boundary) ·
[Pinned Gobra compatibility](docs/native-parity.md)

## Standalone solver module

```sh
go get github.com/darrenoakey/goproof/solver@v0.1.0-alpha.1
```

The independently importable solver is also a preview. It provides CNF SAT
and a finite bit-vector fragment, with explicit SAT, UNSAT and UNKNOWN
outcomes. It is not a complete SMT solver. See [solver/README.md](solver/README.md).

## Scope

The example suite checks signed and unsigned arithmetic, overflow, and
scalar contracts with preconditions and postconditions. General heap
permissions, modular calls, loops, quantifiers, full slice ranking and
full GoProof wrapper compatibility are not supported by this release.
Unknown, timeout and unsupported results never count as proofs.

The JVM-backed command is not built from this checkout and is not a fallback.
Old source and evidence remain in Git history. The module-version warning
above still applies to unpinned installs.

[Contributing](CONTRIBUTING.md) · [Module version policy](docs/UPDATING.md) ·
[License](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
