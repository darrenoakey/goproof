# GoProof

GoProof verifies ordinary Go functions against Gobra-style contracts. The
current release is a Go-only **prerelease** that checks a restricted, loop-free
scalar subset. It does not have full Gobra parity, and code it does not support
is refused, never reported as a proof.

## Install the Go-only verifier

```sh
go install github.com/darrenoakey/goproof/cmd/goproof-native@v0.2.0-alpha.2
```

You need Go 1.23 or newer on `PATH`. No Java, cgo or external solver is used.
`@latest` also selects this prerelease today; keep the explicit pin for
reproducible installs. The older `v0.1.x` versions, including the JVM-backed
prototype, are [retracted](docs/UPDATING.md).

## Try it

The same contract proves the correct timeout conversion and finds the overflow
in the broken one:

```sh
git clone --depth 1 --branch v0.2.0-alpha.2 https://github.com/darrenoakey/goproof
cd goproof
goproof-native -dir examples/timeout/fixed    # proved, exit 0
goproof-native -dir examples/timeout/broken   # counterexample, exit 1
```

```text
  counterexample TIMEOUT Timeout timeout.go:18:32: integer overflow: mul
    seconds = 9223372027631403771
```

The reported `seconds` value may differ. Exit 2 means unsupported, unknown or
an error. It is never a proof.

[Install and PATH help](docs/INSTALL.md) · [All examples](docs/NATIVE.md) ·
[Proof boundaries](docs/NATIVE.md#contract-and-proof-boundary) ·
[Pinned Gobra compatibility](docs/native-parity.md)

## Standalone solver module

```sh
go get github.com/darrenoakey/goproof/solver@v0.1.0-alpha.1
```

The solver is a separate Go module with its own version, also a prerelease. It
provides CNF SAT and a finite bit-vector fragment, with explicit SAT, UNSAT and
UNKNOWN outcomes. It is not a complete SMT solver. See
[solver/README.md](solver/README.md).

## Scope

The example suite checks signed and unsigned arithmetic, overflow, and
scalar contracts with preconditions and postconditions. General heap
permissions, modular calls, loops, quantifiers, full slice ranking and
full GoProof wrapper compatibility are not supported by this release.
Unknown, timeout and unsupported results never count as proofs.

The JVM-backed command is not built from this checkout and is not a fallback.
Old source and evidence remain in Git history.

## Companion project: UIProof

[UIProof](https://github.com/darrenoakey/uiproof) checks Given/When/Then statements
about UI behaviour across bounded event orders. Its native pure-Go checker
executes selected committed JavaScript under a checked document model, without
Node.js, Playwright or a browser. The separate Go transition demonstration
uses pinned GoProof rules. UIProof is public under MIT; start with the
[native Details dialog quickstart](https://github.com/darrenoakey/uiproof#quickstart-prove-a-real-details-dialog-with-the-native-checker)
or read the [companion overview](docs/uiproof.md).

[Contributing](CONTRIBUTING.md) · [Module version policy](docs/UPDATING.md) ·
[License](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
