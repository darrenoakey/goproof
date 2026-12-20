# GoProof

## Install the all-Go preview

```sh
go install github.com/darrenoakey/goproof/cmd/goproof-native@v0.2.0-alpha.1
```

**Use that exact version, not `@latest`.** The root module's `@latest`
resolves to [v0.1.0](https://github.com/darrenoakey/goproof/releases/tag/v0.1.0),
the superseded JVM-backed prototype. It does not contain `goproof-native`.

The preview needs Go 1.23 or newer on `PATH` and does not run Java, cgo, or
an external solver. It checks a restricted scalar subset of Gobra contracts;
it is not a drop-in replacement or a production release.

[Run the native examples](docs/NATIVE.md) · [Install and PATH help](docs/INSTALL.md) ·
[Compatibility inventory](docs/native-parity.md) · [Standalone solver](solver/README.md)

---

## Historical JVM-backed v0.1.0 reference

Everything below this heading describes the historical JVM-backed prototype
and is retained only to reproduce its original results. Do not use it as
native onboarding or copy its workflow into a new project.

<p align="center">
  <img src="docs/assets/hero.jpg" width="100%" alt="A faceted glass prism on a dark navy field: scattered light strokes enter from the left and leave as one straight, steady beam.">
</p>

<p align="center">
  <b>Historical prototype: Go verification with Gobra v26.09.</b><br>
  Write a contract as a comment on an ordinary Go function. GoProof checks it against <i>every</i> input with the
  <a href="https://github.com/viperproject/gobra">Gobra</a> verifier, using a pinned and checksum-verified toolchain it installs for you.
</p>

<p align="center">
  <a href="#historical-quickstart">Historical quickstart</a> ·
  <a href="#the-timeout-example">Example</a> ·
  <a href="docs/OUTPUTS.md">Sample outputs</a> ·
  <a href="docs/HOW-IT-WORKS.md">How it works</a> ·
  <a href="docs/SOUNDNESS.md">What a proof means</a> ·
  <a href="https://github.com/darrenoakey/goproof/issues/new/choose">Feedback</a>
</p>

GoProof does not prove "all of Go". Proofs can replace unit cases that check the same property under the same
assumptions; they don't replace integration tests or checks outside the formal model. You pick a few functions that matter,
such as timeouts, retry and backoff arithmetic, budgets, ranking or state transitions. You state what must always be
true of them, and GoProof either proves it for all inputs or shows where the code can break it.

## The timeout example

A service takes a timeout in seconds from its callers, and any positive number is allowed. Here is the
natural one-liner, with its contract written as `// @` comments:

```go
// goproof:obligation TIMEOUT
// @ requires seconds > 0
// @ ensures d > 0
// @ ensures seconds <= MaxSeconds ==> d == time.Duration(seconds) * time.Second
// @ ensures seconds > MaxSeconds ==> d == MaxSeconds * time.Second
func Timeout(seconds int64) (d time.Duration) {
	return time.Duration(seconds) * time.Second
}
```

It compiles, and `Timeout(30)` passes its unit test. It is still wrong: `Timeout(18446744074)` wraps around to
**290 ms**. One script checks the same contract against this version and a fixed one:

```console
$ examples/timeout/run.sh
$ goproof check -dir broken
goproof timeout darwin/arm64 tags="" precision=changed mode=enforce
  not-proved TIMEOUT        Timeout      cache=off    28.9s verification: contract not established (investigate; not by itself a bug)
      timeout.go:18:9: Expression may cause integer overflow. | Expression time.Duration(int64(time.Duration(seconds)) * int64(time.Second)) might cause integer overflow.
  verdict=not-proved audit=0.63s prove=28.9s total=30.6s hits=0 misses=1

$ goproof check -dir fixed
goproof timeout darwin/arm64 tags="" precision=changed mode=enforce
  proved     TIMEOUT        Timeout      cache=off    22.7s 
  verdict=proved audit=0.10s prove=22.7s total=23.3s hits=0 misses=1

as expected: broken/ rejected, fixed/ proved
```

<sub>Exact output of one recorded run (<a href="docs/assets/timeout.cast">asciicast</a>, <a href="docs/assets/timeout.svg">image</a>): <code>bash timeout/run.sh</code> from <code>examples/</code>, 54.1 s wall in total, exit 0, on an Apple-silicon laptop that was busy with other work at the time. Your timings will differ; most of each proof is JVM start-up and solver time.</sub>

The fix saturates at the largest whole second a `time.Duration` can hold
([`examples/timeout/fixed`](examples/timeout/fixed/timeout.go)).

**Why not just run Gobra?** Gobra's `--overflow` mode does not check arithmetic on named integer types such as
`time.Duration`. Given only the contract `ensures d > 0`, stock Gobra v26.09 *accepts* the broken one-liner,
because the product of two positive numbers is positive in unbounded arithmetic. GoProof rewrites every such
operation so Gobra checks it, and refuses any shape it cannot rewrite faithfully. With the same `d > 0` contract
it rejects the one-liner
([soundness notes](docs/SOUNDNESS.md#named-integer-types)).

## Historical quickstart

**You need** Go 1.23 or newer and a Mac with Apple silicon. v0.1.0 was verified end to end on macOS 27.3 with Go 1.27.5;
the upstream Z3 build it downloads requires macOS 15 or newer (see [platforms](#supported-platforms)). You do not need Java, Gobra or Z3: setup fetches pinned builds of all three.

```sh
go install github.com/darrenoakey/goproof/cmd/goproof@v0.1.0 && goproof setup
```

If your shell says `goproof: command not found`, the directory `go install` writes to is not on your `PATH`.
That is common, and `go` itself can still be on `PATH`. Run GoProof by its full path instead (this works for the
default location and for a custom `GOBIN`):

```sh
GOPROOF="$(go env GOBIN)"; GOPROOF="${GOPROOF:-$(go env GOPATH | cut -d: -f1)/bin}/goproof"
"$GOPROOF" setup
```

To make plain `goproof` work, add that directory to `PATH` in your shell profile, for example
`export PATH="$PATH:$(go env GOPATH)/bin"`.

`goproof setup` downloads Gobra v26.09, Eclipse Temurin Java 21 and Z3 4.16.0 from their official releases into
your user cache directory (about 190 MB to download and 360 MB on disk, once). It verifies every sha256 against the pins compiled into GoProof,
then runs `goproof doctor`. Doctor proves a built-in correct sample and checks that a built-in wrong one is rejected. This is the doctor output from a clean install of v0.1.0 (fresh `HOME` and `GOPATH`, macOS on Apple silicon; the whole `go install … && goproof setup` took 120 s):

```text
goproof doctor (v0.1.0, darwin/arm64)
ok   toolchain gobra-v26.09_jre-21.0.13.1_2_z3-4.16.0 verified (gobra.jar sha256 3a073bf03a03…)
ok   fixed  sample: proved as expected (19.1s)
ok   broken sample: not-proved as expected (34.4s)
       timeout.go:18:9: Expression may cause integer overflow. | Expression time.Duration(int64(time.Duration(seconds)) * int64(time.Second)) might cause integer overflow.
doctor: all checks passed in 54.2s
```

Then run the example yourself:

```sh
git clone https://github.com/darrenoakey/goproof && cd goproof
examples/timeout/run.sh
```

## Prove your own function

1. **Write the requirement down first** (for example in `REQUIREMENTS.md`), before you look at the code.
2. **Add the contract** as `// @` lines above the function, plus a `goproof:obligation ID` marker.
3. **List it** in `goproof.spec.json` next to the package:
   ```json
   { "package": "timeout", "requirements": "REQUIREMENTS.md",
     "obligations": [ { "id": "TIMEOUT", "func": "Timeout", "requirement": "T1 T2 T3" } ],
     "assumptions": [] }
   ```
4. **Lock it:** `goproof lock -dir ./timeout`. This pins the contract and requirement text by hash. If either
   changes later, the check fails until someone reviews it and locks again.
5. **Prove it:** `goproof check -dir ./timeout`. Exit 0 means every obligation was proved.
   `goproof gate` runs `go build` alongside the proof.

[docs/WRITING-SPECS.md](docs/WRITING-SPECS.md) covers the contract language, loops and invariants, helpers,
trusted assumptions and caching.

## What you get when it does not prove

Each of these is a real run, with full output in [docs/OUTPUTS.md](docs/OUTPUTS.md):

| Situation | What GoProof reports | Exit |
|---|---|---|
| Wrong implementation ([`samples/wrong`](examples/samples/wrong)) | `not-proved` with the exact postcondition and line | 1 |
| Function lost its obligation marker ([`samples/missing`](examples/samples/missing)) | `missing-obligation` before any prover runs | 1 |
| Proof relies on a trusted contract ([`samples/trusted`](examples/samples/trusted)) | `proved`, plus an `ASSUMED` line naming the trust | 0 |
| Construct GoProof cannot handle ([`samples/unsupported`](examples/samples/unsupported)) | refused with the reason; never silently skipped | 2 |
| Ranking with full permutation + top-k proof ([`ranking`](examples/ranking)) | `proved` | 0 |

A failed proof does not by itself mean the code has a bug. It means the contract was not established, perhaps
because a loop invariant is missing. GoProof says so in every report.

## How it works

```mermaid
flowchart LR
  accTitle: GoProof check flow
  accDescr: Source files selected by go list are audited against the locked spec, each obligation is staged and keyed, cache hits are reused, misses are proved by Gobra, and go build runs alongside.
  A["Go package<br/>+ // @ contracts"] --> B["go list<br/>exact GOOS/GOARCH/tags"]
  B --> C["Audit vs locked<br/>goproof.spec.json"]
  C -->|finding| F["audit-failed<br/>(no prover run)"]
  C --> D["Stage one package<br/>per obligation"]
  D --> E{"cache key<br/>seen & proved?"}
  E -->|hit| P["proved (cached)"]
  E -->|miss| G["Gobra → Viper → Z3<br/>bounded JVM"]
  G --> P2["proved"]
  G --> N["not-proved / timeout"]
  A -.-> H["go build<br/>(gate, concurrent)"]
```

More diagrams are in [docs/HOW-IT-WORKS.md](docs/HOW-IT-WORKS.md): the build/proof split, how one obligation
becomes a Gobra input, and the failure and cache paths.

## Supported platforms

| Platform | Status in v0.1.0 | Upstream binaries need |
|---|---|---|
| macOS, Apple silicon (`darwin/arm64`) | **Supported:** clean install, setup, doctor, examples and the full test suite verified on macOS 27.3 with Go 1.27.5 (not run on macOS 15–26) | macOS 15+ |
| macOS, Intel (`darwin/amd64`) | Pinned, not verified for this release | macOS 15+ |
| Linux x86_64 (`linux/amd64`) | Pinned, not verified for this release | glibc 2.39+ |
| Linux arm64 (`linux/arm64`) | Pinned, not verified for this release | glibc 2.38+ |
| Windows, 32-bit targets | Not supported | — |

All platforms also need Go 1.23+ (GoProof and its examples were built and vetted with Go 1.23.0; proofs were run with Go 1.27.5), and network access to `ghcr.io`, `github.com` and `raw.githubusercontent.com`
during setup. Proofs need a few GB of RAM: each prover JVM is capped at 2 GB heap by default (`-heap-mb`).

## Install, update, uninstall

| Task | Command |
|---|---|
| Install | `go install github.com/darrenoakey/goproof/cmd/goproof@v0.1.0 && goproof setup` ([if `goproof` is not found](#historical-quickstart)) |
| Check an installation | `goproof doctor` |
| Show exact versions and pins | `goproof version` |
| Uninstall the toolchain | `goproof uninstall` (removes only the directory setup created, which carries a marker file) |
| Uninstall GoProof | `rm "$GOPROOF"` with `GOPROOF` set as in the [quickstart](#historical-quickstart) (it honours a custom `GOBIN`) |

Exact paths, offline use and CI caching are in [docs/INSTALL.md](docs/INSTALL.md). How pins are chosen, checked and
updated is in [docs/UPDATING.md](docs/UPDATING.md).

## Use it in CI

[`examples/ci/goproof.yml`](examples/ci/goproof.yml) is the archived v0.1.0 GitHub Actions example. It ran separately
from build and test jobs, cached the JVM toolchain and proof cache, and started
in report-only mode. It is not an example for the all-Go preview.

## Licenses

GoProof is [Apache-2.0](LICENSE). It does **not** redistribute Gobra, Java or Z3. `goproof setup` downloads them from
their official upstream releases, and each keeps its own license: Gobra MPL-2.0 (with parts CC0 and BSD, Go
Authors), Eclipse Temurin GPL-2.0 with Classpath Exception, Z3 MIT. See
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). The artwork was generated for this project with ChatGPT image
generation and is covered by this repository's license.

## Feedback and contributing

- [Report a bug or a wrong verdict](https://github.com/darrenoakey/goproof/issues/new?template=bug.yml)
- [Ask a question or suggest something](https://github.com/darrenoakey/goproof/issues/new?template=feedback.yml)
- First contribution? See [CONTRIBUTING.md](CONTRIBUTING.md). Small, well-tested changes are the easiest to review,
  and a new example that proves something real is very welcome.

GoProof stands on the work of the [Viper project](https://www.pm.inf.ethz.ch/research/viper.html) at ETH Zurich
(Gobra, Viper, Silicon), [Z3](https://github.com/Z3Prover/z3) and [Eclipse Temurin](https://adoptium.net).
GoProof is an independent project and is not affiliated with or endorsed by them.
