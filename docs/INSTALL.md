# Install GoProof

## Native preview (recommended for evaluating the port)

With Go 1.23 or newer on `PATH`:

```sh
go install github.com/darrenoakey/goproof/cmd/goproof-native@v0.2.0-alpha.1
```

**Do not use `@latest` for GoProof.** It currently selects the older
JVM-backed root module, not the native prerelease. No `goproof setup` or JVM
installation is needed for `goproof-native`.

If `goproof-native` is not on `PATH`, run it from the directory `go install`
used (including a custom `GOBIN`):

```sh
bin=$(go env GOBIN)
if [ -z "$bin" ]; then gp=$(go env GOPATH); bin="${gp%%:*}/bin"; fi
"$bin/goproof-native" -h
```

See [native examples and limitations](NATIVE.md). To uninstall the native
preview, remove only the installed `goproof-native` executable.

---

## Historical JVM-backed v0.1.0 install and cleanup

These instructions preserve the original JVM-backed procedure for
reproduction only. They are not part of native onboarding.

## Prerequisites

- Go 1.23 or newer on `PATH`. GoProof runs `go list` and `go build`.
- A supported platform (see the [README](../README.md#supported-platforms)). v0.1.0 was verified end to end on
  macOS 27.3 on Apple silicon; the upstream binaries require macOS 15 or newer.
- During `goproof setup`, HTTPS access to `ghcr.io`, `github.com` and `raw.githubusercontent.com`.
- About 190 MB of downloads and 360 MB of disk space for the toolchain, plus RAM for one or more 2 GB-heap prover
  JVMs.

You do **not** install Java, Gobra or Z3 yourself.

## Install

```sh
go install github.com/darrenoakey/goproof/cmd/goproof@v0.1.0
goproof setup
```

`go install` writes the binary to `$(go env GOBIN)` if that is set, otherwise to the `bin` directory of the first
`GOPATH` entry (by default `~/go/bin`). That directory is often not on `PATH`, even when `go` is. If `goproof` is
not found, use its full path. These two lines work in sh, bash and zsh, for the default location and for a
custom `GOBIN`:

```sh
GOPROOF="$(go env GOBIN)"; GOPROOF="${GOPROOF:-$(go env GOPATH | cut -d: -f1)/bin}/goproof"
"$GOPROOF" setup
```

Then use `"$GOPROOF"` wherever the docs say `goproof`, or add the directory to `PATH` in your shell profile.
`examples/timeout/run.sh` finds the binary in that directory by itself.

Prebuilt binaries for each release, with `SHA256SUMS`, are on the
[releases page](https://github.com/darrenoakey/goproof/releases). Only `darwin_arm64` was verified end to end for
v0.1.0.

`goproof setup`:

1. downloads Gobra v26.09, Eclipse Temurin JRE 21.0.13.1+2 and Z3 4.16.0 from their official releases;
2. checks every download against the sha256 pins compiled into the binary, and fails on any mismatch before
   unpacking;
3. unpacks into a staging directory and moves it into place only when complete;
4. runs `goproof doctor`, which proves a built-in correct sample and checks that a built-in broken one is rejected.

Running it again re-verifies an existing install without downloading anything. `goproof setup -no-check` skips the
doctor run.

## Where things go

| What | Where |
|---|---|
| Toolchain home (default) | macOS `~/Library/Caches/goproof`, Linux `$XDG_CACHE_HOME/goproof` or `~/.cache/goproof` |
| One pin set | `<home>/toolchains/gobra-v26.09_jre-21.0.13.1_2_z3-4.16.0/` |
| Gobra | `<pin set>/gobra-layer/gobra/gobra.jar` |
| Java | `<pin set>/jre/…/bin/java` |
| Z3 | `<pin set>/z3/…/bin/z3` |
| Gobra license | `<pin set>/LICENSES/gobra-LICENSE.txt` (Temurin and Z3 ship theirs inside their own directories) |
| Resolved paths | `<pin set>/toolchain.json` |
| Ownership marker | `<home>/.goproof-home` |
| Temporary staging during `check` | a fresh directory under `$TMPDIR`, removed afterwards (`-work DIR` keeps it) |
| Proof cache | only where you point `-cache` |

`-home DIR` on `setup`, `doctor`, `check`, `gate` and `uninstall` uses another location, for example a CI cache
directory or a different disk.

## Cleanup and uninstall

```sh
GOPROOF="$(go env GOBIN)"; GOPROOF="${GOPROOF:-$(go env GOPATH | cut -d: -f1)/bin}/goproof"
"$GOPROOF" uninstall                   # removes the toolchain home, only if setup created it
rm "$GOPROOF"                          # removes the goproof binary (default location or custom GOBIN)
rm -rf path/to/your/-cache/dir         # if you used a proof cache
```

If you installed with a different `GOBIN` than your shell has now, remove the binary from that directory instead.
If you used `-home DIR` with setup, pass the same `-home DIR` to uninstall.

`goproof uninstall` refuses to delete a directory that lacks the `.goproof-home` marker that setup writes.

## Offline and air-gapped machines

Run `goproof setup -home DIR` on a connected machine with the same platform and copy `DIR` across. Then use
`-home DIR` (or the default location) on the target. `goproof doctor -home DIR` verifies the copy: jar checksum,
Java and Z3 versions, and a real proof.

## CI

See [`examples/ci/goproof.yml`](../examples/ci/goproof.yml). Cache the toolchain home keyed on the GoProof version,
and the proof cache keyed on the branch.
