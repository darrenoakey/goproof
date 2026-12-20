# Versions, pins, provenance and updates

> This records how the superseded JVM-backed v0.1.0 selected upstream pins.
> Do not use it to start a new install or release; see the [native preview](NATIVE.md).

## Pinned toolchain (GoProof v0.1.0)

| Component | Version | Fetched from | Verified by |
|---|---|---|---|
| Gobra | v26.09, source revision `d2c5af5450540c502855e53f4a5af1ba7630c41f` | the official image `ghcr.io/viperproject/gobra:v26.09` | image manifest `sha256:5e96431b06c2e6209aa767df9153bb4cf8b2620598598f1d7d3f3a74c09c14f9`; the manifest must list layer `sha256:34b8c5343280183db2e1f7ac985267a61033cd04ed2ee4ee57fcb27d8d0ca071`; the layer bytes; then `gobra.jar` `sha256:3a073bf03a033d4763f5a0a12879b2ad11d2e78475e6aa5758c73c69e44dc943` |
| Gobra license | the `LICENSE` at that revision | `raw.githubusercontent.com/viperproject/gobra/<revision>/LICENSE` | `sha256:6476f170e8f10ea39801cee361549300a453c3e3a1652216f074b9abdd1b14f3` |
| Eclipse Temurin JRE | 21.0.13.1+2 | `github.com/adoptium/temurin21-binaries` release assets | per-platform sha256 in [`cmd/goproof/toolchain.go`](../cmd/goproof/toolchain.go), matching the digests GitHub publishes for those assets |
| Z3 | 4.16.0 (the version Gobra v26.09 ships in its own image) | `github.com/Z3Prover/z3` release `z3-4.16.0` | per-platform sha256 in `toolchain.go`, matching GitHub's published asset digests |

Gobra's project does not publish a standalone `gobra.jar` download for this release. Its official distribution is
the container image, which contains the jar as one layer. GoProof therefore fetches that one layer from the
registry with an anonymous pull token, checks it against the pinned manifest, and extracts only `gobra/gobra.jar`.
Docker is not needed.

`goproof version` prints the pins. `goproof doctor` re-checks an installed toolchain: the jar sha256, the exact Java
and Z3 versions they report, and a real proof plus a real rejection.

## Why these versions

- **Gobra v26.09** is the latest Gobra release as of December 2026.
- **Java 21:** Gobra v26.09 is compiled for Java 21; older JVMs fail with `UnsupportedClassVersionError`.
- **Z3 4.16.0:** this is the Z3 the Gobra v26.09 release notes and image use.

## Updating a pin (maintainers)

1. Pick the new upstream release. Read its release notes and its LICENSE.
2. For Gobra: fetch the image manifest by tag, record its digest, find the layer that contains `gobra/gobra.jar`,
   and compute the jar's sha256. For Temurin and Z3: take the sha256 from the GitHub release asset `digest` field,
   and confirm it by downloading the asset.
3. Edit the constants in [`cmd/goproof/toolchain.go`](../cmd/goproof/toolchain.go). The pin-set directory name
   changes with them, so new and old toolchains install side by side.
4. Run `go run ./cmd/goproof setup -home /tmp/gp-new` and then the full test suite with
   `GOPROOF_TEST_HOME=/tmp/gp-new go test ./...`.
5. Re-run [`scripts/sample-outputs.sh`](../scripts/sample-outputs.sh) and update [OUTPUTS.md](OUTPUTS.md) if the
   output changed.
6. Release a new GoProof version. Users update with `go install github.com/darrenoakey/goproof/cmd/goproof@vX.Y.Z && goproof setup` (pinned tags in docs, not `@latest`).

A changed toolchain also changes every proof-cache key, so cached results are never reused across toolchains.
