# Go module version policy

Use the exact prerelease pin in [INSTALL.md](INSTALL.md) for reproducible
installs. The [standalone solver](../solver/README.md) is a separate Go module
and has its own pin.

## What `@latest` selects

Root `@latest` selects `v0.2.0-alpha.2`, the current Go-only prerelease. This
was confirmed with clean installs through the public Go module proxy on
2026-12-26. To see what your own proxy selects:

```sh
go list -m github.com/darrenoakey/goproof@latest
```

A private or caching proxy can lag behind the public one. If it reports
`v0.1.0` or `v0.1.1`, use the explicit pin.

| Root version | Status |
|---|---|
| `v0.2.0-alpha.2` | Current Go-only prerelease |
| `v0.2.0-alpha.1` | Earlier prerelease with the same `goproof-native` and solver source; its module also still contains the old JVM-backed command |
| `v0.1.1` | Retracted. Exists only to carry the retractions; not a supported release |
| `v0.1.0` | Retracted. Withdrawn JVM-backed prototype |

Go normally prefers a release to a prerelease, even a newer prerelease. Both
non-prerelease versions here are retracted, so Go skips them and selects the
newest prerelease.

## What retraction does not do

Retractions affect automatic version selection. They do not remove tags or
proxy copies, and they do not affect explicitly pinned builds, the separate
solver module, or historical source. Future root releases must retain the
retractions.

See the official [retract directive](https://go.dev/ref/mod#go-mod-file-retract)
and [version queries](https://go.dev/ref/mod#version-queries) documentation.
