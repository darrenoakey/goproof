# Go module version policy

Use the exact native-preview pin in [INSTALL.md](INSTALL.md). The
[standalone solver](../solver/README.md) is a separate Go module and has its
own pin. Do not use root `@latest` for on-boarding.

Withdrawing a GitHub release listing does not change its semantic-version
Git tag or remove existing versions from Go module proxies. Go normally
prefers a release to a prerelease, even a newer prerelease. The current root
`@latest` can therefore still select the withdrawn prototype.

The root module declares two retractions: the withdrawn JVM-backed
`v0.1.0` and the `v0.1.1` tag used solely to carry those retractions.
The self-retracted tag is not a supported release and has no GitHub Release
or binaries. When a verified all-Go pre-release without the old command
is available, normal Go clients can use it as `@latest`. Keep using the
explicit native pin until fresh public module-resolution checks confirm
the transition.

Retractions affect automatic version selection, not explicitly pinned
reproducible builds, the separate solver submodule, or historical source.
Future root releases must retain the retractions.

See the official [retract directive](https://go.dev/ref/mod#go-mod-file-retract)
and [version queries](https://go.dev/ref/mod#version-queries) documentation.
