# Go module version policy

Use the exact native-preview pin in [INSTALL.md](INSTALL.md). The
[standalone solver](../solver/README.md) is a separate Go module and has its
own pin. Do not use root `@latest` for on-boarding.

Withdrawing a GitHub release listing does not change its semantic-version
Git tag or remove existing versions from Go module proxies. Go normally
prefers a release to a prerelease, even a newer prerelease. The current root
`@latest` can therefore still select the withdrawn prototype.

A Go module retraction belongs in the **root** `go.mod`, scoped to the
withdrawn version. It must be published in a module version that Go selects
as latest before retractions are considered; editing main or publishing
another native prerelease cannot displace the existing stable version by
itself. Retraction would exclude the old version from automatic selection,
not delete its tag, break reproducibility of explicitly pinned builds, or
apply to the solver submodule. No new version or tag is being created just
for retraction. A future eligible native release can carry the retraction
through normal review after upstream and wrapper acceptance pass.

See the official [retract directive](https://go.dev/ref/mod#go-mod-file-retract)
and [version queries](https://go.dev/ref/mod#version-queries) documentation.
