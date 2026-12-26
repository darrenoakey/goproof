# Install GoProof

With Go 1.23 or newer on `PATH`, install the Go-only prerelease:

```sh
go install github.com/darrenoakey/goproof/cmd/goproof-native@v0.2.0-alpha.2
```

No Java, cgo, external verifier or setup command is required. Use the same Go
version for the installed verifier and the project it checks, on a 64-bit host.

`@latest` currently selects the same version, because the older `v0.1.x`
versions are [retracted](UPDATING.md). It will move when a newer version is
published, so use the explicit pin in scripts and CI.

If `goproof-native` is not on `PATH`, run it from the directory `go install`
used (including a custom `GOBIN`):

```sh
bin=$(go env GOBIN)
if [ -z "$bin" ]; then gp=$(go env GOPATH); bin="${gp%%:*}/bin"; fi
"$bin/goproof-native" -h
```

To confirm which version you have, look for `v0.2.0-alpha.2` on the `mod` line:

```sh
go version -m "$bin/goproof-native"
```

See [examples and limitations](NATIVE.md). To uninstall, remove only the
installed `goproof-native` executable.
