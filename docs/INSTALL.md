# Install GoProof

With Go 1.23 or newer on `PATH`, use the explicit native prerelease:

```sh
go install github.com/darrenoakey/goproof/cmd/goproof-native@v0.2.0-alpha.1
```

Do not substitute `@latest`; see the [module policy](UPDATING.md). No Java,
cgo, external verifier or setup command is required. Use the same Go version
for the installed verifier and the project it checks, on a 64-bit host.

If `goproof-native` is not on `PATH`, run it from the directory `go install`
used (including a custom `GOBIN`):

```sh
bin=$(go env GOBIN)
if [ -z "$bin" ]; then gp=$(go env GOPATH); bin="${gp%%:*}/bin"; fi
"$bin/goproof-native" -h
```

See [native examples and limitations](NATIVE.md). To uninstall the native
preview, remove only the installed `goproof-native` executable.
