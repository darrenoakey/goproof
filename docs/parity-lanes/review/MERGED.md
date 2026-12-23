# The merged tree, `native-parity-next` at `fd4f47c`

## Part 1: what a compiler would reject

Found by a script that infers types from the source, tests included, and by reading. The Go tools were not run, so this
list may not be complete. All are in `internal/nativegobra/front`. While they stand, the package does not compile.

| # | Place | Error | Fix |
|---|---|---|---|
| M1 | `raw_abs_state.go:64` | `feLowered{c}`: 1 value for 3 fields | `feLowered{c: c}` |
| M2 | `raw_coll_lower.go:157`, `:916` | `unsupported(at, ..)` gets a `token.Pos`, wants a `token.Position` | `unsupported(r.at(at), ..)` |
| M3 | `raw_coll_typing.go:260` | `kv` declared and not used | use `_`, or remove it |
| M4 | `raw_fe_call.go:452` | `i` declared and not used | `for _, id := range names` |
| M5 | `raw_package_check.go:361` | `lane` declared and not used | remove the line |
| M6 | `raw_coll_test.go:203`, `:207`, `:210`, `:213` | `collSliceTerm` is not declared | call what replaced it, or remove the test |
| M7 | `raw_heap_store_test.go:281`, `:283`, `:307` | `HeapElement` and `HeapSliceElement` give 3 results, 2 are taken | take the `error` and check it |

M1 to M5 stop the build, M6 and M7 only the tests of the package.

No finding in `internal/nativegobra`, its `heap`, `solver/**`, `cmd/goproof*`, `internal/guard` and `internal/gateinput`. No import
cycle, no unused or missing import, no hook with another signature than `feLowering` and `feTyping` declare, and no
standard library name that is newer than Go 1.23.

**`go.mod`.** The root requires `solver v0.1.0-alpha.1`, which has no `solver/logic` and no `solver/smt`. A plain `go build ./...`
or `go vet ./...`, as `native.yml` runs it, fails until a version with them is released. `scripts/check-native-development.sh`
replaces the module, as `AGENTS.md` asks.
