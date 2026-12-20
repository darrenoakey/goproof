# Writing specs

> This guide describes historical v0.1.0 Gobra coverage. Check the
> [native preview limits](NATIVE.md#contract-and-proof-boundary) before using
> any of these features with the all-Go engine.

GoProof proves contracts written in [Gobra](https://github.com/viperproject/gobra)'s specification language as
`// @` comments on ordinary Go functions. The Go compiler ignores them.

## The smallest useful spec

```go
// Clamp limits v to the closed range [lo, hi].
//
// goproof:obligation CLAMP
// @ requires lo <= hi
// @ ensures lo <= r && r <= hi
// @ ensures v < lo ==> r == lo
// @ ensures v > hi ==> r == hi
func Clamp(v, lo, hi int) (r int) {
```

- `goproof:obligation ID` marks the function as something to prove. The ID must match `goproof.spec.json`.
- `requires` is what callers promise. `ensures` is what the function guarantees. `==>` means "implies".
- **Name the results** (`(r int)`) so postconditions can refer to them.
- Integer overflow is checked automatically, so state the ranges your inputs really have. For example,
  `// @ requires n <= MaxLen` with `const MaxLen = 9223372036854775807` documents Go's own bound on `len`.

## goproof.spec.json

```json
{
  "package": "clamp",
  "requirements": "REQUIREMENTS.md",
  "obligations": [ { "id": "CLAMP", "func": "Clamp", "requirement": "C1" } ],
  "assumptions": [ { "func": "Used", "reason": "reads an external counter; trusted to be >= 0" } ]
}
```

- `requirements` points to the plain-language requirements the contracts were derived from. Its sha256 is locked,
  so a requirement change forces the contracts to be reviewed again.
- `func` is the function name, or `Type.Method` for methods.
- `assumptions` lists functions whose contracts are **trusted, not proved**. Use them for code the prover cannot
  see, such as I/O, other packages or the clock. Each one appears in every report.
- `goproof lock` fills in the hashes. Any later edit to a contract, the package-level spec lines or the requirements
  file fails `check` with `spec-drift` or `requirements-drift` until someone locks again.

## Loops need invariants

Gobra proves loops with invariants: facts that hold before the loop and after every iteration. GoProof shows the
first one that is missing or wrong.

```go
// @ invariant 0 <= i && i <= len(s)
// @ invariant forall j int :: { s[j] } 0 <= j && j < i ==> s[j] <= best
// @ decreases len(s) - i
for i := 0; i < len(s); i++ {
```

Slices and pointers need *permissions* (`acc(&s[i])`). [`examples/ranking/topk.go`](../examples/ranking/topk.go)
is a complete, proved example with slices, two nested loops and a helper function.

## Helpers

If a proved function calls a helper, give the helper its own contract and list it as an obligation (proved) or as an
assumption (trusted). A helper with neither is removed from the staged copy, so the proof fails instead of
assuming anything about it.

## Tips

- **Write the requirement first, then the contract, then read the code.** A contract copied from the code proves
  only that the code does what it does.
- **Start small.** A good first target is one pure function with arithmetic: timeouts, retry and backoff delays,
  budgets, quotas, pagination, ranking.
- **Use `-precision audit`** to check markers and locks in milliseconds without running the prover.
- **Use `-cache DIR`** in CI so unchanged obligations are not proved again.
- **Use `-mode report`** while you adopt GoProof, so failures are reported without blocking anything.

## Flags you will use

| Flag | Default | Meaning |
|---|---|---|
| `-dir` | `.` | package directory |
| `-tags`, `-goos`, `-goarch` | from `go env` | which build configuration to prove |
| `-cache` | off | proof cache directory |
| `-precision` | `changed` | `audit` (no prover), `changed` (use the cache), `full` (ignore the cache) |
| `-mode` | `enforce` | `enforce` (exit 1 unless proved) or `report` |
| `-report` | — | write a JSON report |
| `-package-timeout` | `120s` | per-obligation prover timeout |
| `-deadline` | `240s` | hard wall clock per prover JVM; its process group is killed |
| `-heap-mb` | `2048` | JVM heap cap |
| `-jobs` | `1` | parallel prover JVMs |
| `-nice` | `10` | scheduling priority of the prover |
| `-max-load-per-cpu` | off | report `deferred` instead of starting when the machine is busy |
| `-overflow` | `true` | integer overflow checking. `false` disables it entirely; such results are never reused for checked runs |
