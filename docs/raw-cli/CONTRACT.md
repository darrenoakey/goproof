# `goproof-native raw`: command contract

Written before the command existed. `contract.json` holds the cases and
`contract.py check BINARY` runs them against a built binary from outside.

```sh
goproof-native raw [-overflow] [-int32] [-solve-timeout D] [-report OUT.json] FILE.gobra
```

It verifies one unmodified Gobra file with the native verifier. It is a separate
command: `check`, `gate` and `lock` keep working on annotated Go packages with a
locked manifest, and still refuse a file argument.

## Exit status

| Exit | Verdict | Meaning |
|--:|---|---|
| 0 | `proved` | every function in the file was proved |
| 1 | `refuted` | at least one obligation was refuted, or the file has a Gobra type error |
| 2 | `undecided` | anything else: unsupported or malformed source, a wrong argument, no solver decision, a timeout, an unreadable file, a report that could not be written |

- Only exit 0 is a proof. A new or unforeseen outcome must be exit 2.
- A refutation stands even if another function is undecided, so it is exit 1. The
  undecided functions are listed as such.
- Native cannot always tell malformed Gobra from Gobra it does not support, so
  both are `undecided`. Gobra itself exits 1 for a syntax error.
- Gobra trusts a function without a body. Native never uses its contract: a call to
  it is unsupported, and the function itself is not reported as proved.
- A function whose `requires` cannot hold is not proved, although Gobra verifies
  it. That is on purpose.

## Options

- Integers are unbounded by default, as in Gobra. `-overflow` checks 64-bit
  overflow, and `-int32` with it makes `int` 32 bits. The output says which.
- Gobra also reads options from the file: `##( .. )` anywhere in its text, joined
  with those of the command line. `--overflow` and `--int32` are honoured. Any
  other in-file option is refused by name.
- Every other Gobra option is refused by name, also `--backend`, and so are the
  options of the annotated-Go commands. Nothing is ignored.
- Options come before the file. Exactly one file is taken. A directory, a `.go`
  file, a JSON file, `-` and Gobra's `file.gobra@12` are refused.

## Report

`-report` writes JSON with at least these fields. The report may not overwrite the
input. If it cannot be written, the exit status is 2 even after a proof.

- `schema` is `goproof-native-raw-v1`; `file`, `sha256` of the bytes verified;
- `options`: `overflow` and `int32` as applied;
- `verdict`, `exit_code`;
- `functions`: `function`, `status` (`proved`, `refuted` or `undecided`), `reason`;
- `errors`: one per refuted function or type error, with Gobra's error id as `kind`
  and the 1-based `line` and `column`. An id that native cannot name is empty;
- `error`: why nothing was decided, if so.
