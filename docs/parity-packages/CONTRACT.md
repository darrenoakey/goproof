# `goproof-native package`: command contract

`contract.json` holds the cases and `contract.py check BINARY DOCS` runs them
against a built binary from outside. The cases were written before the command
existed; the rules below are the ones the command is held to, and the
differences from the first draft are listed at the end.

```sh
goproof-native package [-I DIR]... [-solve-timeout D] [-report OUT.json] TARGET
```

It verifies one unmodified Gobra v26.09 package with the native verifier:
straight-line functions of `int` and `bool`, package constants, and imports of
other Gobra packages below an include directory. `docs/parity-packages/README.md`
states the language rules. `raw` keeps its own frozen contract and is unchanged:
it still verifies exactly one file and refuses `-I`.

## Target

- `TARGET` is a `.gobra` file or a directory. From a file, the package is that
  file alone, as Gobra's regressions harness verifies one file. From a
  directory, it is every `.gobra` file in it, as Gobra's package tests verify a
  directory; they must all have one package clause, else `undecided`.
- Files of another package are never read as part of a package named by a file.
  An unreadable file, a file over 1 MiB and a file whose package clause cannot
  be read are `undecided`. Hidden files are not package files.
- Subdirectories are never part of the package; they are reachable only through
  an import path.

## Imports

- An import path is resolved below each `-I` directory in order: the first
  directory `DIR/PATH` that exists is the package. One without a `.gobra` file, or with a `.go`
  file that is not a test, is refused.
  Without `-I`, no import resolves.
- An imported package is every `.gobra` file in that directory; all must have
  one package clause. Gobra names the package by that clause when the import
  has no qualifier; so does native.
- Options in the file, `##( .. )`: `-I PATH` is honoured as an include
  directory relative to the directory of the file that contains it, where PATH
  is the next field, as Gobra reads `##(-I ./)`. Every other option is refused
  by its text. `-I` on the command line and `-I` in a file are both applied.
- A package that is imported but does not exist, is imported in a cycle, or
  has an error makes the importing package `undecided`; nothing is skipped.

## Verdicts

- Exit status, verdict words and report fields are those of `raw`. `schema` is
  `goproof-native-package-v1`. The report lists every file of the package with
  its sha256 (`sources`), the imported packages (`imports`, with the path and
  the sha256 of each file), and the include directories as applied
  (`options.includes`, an empty list when there are none).
- Type errors follow Gobra: a name defined twice in a package, at each
  definition and each use; a qualifier used twice in a file, at both lines and
  at each use; a name that is not found or is ambiguous, at each use. Two `.`
  imports of one package are not an error by themselves: a name they could
  provide is ambiguous where it is used. They are exit 1, `kind` `type_error`,
  with the file, 1-based line and column of each site.
- Only the verified package decides the verdict, as in Gobra: a refuted or
  undecided function of an imported package is reported on that function and
  leaves the verdict to its callers, which are undecided with `blocked_by`.
- A function is `proved` only if it and every function it calls, also in an
  imported package, were proved. This is stricter than Gobra. A call-site
  precondition that fails refutes the caller even when the callee is itself
  refuted, and an assertion after a call is checked against the `ensures` the
  callee declares, as Gobra checks it.
- A function with a statement outside the fragment is `undecided` with that
  reason; a function that calls it is too. Nothing outside the fragment is
  ever proved.

## Options

- Integers are unbounded, as in Gobra. The package lane proves with unbounded
  integers only: `-overflow` and `-int32` are refused by name, never ignored.
- Every other Gobra option, and every option of the other commands, is refused
  by name with exit 2. Two targets, a non-Gobra file, and `-solve-timeout`
  outside (0, 1 min] are exit 2.
- The command never writes inside the package or an include directory. The
  report may not replace any input, and never replaces an existing `.gobra`
  file: such a report is not written at all and the exit status is 2.

## Differences from the first draft of this contract

Each was found while the command was built, and is decided by upstream
behaviour, by the independent oracle, or by fail-closed honesty:

- A file target is that file alone, not every file of its package clause:
  the upstream regressions rows are one file each, and verifying them together
  mixes their annotations.
- `-overflow` and `-int32` are refused. The package lane has no checked
  integers; accepting the option would have reported a proof that did not
  check overflow.
- A caller's own failed assertion after a call to a refuted callee is a
  refutation of the caller, not an undecided: Gobra checks it against the
  declared `ensures`, and the oracle agrees.
- Two `.` imports of one package are an error at the use only, as the upstream
  annotation says.
- A report never replaces an existing `.gobra` file: a package that could not
  be loaded has not named the files it would have imported.
