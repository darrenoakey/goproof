# `goproof-native package`: command contract

Written before the command existed. `contract.json` holds the cases and
`contract.py check BINARY` runs them against a built binary from outside.

```sh
goproof-native package [-I DIR]... [-overflow] [-int32] [-solve-timeout D] [-report OUT.json] TARGET
```

It verifies one unmodified Gobra v26.09 package with the native verifier:
straight-line functions of `int` and `bool`, package constants, and imports of
other Gobra packages below an include directory. `docs/parity-packages/README.md`
states the language rules. `raw` keeps its own frozen contract and is unchanged:
it still verifies exactly one file and refuses `-I`.

## Target

- `TARGET` is a `.gobra` file or a directory. From a file, the package is every
  `.gobra` file in its directory that has the same package clause, as in
  Gobra's own package tests. From a directory, it is every `.gobra` file in it.
- Files of another package in that directory are not read as part of the
  package. A directory without a package, an unreadable file, a file over 1 MiB
  and a file whose package clause cannot be read are `undecided`.
- Subdirectories are never part of the package; they are reachable only through
  an import path.

## Imports

- An import path is resolved below each `-I` directory in order: the first
  directory `DIR/PATH` that exists and holds at least one `.gobra` file is the
  package. Without `-I`, no import resolves.
- An imported package is every `.gobra` file in that directory; all must have
  one package clause. Gobra names the package by that clause when the import
  has no qualifier; so does native.
- Options in the file, `##( .. )`: `--overflow` and `--int32` are honoured as
  `raw` does. `-I PATH` is honoured as an include directory relative to the
  directory of the file that contains it. Every other option is refused by
  name. `-I` on the command line and `-I` in a file are both applied.
- A package that is imported but does not exist, is imported in a cycle, or
  has an error makes the importing package `undecided`; nothing is skipped.

## Verdicts

- Exit status, verdict words and report fields are those of `raw`. `schema` is
  `goproof-native-package-v1`. The report lists every file of the package with
  its sha256 (`sources`), and the imported packages (`imports`, with the path
  and the files).
- Type errors follow Gobra: a name defined twice in a package, a qualifier used
  twice in a file, a `.` import of one package twice in a file, and a name that
  is not found or is ambiguous. They are exit 1, `kind` `type_error`, with the
  file, 1-based line and column of each site, including every use of a bad name
  and both lines of a duplicate qualifier.
- A function is `proved` only if it and every function it calls, also in an
  imported package, were proved. This is stricter than Gobra. A caller of a
  refuted or undecided callee is `undecided` with `blocked_by` naming it.
- Functions of an imported package are proved and reported too, each with the
  file it is in.

## Refused, never ignored

- Any other Gobra option, and every option of the other commands, is refused by
  name with exit 2. Two targets, a non-Gobra file, a report that would
  overwrite an input, and `-solve-timeout` outside (0, 1 min] are exit 2.
- The command never writes inside the package or an include directory.
