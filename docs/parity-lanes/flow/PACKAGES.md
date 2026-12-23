# Packages on the shared path: design

Status: agreed with `frontend` and written, hunks included; not compiled. Upstream's rules are in `SEMANTICS.md`, Imports.
`F` is `internal/nativegobra/front`. New code is in `F/raw_flow_packages.go`.

## One checker per package, one set of tables

- **Load.** `flowLoad` parses the verified file(s), then each imported package once per
  directory, dependencies first, with *one* `token.FileSet`. The directory of a path, the
  defects and their ids come from the rules in `raw_flow_imports.go`; `L.imported` and
  `flowLoad` share one function for the lookup. A parse failure of an imported file refuses
  everything, unless the parser knows that it is a syntax error: that is a `type_error` at the import.
- **Merge.** The files of a package become one `feFile`: one `*ast.File` with all declarations.
- **Check.** Each package has its own `feCheck`, with its own `pkg`, `env`, `issues` and `data`.
  The tables keyed by node, entity or declaration (`types`, `uses`, `meaning`, `values`, `methods`,
  `specs`, `ghost`, `shared`, ..) are *the same maps* in all checkers. So `c.typeOf`, `c.callee` and
  `r.resolved` work on a node of any package, and lanes that loop over `c.f.file.Decls` see
  their own package only, as now.
- **Seal.** After its check no name of a package is looked up by its text again. `lookup` then
  refuses. A text looked up in the wrong package is the one mistake here that could give a
  false proof, so it must stop the run instead of finding something.

## Names

`lookup(name)`: locals, then the package, then unqualified imports. `q.X` with an identifier `q`
that no local hides: the imports of *the file that `q` is in*, found by position, then
`X` in that package's own `pkg`. The entity has a type already, since its package was checked
before. `flowTables.home` has the package clause of every function, for `functionName`.

- Capital letters do not matter: Gobra has no check, and `function_import/main.gobra` calls `b.bar()`.
- Refused: a qualifier that is also a member of the package; `.` imports in a package of several
  files; two loaded packages with the same PACKAGE.NAME, or with a type of the same name (lanes
  name sorts by `Decl.Name`).
- Two imports with one qualifier: an error at both. A name from two `.` imports: an error at the use.

## Positions and errors

`PositionFor` gives file and line, since all files are in one set. Type errors are reported for the
verified package only. One in an imported package becomes one `type_error` at the import,
and names from that package are `feInvalid` without a report. A type error in the *body* of an imported
function that is not pure is not reported by Gobra: the load is refused. If the name of the
function occurs nowhere else, its body is dropped before the check, and a proof that depends on it
all the same goes to `Outside`.

`jumpLane` files clauses by offset *within a file*, which is ambiguous for two files. On
the shared path the key becomes `int(token.Pos)`, unique in the set.

## What is proved

All locals are renamed and all bodies rewritten, in every package, before anything is lowered.
Lowered are the functions of the verified package, and of imported ones those that they reach,
with `Imported` set. One that cannot be lowered goes to `Outside`, and its callers stay undecided.
Gobra desugars every member of an imported package (`Desugar.scala:39-58`), so an ill-formed contract
fails even if nobody calls it, and so does a wrong *pure* function, whose body it keeps
(`ParseTreeTranslator.scala:888`). So we also check every imported pure function and the contract of every
other imported one, and the package counts as proved only if all of these are.

A function of which only the contract is checked has `Function.ContractOnly`. The report gives it the status `contract-only` in
place of `proved`, and every function of an import has `imported`; one that fails is `refuted` or `undecided`, as others are.

Members of imported packages other than functions, methods, constants and types are refused
until their lane sets `feTyping.Imported[op]`: its `c.data` is that of one package.

Checks that lanes add for things that are no functions, such as the body of an outline, are made for
the verified package only. An imported package that has one is refused.

## Options

`F` gets one reader for `##(..)`, which the command uses too. `-I DIR` is relative to the file.
Anything else refuses. No other option of the corpus demonstrably changes nothing: `--chop`,
`--disableNL`, `--disableSetAxiomatization`, `--noassumeInjectivityOnInhale`,
`--onlyFilesWithHeader`, `--experimentalFriendClauses`. In an *imported* file Gobra reads no options
(`Gobra.getAndMergeInFileConfig`), so there they are skipped.

## Hunks

| File | Owner | Change |
|---|---|---|
| `raw_fe_check.go` | frontend | `feCheckFile(f)` is `feCheckIn(f, nil)`; `feCheck.links`; `lookup` asks unqualified imports and refuses when sealed; `feAdmit` admits imports, and options that were read |
| `raw_fe_walk.go` | frontend | `selection`, `isType`, `typ`, `callee`: `q.X` before a member of a value |
| `raw_fe_constant.go` | frontend | `cycle` asks `c.uses`, not `c.pkg` |
| `raw_fe_call.go` | frontend | `functionName` by `home` |
| `raw_fe_load.go` | frontend | `loadSharedPackage` calls `flowLoad`; `program` in two steps: rename and rewrite, then lower a given set of functions |
| `raw_jump.go`, `raw_jump_exec.go` | integrator | done: `jumpLane.key` |
| `front.go`, `package.go` | integrator | done: `Needed`; still `InFileIncludes`, see `REQUESTS.md` 7 |
| `raw_abs_*.go` | abstraction | `c.lookup` and `c.pkg` in lowering, if any, become `c.uses` |

## Not covered

Directories with `.go` files, `GOPATH`, global variables, and Gobra's stubs. These 21 files reach a
stub and stay refused:

- `examples/evaluation/impl_errors/parallel_sum.gobra`: sync
- `examples/evaluation/parallel_search_replace.gobra`: sync
- `examples/evaluation/parallel_sum.gobra`: sync
- `examples/evaluation/spec_errors/parallel_search_replace.gobra`: sync
- `examples/evaluation/spec_errors/parallel_sum.gobra`: sync
- `examples/parallel_search_replace_shared.gobra`: sync
- `examples/tutorial-examples/mutex.gobra`: sync
- `features/defunc/mutex1.gobra`: sync
- `features/defunc/waitgroup-fail1.gobra`: sync
- `features/defunc/waitgroup-simple1.gobra`: sync
- `features/globals/globals-fail01.gobra`: fmt
- `features/globals/globals-simple01.gobra`: bytes, fmt, sync
- `features/import/import1.gobra`: fmt
- `features/stubs/stubs-fail0.gobra`: net
- `features/stubs/stubs0.gobra`: encoding/binary, net, strconv, strings, time
- `features/stubs/stubs1.gobra`: net
- `features/stubs/stubs2.gobra`: encoding/binary
- `features/stubs/stubs3.gobra`: sync
- `issues/000316.gobra`: time
- `issues/000341/pkg1/f1.gobra`: net
- `issues/000341/pkg2/f2.gobra`: net
