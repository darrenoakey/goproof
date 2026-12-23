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

## Initialization and package invariants: upstream's rules

From `d2c5af5`, read only. `D` is `frontend/Desugar.scala`, `I` is `frontend/info/implementation`, `G` is `antlr4/GobraParser.g4`.

**What there is.** `pkgInvariant A` and `dup pkgInvariant A` before the package clause of a file; `friendPkg "path" A` after it;
`importRequires A` before an import (`G:34-52`). Before a group, `importRequires` is a parser error unless the group has one import
without its own (`frontend/ParseTreeTranslator.scala:2437-2454`). There is no `initEnsures` in this version.
`friendPkg` and `importRequires` are `type_error` without `--experimentalFriendClauses`, at the first friend clause
(`I/typing/ProgramTyping.scala:21`) and at the import (`I/typing/ImportTyping.scala:26`). With `old` in any of the three, `type_error` at the
clause, or at the expression after `importRequires` (`ProgramTyping.scala:126`).

**When an invariant is established, and by what.** Never by being written down. For the verified package Gobra makes these
functions without arguments (`D:3590-3616`), and all have to be proved:

| Obligation | requires | body | ensures | id |
|---|---|---|---|---|
| each `dup` invariant `A` (`D:3620`) | `A` | - | `A`, `A` | `postcondition_error` at `A` |
| each file (`D:3803-3908`) | its `importRequires`; the invariants of imports | see below | the invariants of imports; the file's own invariants, `dup` or not; its friend clauses | as in any function, and it has to terminate |
| each import with an `importRequires` or a friend clause for this package (`D:3709`) | the friend clauses of the import for this package | - | every `importRequires` for it, of all files | `import_pre_error` |
| `func main` of a package `main` (`D:3758`) | the invariants of all packages, this one and those imported directly or not | - | what `main` requires | `main_pre_error` |

"The invariants of imports" are those without `dup`, of the packages that *any file of the package* imports directly, each package once.

**The body for a file**, in this order: permission to its `@` variables with zero values; the declarations in source order, where a
variable without `@` is a constant whose value is *assumed*; the invariants of the imports are given up and taken
back, since other files run in between; the body of `init`, at most one. A file sees none of the globals of the other files as initialized.

**What an importer may assume.** During its own initialization, the invariants without `dup` of its direct imports, and it has to give them
back. In `main`, what follows from the third column. Anywhere else nothing: a function that wants an invariant of another
package has to require it. That the import establishes its invariant is not checked again (`D:3581-3585`).

**`dup`** says that the assertion can be given away and kept: `A` implies `A && A`. So a `dup` invariant can hold only wildcard
permissions, or none. An importer never gets it, not even during initialization (`D:3813`, `getNonDupPkgInvariants`).

**`openDupPkgInv`** adds the `dup` invariants of *its own* package, of all files, to the state (`D:4340`). Nothing is given back, and it can be
used again. It is ghost. An invariant without `dup` cannot be opened. No `dup` invariant: nothing happens.

**Why that is no circle.** `openDupPkgInv` may not run before the invariant holds. Code that may run during initialization is that
of `init`, of a function with `mayInit`, and of an initializer (`I/resolution/Enclosing.scala:100`). In it these are `type_error`:

- `openDupPkgInv` (`I/typing/ghost/GhostStmtTyping.scala:33`);
- a call of a function or method of the same package that is neither `mayInit` nor pure (`I/typing/ExprTyping.scala:320`);
- a call of a closure (`:327`), and of an interface method if the type of the receiver is an interface of this package (`:293`);
- a value of a type of this package where an interface, or any type, of another package is wanted (`I/property/Assignability.scala:41`), but for
  `var _ T = e` (`I/typing/MemberTyping.scala:52`).

`mayInit` is an error on a pure function (`GhostMemberTyping.scala:68`) and on an interface method (`TypeTyping.scala:70`).

**Order.** Imports in a circle are an error at the import (`frontend/info/Info.scala:86-93`), so there is always an order, and an import is
initialized before the package. In a diamond, `A` imports `B` and `C`, and both import `D`: `D` is one package, initialized once. `B` and `C` each borrow `D`'s invariant
and give it back. `A` gets those of `B` and `C`, and `D`'s only if it imports `D` itself. `main` has all four, each once.
Within a file a global has to be declared after those that it depends on, also through functions, else `type_error`
at the declaration (`ProgramTyping.scala:56`). Files are independent of each other.

## What we do with them

- **All obligations of the table are functions of the program**, so a package is proved only with all of them. One that cannot
  be lowered refuses the package.
- **`main` was not checked at all**: a `requires` that can hold but that nobody establishes, such as `requires p()` for a pure `p` without a
  body, was proved. (`requires false` was undecided: no input satisfies it.) The package lane and the
  raw lanes now refuse a `main` that requires something, and the shared path has the obligation `main.main.requires`. Upstream assumes
  the invariants without `dup` of all packages there. We assume nothing: a package with an invariant, an `init` or a global
  variable is refused, imported or not, until they have obligations of their own.
- **`openDupPkgInv` depends on the obligations** of its package by name, so a function that opens is proved only if they are. That is
  stricter than Gobra, which reports them side by side; the errors are the same.
- **An import's invariant is shown again.** Where one is assumed, the import's obligations are in the program too, with `Imported`. Gobra trusts them.
- **Undecided:** `friendPkg`, and with it an `importRequires` that is not trivial; `init`; a file with a global variable after its types were checked,
  as nobody lowers them yet; an invariant with an `@` variable, for the same reason.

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
