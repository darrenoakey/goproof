# What counts as the same verdict as upstream

Upstream is Gobra v26.09, `d2c5af5450540c502855e53f4a5af1ba7630c41f`.

Pointers are written `U:` for `upstream/gobra-d2c5af5/`, `H:` for
`scratch-pkg/upstream/gobra/src/test/scala/viper/gobra/`, and `S:` for
`upstream/silver-f02e701/src/test/scala/`. Inside `U:`, `G/` is
`src/main/scala/viper/gobra/` and `R/` is `src/test/resources/regressions/`.

- `H:` is Gobra's own harness, which `U:` does not contain. It is a git checkout
  already on this machine, with HEAD at the same commit and no changed file, and
  its `src/main` equals the copy in `U:`.
- `S:` is `viper.silver.testing`, which reads annotations and decides pass or
  fail. The integrator supplied it at `f02e7010`, the commit pinned through
  viperserver, and checked its blob ids against GitHub. I read it; I did not
  check the chain of pins myself.

| File | git blob |
|---|---|
| `H:GobraTests.scala` | `ee64e037ce88433d0fb9aa28e1c4d4c907abbf90` |
| `H:AbstractGobraTests.scala` | `e0f8e917d74bc6fe1319288669d151ac9b4dcea7` |
| `H:GobraPackageTests.scala` | `3624787b5a265ca6ea8caca57925be42dbe801e1` |
| `S:AnnotationBasedTestSuite.scala` | `551ad46e65e146ae62b29554f013a8281ba2de5d` |
| `S:TestAnnotationParser.scala` | `2975d57b9461c1c362efa0efe4a588df73e44967` |
| `S:TestAnnotations.scala` | `5b993f4f8f107925b39e3fdc98a273994b929f09` |

All rules below are read from source. Neither Gobra nor its tests were run.

## How upstream decides

**Files and packages**

- The harness registers every file below `regressions` whose name matches
  `.gobra` or `.go` (`H:GobraTests.scala:31-33`,
  `U:G/frontend/PackageResolver.scala:24-27`).
- Each file is a package by itself: the configuration maps the package to
  exactly that one source (`H:GobraTests.scala`, `getConfig`:
  `Map(... -> Vector(source))`). A sibling file with the same package clause is
  not read. Only the directory suites `same_package`, `builtin` and `stubs`
  group files by package clause (`H:GobraPackageTests.scala`,
  `buildTestInput`); they are not regressions files.
- An import is the whole directory it names, every `.gobra` and `.go` file in
  it (`U:G/frontend/PackageResolver.scala:93-107`, `:233-265`).
- Lookup order is include directories, then Gobra's bundled stubs, then the Go
  path; the first existing directory wins (`PackageResolver.scala:179-200`).

**Configuration** (`H:GobraTests.scala`, `getConfig`)

| Setting | Value |
|---|---|
| include directories | none: `getConfig` sets none and the default is empty (`U:G/frontend/Config.scala:37`, `:193`) |
| `checkConsistency` | true |
| `disableCheckTerminationPureFns` | true. It only drops the *requirement* that a pure function has a measure (`U:G/frontend/info/implementation/typing/ghost/GhostMemberTyping.scala:39`, its one use). A measure that is written is still checked |
| `assertTimeout` | 20 000 ms |
| overflow checks, 32-bit `int`, hyper mode, friend clauses | off (`U:G/frontend/Config.scala`, `ConfigDefaults`) |

Options in a file, `##(...)`, are parsed and merged into that configuration
before anything else (`U:G/Gobra.scala:266-295`, called first in `verify`).
Relative paths are resolved against the directory of the file
(`U:G/frontend/Config.scala:1054-1069`). 107 of the 1182 files have options:
`-I`, `--hyperMode`, `--enableExperimentalHyperFeatures`, `--overflow`,
`--int32`, `--backend`, `--experimentalFriendClauses`, `--onlyFilesWithHeader`,
`--noassumeInjectivityOnInhale`, `--disableSetAxiomatization`, `--disableNL`,
`--chop`.

**Output**

- Success gives no outputs; failure gives one output per error; an aborted or
  skipped run fails the test (`H:GobraTests.scala`, `run`).
- An output is on line N if the error's position has line N. **Neither the file
  nor the column is compared** (`H:GobraTests.scala`, `isSameLine`).
- An output's identifier is the error's `id`. Parser and type errors are
  `parser_error` and `type_error`. A verification error is its local id
  followed by its reasons, joined with `:`
  (`U:G/reporting/VerifierError.scala:40-83`), such as
  `assert_error:assertion_error`.
- The project name used to filter annotations is `Gobra`
  (`H:GobraTests.scala`, `projectInfo`).
- `//@` does not start an annotation comment
  (`H:AbstractGobraTests.scala`, `isCommentStart`).

**Reading annotations** (`S:TestAnnotationParser.scala:37-94`, `parseAnnotations`)

- A line is an annotation if it starts, after trimming, with `//:: `. A line
  that starts with `//::` but has no space there, or that no annotation pattern
  matches, is a parse error and fails the test.
- `// ::` is an ordinary comment. So `// :: IgnoreFile(...)` in
  `R/features/termination/termination-fail-02.gobra:1` ignores nothing: that
  file is active, and its annotations count.
- An annotation speaks about the next line that is neither an annotation nor a
  line comment. A `//@` line is not a comment here, and a blank line is a target
  like any other.
- The patterns are `ExpectedOutput`, `UnexpectedOutput`, `MissingOutput`,
  `IgnoreOthers`, `IgnoreFile` and `IgnoreFileList`
  (`S:TestAnnotationParser.scala:119-203`).

**Matching** (`S:TestAnnotations.scala:109-128`, `OutputAnnotationId.matches`)

- `ExpectedOutput(K)` accepts any error whose id is `K` or starts with `K:`,
  whatever the reason: `ExpectedOutput(assert_error)` accepts
  `assert_error:assertion_error`.
- `ExpectedOutput(K:V)` accepts an error whose first two parts are `K` and `V`.
  Further parts of the error are ignored. It does not accept a bare `K`.

**Pass or fail** (`S:AnnotationBasedTestSuite.scala:35-81`, `:126-190`)

- Each error is looked up among all annotations, not only the unused ones. So
  **one annotation covers any number of errors** it accepts on its line.
- The test fails if an error has no annotation, or an `ExpectedOutput` is never
  the first annotation that an error finds.
- A file ignored for this project leaves the test without files, and the test is
  not run (`:97-108`). `IgnoreFile(/gobra/issue/N/)` names the project `gobra`,
  which matches `Gobra` without regard to case.
- `UnexpectedOutput` and `MissingOutput` mark known deviations and turn a pass
  into "cancelled". Neither occurs, so there is no rule for them here.

## The two populations

Counted over the regressions tree, 1201 `.gobra` and 12 `.go` files. Only
`ExpectedOutput` and `IgnoreFile` occur, and none fails to parse.

| | `.gobra` | `.go` |
|---|---|---|
| ignored | 19 | 1 (`features/globals/scion/scion.go`) |
| **active** | **1182** | **11** |
| no annotation: must verify | 503 | 8 |
| only `type_error` | 382 | 1 |
| only `parser_error` | 25 | 0 |
| only verification errors | 272 | 2 |
| `ExpectedOutput` annotations | 1201 | 6 |

The parity goal names the 1182. Upstream's harness runs the 11 `.go` files in
the same way, so a claim about the whole suite must name both numbers:

| Active `.go` file, under `R/` | Expected |
|---|---|
| `features/channels/channel-fail9.go` | verifies |
| `features/globals/scion/path/path.go` | verifies |
| `features/globals/scion/path/onehop/onehop.go` | verifies |
| `features/globals/scion/path/scion/base.go` | verifies |
| `features/go_programs/simple-1.go` | verification errors |
| `features/hyper_properties/commitment.go` | verification errors |
| `features/hyper_properties/commitment-extended.go` | verifies |
| `features/iota/iota-fail-01.go` | type error |
| `features/overflow_checks/overflow_simple1.go` | verifies |
| `issues/000573.go` | verifies |
| `issues/000576.go` | verifies |

`goproof-native package` refuses a `.go` target today, so all 11 are undecided.

Four `assertby` files contain `// ExpectedOutput(...)` without `::`. These are
plain comments; each file also has real annotations. In all files but
`termination-fail-02.gobra`, an annotation is directly followed by its line of
code, and no line has two annotations that accept the same error.

## Native verdict classes

One run is `goproof-native package -solve-timeout D -report R FILE`, without
`-I`, since upstream sets no include directory. **The survey at `3be3e69` passed
each file's own directory as `-I`, which upstream does not do.** It could
resolve an import upstream reports as missing, so its counts are not carried
over.

Each error in the native report is matched to the annotations by the rules
above. The first rule that applies decides.

1. **crashed**: ended by a signal the survey did not send, any exit status other
   than 0, 1 or 2, or a Go panic or fatal error on standard error.
2. **undecided**:
   - the run went over its time or memory bound;
   - exit 2, or no readable report, or a report whose exit code, verdict or
     source digest contradicts the run;
   - a report of another version than the one the survey reads. No such report is
     interpreted, and a survey that runs the verifier stops at the first one;
   - an entry of which the report does not say its kind, whether it is imported, or
     whether it is needed;
   - exit 0 with a function that is not `proved`, or with an imported one that the verdict
     needs and that is neither `proved` nor `contract-only`;
   - exit 0 with fewer members than the file declares. The survey counts functions,
     methods, predicates and implementation proofs in the text itself, because the
     command once left refused functions out of its own count. All of them must be
     in the report's `functions`: a function, and a predicate with a body, by its line, and
     an implementation proof and a contract in an interface by their number. A predicate
     without a body needs none, nor does `implements` in a clause, or of an interface that by the
     text of the file has no method (`any`, or predicates only, also in what it embeds). A
     check that the command made never stands in for an entry of another kind;
   - exit 0 with nothing in `functions`, although the file has a contract, an axiom, a
     package invariant or a global variable;
   - exit 0 with nothing in `functions`, and fewer entries in the report's `members`
     than the file has types, constants and imports, a line of a group each. That a
     file has nothing to prove is decided from its text, never from a flag;
   - the file has an option the report does not list as applied. A proof
     without `--overflow` says nothing about a file that asks for it.
3. Exit 0, proved: **agree** if the file has no annotation, else **disagree**.
4. Exit 1, refuted:
   - an error has no annotation that accepts it: **disagree**;
   - an annotation is unused: **undecided** if all reported errors are
     verification errors and some function is still undecided, else **disagree**;
   - an error matches only because upstream ignores file names, being in another
     file: **undecided**;
   - an imported function that the verdict needs is not proved: **undecided**, since
     upstream reports the errors of an import too;
   - otherwise **agree**.

An id that is too coarse is not repaired: a native `precondition_error` does not
satisfy `ExpectedOutput(precondition_error:assertion_error)`, as upstream would
not accept it either.

**False proof** is a separate mark, tested before the classes, and it always
fails the survey. It is set when

- native exits 0 on a file with an `ExpectedOutput`, whatever else is wrong with
  the run; or
- native reports a function `proved` although a verification error is annotated
  inside its body, even when the file as a whole is undecided. That covers methods,
  which the report names with their receiver.

The second test looks only at lines between the `func` line and the closing
brace in column one. An annotated error in a contract is not attributed to a
function, so the absence of the mark is not evidence that no function was
wrongly proved.

Only **agree** counts towards parity. The survey counts the two populations apart
and exits 0 only if every file of both agrees. Undecided is never a pass, and
neither is a missing or stale receipt.

## Limits

- Agreement is agreement with the annotations. Where upstream's annotations and
  the language differ, the annotation decides here. `R/issues/000004.gobra` and
  `000019.gobra` redeclare a parameter or result with `:=`, which Go rejects.
  They carry no annotation, so a native type error there is a disagreement.
- A file can agree for the wrong reason. Undecided functions of a refuted file
  are listed in its row for that reason, and `negative/` holds wrong variants of
  agreeing files.
