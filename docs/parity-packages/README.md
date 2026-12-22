# Packages of several files, imports, constants and calls: pinned

Twenty-one unmodified Gobra v26.09 cases (commit
`d2c5af5450540c502855e53f4a5af1ba7630c41f`) whose meaning depends on more than
one file: a package split over two files, imports that are file-local, import
qualifiers, and imported constants and functions. Ten should verify, ten are
type errors, one is a verification failure. Expected diagnostics are the
upstream `ExpectedOutput` annotations; files without one follow the upstream
regression convention that no annotation means success.

`manifest.json` pins every file of every case by sha256, including the files
that are imported. `oracle/packages.json` holds 215 generated multi-file
programs with the decision of an oracle (`oracle/package_oracle.py`) that
shares no code with the verifier. The oracle agrees with all 21 pinned rows and
is deterministic: two generations from the default seed are byte-identical.

## Semantics that the verifier has to reproduce

Taken from the upstream source, before any verifier code was written:

- **Package.** All files in one directory with the same package clause form the
  package that is verified (`GobraPackageTests.buildTestInput`). An import
  counts in its own file only (`same_package/file_local_imports`).
- **Name lookup.** Locals first, then the package's own names, then the
  import qualifiers of the file; unqualified (`.`) imports come last. A name
  that the package defines itself is never hidden or disturbed by an
  unqualified import (`no_uniqueness_interference`, `unqualified_import/
  functions/main3`). A name that two unqualified imports define is an error
  only where it is used (`multi_import/main5`, `unqualified_import/functions/
  main2`).
- **Duplicates.** A package-level name defined twice is an error at every
  definition and at every use. Two imports with one qualifier are errors at
  both import lines (`unique_qualifiers`, `multi_import/main2`); two `.` imports
  of the same package are also errors (`multi_import/main4`); two different
  qualifiers for one package are allowed (`multi_import/main1`,
  `unique_qualifiers/main4`).
- **Constants.** Package constants may use other constants declared later in
  the same package (`constant_import/bar: DoesDeclOrderMatter` uses
  `TypedIntConst`), may be typed or untyped, and may be `int` or `bool`.
- **Calls.** A call checks the callee's `requires` and then knows exactly what
  its `ensures` says about the result. This slice handles straight-line
  functions of `int` and `bool` only.

## One native rule that is stricter than Gobra

Gobra trusts the `ensures` of a callee whose package it has already verified or
stubbed. The native verifier proves a caller only if every function it calls is
itself proved, also in an imported package. A caller of a function that was
refuted, or that could not be decided, is **undecided**, never proved. The
oracle has this rule, and 44 of the 215 generated programs exercise it.

## Measured against every upstream regressions file

With `goproof-native package` at the commit this was written, every one of the
1182 active files under `src/test/resources/regressions` of Gobra v26.09 was
submitted once, unmodified, each file alone with its directory as the only
include directory. **Upstream's harness sets no include directory**
(`docs/parity-lanes/review/COMPARISON.md` on `lane/review`), so these counts are
not a comparison under upstream's configuration and must be measured again.
Expected
outcomes come only from each file's own `ExpectedOutput` annotations (19 files
marked `IgnoreFile` upstream are not run). The evidence holds the per-file list
with sha256.

| | Files |
|---|--:|
| run | 1182 |
| decided, agreeing with upstream | 34 |
| · verified, every function proved | 19 |
| · type errors, every annotated site and kind exact | 13 |
| · verification failures, site and kind exact | 2 |
| undecided (unsupported, malformed, or not decided) | 1146 |
| decided, disagreeing with upstream | 2 |
| proved although upstream says the file fails | 0 |
| crashed | 0 |

**At least one agreement was not earned.** The command then answered `proved`
when every function it could lower was proved, even if it had refused others.
In `features/no_semicolons/examples/tour/Test1.gobra` it proved `init` and
refused `max`, `sort` and `client1`. A refused function now leaves the package
undecided. The functions of the other 18 verified files are all of forms that
build could lower, by reading its source.

The two disagreements are `issues/000004.gobra` and `issues/000019.gobra`. Both
use `:=` on a parameter or a named result, which Go rejects and Gobra, by its
source, treats as an assignment. Native keeps the type error, and they are
counted as disagreements, not hidden. `divergences/` pins both files, the four
sites and the reason. Gobra itself was not run: that needs the JVM.

This does not replace the measurement of `raw`. `raw` decides a file with the
lane that fits it, loops, slices, permissions and checked integers among them;
`package` proves straight-line functions with unbounded integers only and
refuses `-overflow`. Of the 34 files `package` decides, most were refused by
`raw` because they import another package. The earlier matrices (82 rows) and
the raw gate (160 cases) are unchanged.

## Boundaries

- The verifier reads nothing outside the directory it is given and the include
  directories named on the command line. Import cycles, missing packages and
  packages with errors are refused, not skipped.
- The oracle is a bounded model. Its agreement shows that the verifier computes
  the same decision on these programs; it is not a proof of the verifier.
- Not in this slice: methods, types beyond `int` and `bool`, `old`, ghost
  parameters, loops inside an imported function, and every other upstream
  import feature (Go stubs, `gobra.json`, builtins).
