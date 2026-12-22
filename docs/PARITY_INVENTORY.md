# What of Gobra is still missing

Measured on 22 December 2026 with verifier commit `4a6271f` against Gobra v26.09
(`d2c5af5450540c502855e53f4a5af1ba7630c41f`). Every upstream regression file was
submitted once, unmodified, with a five second limit. Files that need Gobra flags
the replay does not have were refused without being read. Expected outcomes come
only from the files' own `ExpectedOutput` annotations.

| | Files |
|---|--:|
| `.gobra` files under `regressions` | 1201 |
| marked `IgnoreFile` upstream | 19 |
| active | 1182 |
| **matched** | **52** |
| decided, but not matched | 1 |
| refused: unsupported source | 1028 |
| refused: needs Gobra flags the replay does not have | 101 |

None of the 53 decided files was wrongly proved, and none crashed the verifier. That is a
measurement of these files, not a soundness argument.

Of the 52, 40 are pinned in the four suites. (The suites have 51 rows: 41 are
upstream files, one of them pinned twice, and 10 are native adaptations.) The
other 12 match but are not pinned, so nothing yet protects them.

The one disagreement is `features/global_consts/global-const-7`. The file is
rejected, as it should be, but a constant cycle is reported as four diagnostics
where upstream has three.

## Behaviour outside the regression files

**At the time of the survey the command did not read `.gobra` files.** It proved
annotated Go packages with a locked manifest, and only the test tool
`goproof-parity` reached the raw loader. Since then `goproof-native raw` verifies
one Gobra file; `raw-cli/CONTRACT.md` states what it does.

Measured with the built command:

| Historical `goproof` | `goproof-native` |
|---|---|
| `check`, `gate`, `lock`, `doctor`, `version` | present |
| `setup`, `uninstall` | refused, exit 2: there is no toolchain |
| `-precision full`, `-mode enforce`, `-overflow=true` | accepted, the only values |
| other values of those three | refused, exit 2 |
| `-cache`, `-work`, `-home`, `-toolchain` | refused, exit 2 |
| `-package-timeout`, `-deadline` | refused; `-solve-timeout`, at most one minute |
| `-heap-mb`, `-nice`, `-jobs`, `-max-load-per-cpu` | refused, exit 2 |
| `-goos`, `-goarch` for another target | refused, exit 2: host target only |

Nothing is silently ignored. Not covered here: Gobra's own command line, its
configuration files, and the 75 files of its other test resource directories
(`same_package`, `gobra_config`, `better_errors`, `stats_collector`,
`unimplemented_go`).

## Self-proof backlog, kept separate

These are tasks, not evidence. The verifier proving its own guards says nothing
about whether the verifier is sound.

- Five guard predicates in `internal/guard` are proved.
- `linear.go`, `opaque.go`, `prove.go` and `slices.go` still compare the solver's
  status directly in 15 places. Some only choose a message; each needs reading
  before it is moved behind the proved mapping.
- Not proved: the encoders, the front end, the fraction arithmetic, the lanes
  that call the guards, and the solver.

None of this blocks parity work, and parity results do not certify it.

## Next gap

Integer loops with `if`, `break`, `continue` and labels were chosen, as ordinary
Go that needs no new type, heap or ghost feature. They are now supported; see
`parity-loops/README.md`. A second survey with the same files and method gives
71 matches instead of 52. The 19 new ones are exactly that corpus, no earlier
match was lost, and no file that upstream rejects was proved. A third, after plain
`int` functions without a loop were admitted, gives 75. The tables here are from
the first survey. The larger families are further away:
sequences, sets and multisets account for the most refused files but have no Go
counterpart, and imports need multi-package loading.

## Every family

"Other decision" is a decided outcome that does not match.

| Family | Files | Ignored | Verified | Fails | Type error | Matched | Other decision | Refused |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| features/arrays | 64 | 0 | 24 | 12 | 28 | 11 | 0 | 53 |
| features/fractional_permissions | 21 | 0 | 7 | 11 | 3 | 10 | 0 | 11 |
| features/loops | 39 | 0 | 18 | 10 | 11 | 6 | 0 | 33 |
| features/integers | 20 | 0 | 4 | 1 | 15 | 6 | 0 | 14 |
| examples/evaluation | 42 | 8 | 11 | 23 | 0 | 3 | 0 | 31 |
| features/global_consts | 10 | 0 | 3 | 2 | 5 | 3 | 1 | 6 |
| features/overflow_checks | 3 | 0 | 0 | 3 | 0 | 3 | 0 | 0 |
| features/backends | 4 | 0 | 0 | 4 | 0 | 2 | 0 | 2 |
| issues | 190 | 0 | 134 | 20 | 36 | 1 | 0 | 189 |
| features/slices | 37 | 0 | 16 | 10 | 11 | 1 | 0 | 36 |
| features/quantifiers | 36 | 8 | 13 | 0 | 15 | 1 | 0 | 27 |
| features/no_semicolons | 21 | 0 | 13 | 7 | 1 | 1 | 0 | 20 |
| examples/tutorial-examples | 14 | 0 | 14 | 0 | 0 | 1 | 0 | 13 |
| features/structs | 10 | 0 | 6 | 4 | 0 | 1 | 0 | 9 |
| features/purefuncs | 7 | 0 | 4 | 3 | 0 | 1 | 0 | 6 |
| features/defer | 5 | 0 | 3 | 2 | 0 | 1 | 0 | 4 |
| features/multisets | 88 | 0 | 15 | 23 | 50 | 0 | 0 | 88 |
| features/sets | 78 | 0 | 14 | 23 | 41 | 0 | 0 | 78 |
| features/sequences | 74 | 0 | 15 | 17 | 42 | 0 | 0 | 74 |
| features/import | 71 | 0 | 44 | 3 | 24 | 0 | 0 | 71 |
| features/interfaces | 37 | 0 | 22 | 7 | 8 | 0 | 0 | 37 |
| features/channels | 22 | 0 | 10 | 6 | 6 | 0 | 0 | 22 |
| features/closures | 18 | 0 | 12 | 3 | 3 | 0 | 0 | 18 |
| features/ghost_pointer | 18 | 0 | 1 | 6 | 11 | 0 | 0 | 18 |
| features/assign-such-that | 16 | 0 | 3 | 2 | 11 | 0 | 0 | 16 |
| features/globals | 16 | 0 | 4 | 3 | 9 | 0 | 0 | 16 |
| features/defunc | 14 | 0 | 9 | 3 | 2 | 0 | 0 | 14 |
| features/ghost_type | 13 | 0 | 0 | 5 | 8 | 0 | 0 | 13 |
| features/hyper_properties | 13 | 0 | 7 | 1 | 5 | 0 | 0 | 13 |
| features/opaque | 13 | 0 | 1 | 3 | 9 | 0 | 0 | 13 |
| features/ghost_field | 11 | 0 | 1 | 5 | 5 | 0 | 0 | 11 |
| features/options | 11 | 0 | 4 | 4 | 3 | 0 | 0 | 11 |
| features/strings | 11 | 0 | 4 | 4 | 3 | 0 | 0 | 11 |
| features/assertby | 10 | 0 | 0 | 4 | 6 | 0 | 0 | 10 |
| features/maps | 10 | 0 | 4 | 4 | 2 | 0 | 0 | 10 |
| features/termination | 10 | 0 | 4 | 4 | 2 | 0 | 0 | 10 |
| features/adts | 9 | 0 | 7 | 1 | 1 | 0 | 0 | 9 |
| features/domains | 9 | 0 | 2 | 3 | 4 | 0 | 0 | 9 |
| features/builtin | 8 | 2 | 2 | 2 | 2 | 0 | 0 | 6 |
| features/atomicsAndInvariants | 7 | 0 | 4 | 1 | 2 | 0 | 0 | 7 |
| examples/(single files) | 6 | 0 | 4 | 2 | 0 | 0 | 0 | 6 |
| features/errors | 6 | 0 | 4 | 0 | 2 | 0 | 0 | 6 |
| features/ghost_members | 6 | 0 | 3 | 0 | 3 | 0 | 0 | 6 |
| examples/tour | 5 | 0 | 5 | 0 | 0 | 0 | 0 | 5 |
| features/stubs | 5 | 0 | 4 | 0 | 1 | 0 | 0 | 5 |
| features/asserting | 4 | 0 | 1 | 2 | 1 | 0 | 0 | 4 |
| features/go_routines | 4 | 0 | 1 | 2 | 1 | 0 | 0 | 4 |
| features/predicates | 4 | 0 | 0 | 3 | 1 | 0 | 0 | 4 |
| features/wands | 4 | 0 | 3 | 1 | 0 | 0 | 0 | 4 |
| features/(single files) | 3 | 0 | 2 | 1 | 0 | 0 | 0 | 3 |
| features/blank_identifier | 3 | 0 | 1 | 0 | 2 | 0 | 0 | 3 |
| features/floats | 3 | 0 | 1 | 1 | 1 | 0 | 0 | 3 |
| features/header_only | 3 | 1 | 1 | 1 | 0 | 0 | 0 | 2 |
| features/let | 3 | 0 | 1 | 0 | 2 | 0 | 0 | 3 |
| features/make_and_new | 3 | 0 | 1 | 1 | 1 | 0 | 0 | 3 |
| features/refute | 3 | 0 | 1 | 1 | 1 | 0 | 0 | 3 |
| features/ternary_operator | 3 | 0 | 2 | 0 | 1 | 0 | 0 | 3 |
| features/variadic | 3 | 0 | 1 | 1 | 1 | 0 | 0 | 3 |
| features/conversion | 2 | 0 | 1 | 0 | 1 | 0 | 0 | 2 |
| features/iota | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| features/labels | 2 | 0 | 0 | 0 | 2 | 0 | 0 | 2 |
| features/outline | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 2 |
| features/runes | 2 | 0 | 2 | 0 | 0 | 0 | 0 | 2 |
| features/switch | 2 | 0 | 1 | 0 | 1 | 0 | 0 | 2 |
| features/trusted | 2 | 0 | 0 | 2 | 0 | 0 | 0 | 2 |
| features/assume | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| features/backendAnnotations | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| features/functions | 1 | 0 | 0 | 0 | 1 | 0 | 0 | 1 |
| features/go_programs | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| features/preserves | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 |
| features/zero_sized_equality | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| **Total** | 1201 | 19 | 503 | 272 | 407 | 52 | 1 | 1129 |
