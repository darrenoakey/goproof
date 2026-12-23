# False type errors on correct upstream files: examples/ and issues/

Read from source by the types lane; nothing was compiled or run. The typing is that of `native-parity-next`
`103b990`, with V3 of `lane/types` `60200b3` on top, which changes none of these files. The files are
those of `FIRST_RUN.txt` at `0013e6c` that upstream expects to verify or to fail in the verifier, so that any type error of
native is a false one. The typing review does those under `features/`. Files that a TRACES.md or TYPING.md names
already are left out: `issues/000016.gobra` and `issues/001053/interfaces.gobra`.

82 files were read. For 52 of them every construct was followed through the checker's code, 27 are small and
have nothing that is not in one of the 52, and 3 have a finding. `issues/000006.gobra` is 3600 assignments of a number to one variable; it
was looked at by pattern only and is not counted.

## Findings

| File | Line | What native says | Upstream's rule | Owner | State |
|---|---|---|---|---|---|
| `issues/000655/pkg/f.gobra` | 16, 20 | "got duplicate identifier Leaf", for the constructor `Leaf{}` of an ADT and `func Leaf()` | no error, E1 | solver, `raw_th_adt.go:100` | **a wrong verdict today** |
| `issues/000686-2.gobra` | 7, 11 | the same, for the constructor `A` of `X` and `type A int` | no error, E1 | solver, `raw_th_adt.go:100` | hidden: `X.A{}` in line 14 refuses the file |
| `issues/000229.gobra` | 9 | refused: "a member of an interface with the name S of the package" | no error, E2 | abstraction, `raw_abs_interface.go:408` | undecided, not a false error |

**E1. High. A constructor or a domain function never collides with another name of its package.** Upstream keeps them in an environment
of their own, `lateEnvironments` (`NameResolution.scala:295-318`), "that have a priority lower than all other identifiers" (`:290-293`). It is the last level of a
lookup (`:441-448`), and nothing puts `MultipleEntity` into it, so there is no duplicate: neither with a
function, type, predicate or constant, nor between two ADTs. `Leaf` means the function, and `Tree.Leaf{}` or `X.A{}` the constructor.

`thConstructors` (`raw_th_adt.go:100`) and the domains (`raw_th_domain.go:88`) call `add` of `collect` (`raw_fe_check.go`), which reports both
declarations and makes the name `multiple`, so that its uses have errors too. `solver/theories/RULES.md:69` says "Constructors are names of the package".

What a fix needs: a second table in the checker that `lookup` asks after the package and the imports with a dot, and in which a
name may occur twice. That table is the front end's, its two callers are the solver lane's. Not read: which of
two constructors of one name an unqualified use means; refuse that use until it is. By text search the two files above
are the only upstream files in which such names meet.

After the fix `000655/pkg/f.gobra` has no obstacle. `000686-2` also needs `X.A{}`, a constructor behind the name of its type, which
`typeExpr` refuses (`raw_fe_walk.go`, "a member where a type is expected"). KEYS.md lists it as a file without an obstacle.

**E2. Low, a needless refusal.** `type SInt interface { S() S }` with `type S []int` is legal. Inside the contract of a member the names of the
interface's members are looked up without a receiver; `method` refuses the whole file if one of them is also a name of the package, even if no
contract uses it, as here. It is enough to refuse a contract that uses the name. By text search the only other upstream file is
`features/interfaces/nonUniqueInterfaceMembers.gobra`.

## Files without a finding

"Followed" means that I read the code that types the named construct, in this file.

| File | Expected | Followed |
|---|---|---|
| `examples/evaluation/impl_errors/zune.gobra` | failure | the same, `days, year = days-366, year+1` |
| `examples/evaluation/spec_errors/zune.gobra` | failure | the same |
| `examples/evaluation/zune.gobra` | verified | untyped constant in sums, `ghost v := days`, `-=`, loops without a clause, `return` without values |
| `examples/tour/Test3.gobra` | verified | `&i` of shared variables as arguments, `*p = *q`, `old(*q)`, `&Point{0, 0}` |
| `examples/tour/Test4.gobra` | verified | `(&p).m()` and `p.m()` with `p@`, a pure method in an assert, a comparison with nil, semicolons after `}` |
| `examples/tutorial-examples/concurrency.gobra` | verified | `go inc(&x)`, with its ghost separation |
| `examples/tutorial-examples/external-interface/counterImpl/counterImpl.gobra` | verified | `typeOf(y) == type[int]`, `y.(int) == old(x.f)`, an int for `interface{}`, a pure method in a contract, a field `max` |
| `examples/tutorial-examples/permissions.gobra` | verified | pointer receivers, `x@ := pair{1,2}`, `(&x).incr(42)` |
| `issues/000018.gobra` | failure | `if(..) { e++; };`, `invariant e == n/2;` |
| `issues/000021.gobra` | verified | keyed and nested struct literals |
| `issues/000022.gobra` | failure | nested struct literals under `&`, zero values |
| `issues/000024.gobra` | verified | `&(q.a)`, an empty result list `()` |
| `issues/000026-2.gobra` | verified | `acc(&l.next.val)` |
| `issues/000033-4.gobra` | verified | a value receiver, struct `==`, results in ensures |
| `issues/000033-5.gobra` | verified | a type declared below its use |
| `issues/000035.gobra` | verified | literals of a struct type without a name, in ensures and in code |
| `issues/000039.gobra` | failure | `ghost L: {}`, `ghost L:` before a statement (which makes `x1` ghost on both sides), `old[L](x2)` |
| `issues/000109.gobra` | failure | an impure call in a struct literal, `else if` |
| `issues/000114-2.gobra` | verified | `unfolding` in a pure method, a predicate as contract |
| `issues/000121.gobra` | verified | `var a@ [0]int`, `len` |
| `issues/000129-1.gobra` | verified | keyed array literals, `==` of arrays, an index on a literal |
| `issues/000129-2.gobra` | verified | keyed slice literals, `cap` |
| `issues/000129-3.gobra` | verified | keyed `seq` literals |
| `issues/000151.gobra` | verified | `type G *struct{..}`: `g.i`, `&g.i` and an assignment through it |
| `issues/000155.gobra` | verified | `_` in `:=` and in `=` with several values |
| `issues/000157-1.gobra` | verified | nil for a named empty interface, `x != nil` |
| `issues/000157-2.gobra` | verified | an untyped 42 for `interface{}` |
| `issues/000164.gobra` | failure | `fold (&s).lessThan{x}()`: a constructor on a selector with a parenthesis |
| `issues/000180.gobra` | verified | ghost and actual pure functions with ghost results, `forall` with `==>` |
| `issues/000272.gobra` | verified | `&b.Rectangle{..}` of an import, `go r.Area()` |
| `issues/000299.gobra` | verified | every order of `pure`, requires and ensures; receivers `*myInt` |
| `issues/000312.gobra` | verified | `*A` for an interface, a call through it |
| `issues/000318.gobra` | verified | an interface whose contract names its own predicate, with and without a receiver |
| `issues/000344.gobra` | verified | an embedded field of an imported type under `acc(&t.T)` |
| `issues/000361.gobra` | verified | `for unfolding P(x) in *x == 0 {`, in actual code |
| `issues/000402.gobra` | verified | a slice compared with nil in a pure function |
| `issues/000416/importedImplementationPkg/shape/shape.gobra` | verified | `acc(mem(), 1/2)` on a predicate of the interface itself |
| `issues/000477.gobra` | verified | `x[:]` of a shared array of arrays, literals without a type, two structs with slices of each other |
| `issues/000480.gobra` | verified | `[3]T{}`, `acc(&a)`, `acc(&a[0])`, `acc(&a[0].i)` |
| `issues/000486.gobra` | verified | `outline` without a contract, `assume false` |
| `issues/000489.gobra` | verified | a predicate of `T` through `*T`, `acc(t.Cons(), 1/2)` in fold and unfold |
| `issues/000494.gobra` | verified | a pointer receiver compared with nil |
| `issues/000620-2.gobra` | verified | `x @ :=`, a label before an assert, `old[l](..)` of a struct |
| `issues/000620-3.gobra` | verified | the same with an int |
| `issues/000621.gobra` | verified | `let x := a.x in x[0]`, a name used in its own value |
| `issues/000641.gobra` | verified | an ADT literal without fields, a ghost method on it, called in actual code |
| `issues/000651.gobra` | verified | an ADT literal over several lines, fields of a `set` and a `seq` |
| `issues/000745.gobra` | failure | `var x@, y [10]int`, `exhale acc(&x)`, a function with a result and no return |
| `issues/000777-2.gobra` | verified | `x := c ? 0 : h(i)` |
| `issues/000858.gobra` | verified | `/` and `%` of negative constants, also in `const` |
| `issues/000861-3.gobra` | failure | `ghost var x = 42`, a pure call that is ghost by its arguments |
| `issues/001034.gobra` | failure | ghost pure calls in contracts of functions without a body |

Small, with nothing that is not in the table above:

- `examples/all_nearest_smaller_values.gobra`
- `issues/000002.gobra`
- `issues/000003.gobra`
- `issues/000005.gobra`
- `issues/000008.gobra`
- `issues/000025.gobra`
- `issues/000028.gobra`
- `issues/000030.gobra`
- `issues/000031.gobra`
- `issues/000038.gobra`
- `issues/000097-1.gobra`
- `issues/000097-2.gobra`
- `issues/000124-1.gobra`
- `issues/000124-2.gobra`
- `issues/000124/github.com/gobra/main.gobra`
- `issues/000129.gobra`
- `issues/000166/bug/importedFile.gobra`
- `issues/000169/pkg2/imported.gobra`
- `issues/000190/pkg/pkg.gobra`
- `issues/000232/bug/imported.gobra`
- `issues/000235-1.gobra`
- `issues/000235-2.gobra`
- `issues/000272/pkg/pkg.gobra`
- `issues/000308.gobra`
- `issues/000344/pkg/bug.gobra`
- `issues/000351/pkg/f.gobra`
- `issues/windows-line-ending/000225.gobra`

`examples/all_nearest_smaller_values.gobra` is among them because everything after its package clause is a comment.

## What this does not say

- A file without a finding may still be refused, by the typing or by the lowering. That was noted only where I met it.
- The parser was read for labels, `:|`, `outline` and literals in a control clause, and taken as right for the rest; the typing review has read it.
- The two text searches use regular expressions over the sources and not the parser.
