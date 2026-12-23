# Cross review by the inventory lane

From reading only: nothing was compiled or run, so each program below is a prediction.
`U:` is `src/main/scala/viper/gobra/` of Gobra v26.09 (`d2c5af5`), `F` is
`internal/nativegobra/front`.

| | Severity | Where | State |
|---|---|---|---|
| V1 | low: the right error on the wrong line | types, `raw_ty_suchthat.go:54-58` | open |
| V2 | low: a wrong error id, not of the reviewed commit | collections, `raw_coll_convert.go:48` | open |
| V3 | low: a correct file is refused | abstraction and types, `tyFromInside` without depths | open |
| V4 | medium: a type error for legal Go and Gobra, older than the reviewed commit | front end, `raw_fe_walk.go`, `method` | open |

## 1. lane/types, `f722503..8901de2`: `var x T :| P`

Read: `raw_ty_suchthat.go`, `raw_ty_statement_test.go`, `own/suchthat.gobra`, `TRACES.md` and the
pins; and what the code calls, as it is at `8901de2`: `thQuantifier`, `thClose`, `thCloseFacts`,
`check`, `defined`, `silently`, `fresh`, `uniqueLocals`, `writes`, and the handlers that record a
point while P is evaluated.

Upstream (`U:translator/encodings/typeless/AssertionEncoding.scala:133-157`) is
`assert exists x' : T :: P[x -> x']; inhale P`. The code does the same.

| Asked | Read |
|---|---|
| a witness is shown first | `check` records the goal before anything is assumed. If `thQuantifier` refuses, `r.err` stops the function. If the goal is literally false the path ends after the point |
| P assumed although the check failed | the path goes on with P, as after Viper's `assert`, but the recorded point keeps the function from being proved |
| the error id | `ViperWriter.scala:422-431` turns every `AssertFailed` of that statement into it, whatever the reason, so rewriting the reasons is right. What is a function application upstream keeps its id, and does here: the precondition of a pure function, `load_error`, a type assertion, a repeated map key |
| the position | V1 |
| only P is known afterwards | `fresh` gives a new value to a name that is new in each round and in each scope. `silently` drops the points of the second evaluation, which were recorded for every value |
| T's bounds | without `--overflow` Gobra states none for integers, and native refuses the sized ones here. The facts that are used are those of `Fresh`, such as the length of an array; that is an axiom upstream (`ExclusiveArrayComponentImpl.scala`, `emb`), so it holds of `x'` too |
| the old value of a hidden `x` | the name is renamed with all its uses; in P it is the new one, as upstream, where `NameResolution.scala:63` declares it |
| several variables, permissions, impure P | a syntax error, and type errors of `condition`, as `GhostStmtTyping.scala:45-49` has them |
| ghost and actual | the entity is ghost, as `NameResolution.scala:66`; ghost separation decides about its uses |
| a loop around it | it writes no variable that the head knows; what is assigned from it is an ordinary assignment, which the head forgets |
| `r.always`, `r.define` | not used here. What the reads in P add is closed over the bound variable by `thCloseFacts` |

### V1. A failure inside P is reported where it is, not where P starts

`ViperWriter.scala:423` gives the `assert` the position of P, and the error is that of the statement.
So also an index out of range inside P is reported at the start of P. Native changes the reason of
such a point and leaves its position, which is that of the index. On one line nobody sees it, since
only lines are compared. All upstream files have P on one line.

```gobra
package p

func f(a [4]int) {
	//:: ExpectedOutput(assign_such_that_error:assign_such_that_no_witness_error)
	var i int :| i != 7 &&
		a[i] == a[0]
}
```

Native reports line 6, upstream line 5. For the survey that is an error without an annotation and an
annotation without an error, so a disagreement, never a false proof. Fix, in the loop at line 54:
`r.points[i].Position = r.at(feUnparen(cond).Pos())`, and the same position in `check` at line 59:
upstream drops the parentheses around P (`ParseTreeTranslator.scala:1120`), so `(` on a line of its
own is not where P starts.

### V2. `seq(s)` without permission has the id of the statement (collections)

Found on the way; it is not in this commit and blocks nothing here. `collSliceToSeq` records its
precondition with `r.defined`, so in an `assert` the id is `assert_error:permission_error`. Upstream has
a function there, and `SliceEncoding.scala:137` gives `load_error:permission_error`, as
`CONVERT.md` says too. The pinned file `features/slices/slice-to-seq-fail1.gobra` shows it:

```gobra
func test1(s []int) {
  //:: ExpectedOutput(load_error:permission_error)
  assert len(seq(s)) == len(s)
}
```

Inside `:|` the wrong prefix also makes it a missing witness. With
`r.check(s, termBool(readable), failure("load_error", "permission_error"), at)` both are right.

**CLEARED at `8901de2`.** V1 can only give a wrong line, for a P of several lines; it should be fixed in
the next commit of the lane.

## 2. lane/abstraction, `433aa3e..69c7cb6`: `raw_abs_interface.go`

Read: the change of that file and its uses (`missing`, `absPairsOf`, `absLast`, `absUndefined`,
`absProofMethod`), `raw_abs_member_test.go`, `controls/embedded-next-to-interface.gobra`; and what it calls:
`method`, `tyMember`, `tyChains`, `tyFromInside`, `tyGhostReceiver`, `absPredicateOf`, `absEmbeds`. Not read: the rest
of the range, which belongs to T61.

Upstream's set for an implementation is `nonAddressableMethodSet` (`U:frontend/info/implementation/resolution/MemberResolution.scala:272-280`):
the methods that `T` declares for `T`, or for `T` and `*T` if the type is `*T`, at depth 0, and what embedded
fields promote, with any receiver but `gpointer`, at the depth of the field. Of two depths the smaller wins
(`AdvancedMemberSet.scala`, `union`); an interface inside an interface counts as one more (`promoteItf`).

| Shape | Upstream | Here |
|---|---|---|
| own method with a receiver that is in the set | own | own |
| own method for `*T`, type `T`, nothing promoted | none | none |
| own method for `*T` or `gpointer[T]`, something promoted behind it | the promoted one; Go has none for `T` | stops, `absNotOwn` |
| promoted method, no interface or predicate of that name inside | the shallowest | the same, `tyChains` |
| `struct{ B; I }`, `I` as deep as the method or less deep | `I`'s, or an error for two | stops |
| the same, `I` deeper | the promoted method | stops: V3 |
| a promoted method whose receiver is `gpointer` | not promoted; a deeper one counts | the same, `tyMember` |
| two methods at one depth | an error at the struct (`TypeTyping.scala:119`) | the same, `tyStructMembers` |
| a predicate of that name inside | it takes part in the same order | stops |
| a struct type without a name | the promoted one | none, so a type error: V4 |

I found no shape in which the wrong method is taken. `tyFromInside` asks for the name at any depth, so nothing with
a method and an interface member of one name comes through. A stop is a panic with `feStop`, and every caller is
below a place that recovers it: `guarded`, `feCheckFile`, `flowLoad`.

### V3. A deeper interface stops a file whose method is clear

```gobra
package p

type I interface {
	m() (r int)
}

type B struct{}

func (b B) m() (r int) {
	return 1
}

type C struct{ I }

type T struct {
	B
	C
}

func call(i I) (r int) {
	r = i.m()
	return r
}

func main() {
	var t T
	x := call(t)
}
```

`m` of `B` is at depth 1 and that of `I` at depth 2, so Go and Gobra take `B`'s. Native stops, in `absMemberOf`
and before it in `tyResolve`; `tySelect` does the same for `t.m()`. It was undecided before this commit too. All
three can ask instead whether the chain of `tyFromInside` is as short as the path of the method or shorter:
the depth of an interface member is at least the length of that chain, so a strictly shorter path is safe.

### V4. A struct type without a name has no promoted methods

```gobra
package p

type I interface {
	m() (r int)
}

type B struct{}

func (b B) m() (r int) {
	return 1
}

func main() {
	var i I = struct{ B }{B{}}
}
```

Go and Gobra accept it: `pastPromotions` starts at a `StructT` as well as at a declared type. `method` returns
nothing unless the type has a name, before it asks `tyMember`. `absEmbeds` looks for interfaces and predicates
only, so `absMemberOf` gives nil, and `missing` says that the type does not implement `I`: a type error for a legal
file, which CONTRACT.md forbids. `x.m()` for an `x` of that type is an unknown identifier in the same way.
Both are so at `433aa3e` and on `native-parity-next`. No upstream file has the shape that I searched for, a literal or
variable of an unnamed struct with one embedded field. Fix, in `method`: skip only the look-up in `c.methods` if the
type has no name, and ask the `Member` hooks all the same; `tyStep` reads a struct without a name already.

**CLEARED at `69c7cb6`**, for `raw_abs_interface.go` and its tests. V3 is only undecided, V4 is older and not made
worse. `raw_abs_typing_test.go` uses `absSameTree`, which this commit does not have, so it has to come with T61.
