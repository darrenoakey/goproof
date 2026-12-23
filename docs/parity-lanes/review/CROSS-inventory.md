# Cross review by the inventory lane

From reading only: nothing was compiled or run, so each program below is a prediction.
`U:` is `src/main/scala/viper/gobra/` of Gobra v26.09 (`d2c5af5`), `F` is
`internal/nativegobra/front`.

| | Severity | Where | State |
|---|---|---|---|
| V1 | low: the right error on the wrong line | types, `raw_ty_suchthat.go:54-58` | open |
| V2 | low: a wrong error id, not of the reviewed commit | collections, `raw_coll_convert.go:48` | open |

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
