# Review of the abstraction lane by the flow lane

Everything here is from reading. Nothing was compiled or run, so each program is a prediction.
"False proof" means native would answer proved where Gobra reports an error. `U` is
`upstream/gobra-d2c5af5/src/main/scala/viper/gobra`, `S` is `upstream/silver-f02e701/src/main/scala/viper/silver`,
`F` is `internal/nativegobra/front`. Line numbers of `F` are those of `1d1793e`.

| | Severity | Where | State |
|---|---|---|---|
| X1 | wrong refutation | `raw_abs_go.go:51`: what the arguments of `go` check, Gobra may never evaluate | fixed in `433aa3e`, read |
| X2 | note, no effect found | `raw_abs_go.go:79`: what follows runs with the site of the contract | fixed in `433aa3e`, read |
| X3 | wrong error id | `raw_abs_call.go:128`: the nil check comes before the termination check | open |
| X4 | wrong refutation, not this lane's file | `raw_fe_call.go:331-335`: a call without a measure under `decreases _` | open, `frontend` |

## `1d1793e`: go statements, type values, channel values

Read whole: `raw_abs_go.go`, `raw_abs_typevalue.go`, `raw_abs_go_test.go`, the changes in `raw_abs_channel.go` and
`raw_abs_value.go`, `GO.md`, and the controls `go`, `go-measure`, `go-types`; most of `channel-values`. Of the
rest of `raw_abs_channel.go`, `absSend`, `absGo` and `absChannelMember`, but I did not compare its typing rules with
`BuiltInMemberTyping.scala`. The controls `type-values` and `one-way-type` and the seven upstream copies were not read.

### X1. The arguments of a go statement

Gobra puts the arguments into the exhaled contract (`U/translator/encodings/typeless/CallEncoding.scala:96-115`). A pure call is
a plain function application there (`:25`), so one that no clause uses is never evaluated. `GO.md` says so, and
`absGoCall` clears `r.site` so that such an argument stops the run. That works for `r.defined` only. A pure call
checks its `requires` whatever the site is (`raw_fe_call.go:599`), and so do `x.(T)` and `==` of interfaces
(`raw_abs_value.go`, `typeAssertion` and `sameItf`). These points are recorded by `l.bound`.

    decreases
    requires x > 0
    pure func g(x int) (r int) {
        return x
    }

    func f(x int) {
    }

    func main() {
        go f(g(0))
    }

Gobra: verified, the exhaled assertion is `true`. Native: `precondition_error:assertion_error` at `g(0)`. The same with
`requires b ==> x > 0` on `f` and `go f(false, g(0))`. No file of the corpus has a pure call there; the one `go` with a call in
its arguments is `go_routines/go-routines1.gobra:96`, and that call is not pure.

*Fix:* note `len(r.points)` before `l.bound`, and stop the run if there are more after it.

### X2. The site after a go statement

`absGoCall` calls `next(s)` while `r.site` is `contract_not_well_formed`; the deferred reset comes after everything that
follows. `feLowered.call` resets it before `next`. Every statement that I found sets a site of its own before it reads
one, so nothing is wrong today. One that forgets to would report the wrong id instead of being refused.
*Fix:* `r.site = site` before `next(s)`.

### Checked and right

- **Given up, not given back.** `requires` and `preserves` are taken out of the stores, with all values read before the
  statement, which is one `exhale` upstream (`CallEncoding.scala:113-115`). No `ensures` is assumed and there is no result.
- **The callee stays a dependency**, also an imported one, which is then checked whole. A cycle through `go` is sound:
  the caller uses nothing of the callee but `requires`.
- **Termination.** Viper asks at method calls only (`S/plugin/standard/termination/transformation/MethodCheck.scala`), and `go` is
  no call. The core's search for cycles does count it, which could only ask for too much; `absLeadsBack` refuses every
  such file. An edge by `go` can close a cycle only in the function that has the `go`, so asking there is enough.
- **Error.** Any failure of the contract is `precondition_error:go_call_precondition_error` at the statement; a point of
  another kind stops the run.
- **Refused:** closures, methods of interfaces, `go` in an outline, and calls that are not pure or allocations in the
  arguments. The last two stop in `value`, since my rewriting does not look into a `go`.
- **Loops.** `feLowered.writes` does not know `*ast.GoStmt`, so a loop with one is refused. `Writes["stmt:go"]` looks at the
  callee only. When the core asks it, it must also go into the arguments, as `REQUESTS.md` says: a call of a closure
  there may assign a captured variable, and forgetting less would be a **false proof**.
- **Type values.** A channel's head has no direction, as upstream (`U/ast/internal/theory/TypeHead.scala:73` and `:104`), and a type with a one-way
  channel in it is refused wherever it is nested. Different element types stay unknown, not equal. A channel is not
  comparable for Gobra (`U/ast/internal/theory/Comparability.scala`), unlike in Go, and native says the same.
- **Channel values.** Nothing is known of a channel, not even that it is not nil; a loop forgets one that it assigns.
- **Predicates of a channel** have the channel as their first argument (`raw_abs_typing.go`, `absCallRule`), so two channels have two
  instances unless they are equal. Without `Init` they are only what `requires` gave. They have no body: `opened` stops at
  `fold`, `unfold` and `unfolding`. A named channel type has none of them, here as upstream. `Init` and the other built-in methods
  come to `absThrough`, which refuses them.

`1d1793e` alone was blocked by X1. I found no false proof in it.

### The fix, `433aa3e`

Read: the changes since `1d1793e` in `raw_abs_go.go`, `raw_abs_fixture_test.go`, `GO.md` and the manifest, the control
`go-argument`, and what the fix rests on at that commit: `bound`, `pureCall`, `silently`, `check`, `defined`, `always`,
`unfolding`, the quantifier's points, and the addresses and reads of the heap. Line numbers are those of `433aa3e`.

`absGoCall` stops the run if `l.bound` recorded a point (`raw_abs_go.go:54-58`), and sets the site back before
`next(s)` (`:86`). Can an argument add a condition without a new point?

- **As a duplicate:** no. `check` appends every point (`raw_jump_exec.go:457`) and compares it with no other.
- **As trivially true:** `check` leaves out a goal that is the constant true. That one holds for Gobra too.
- **By a point that is taken back:** `silently` does so for the clauses and the body of a pure function
  (`raw_fe_call.go:492`). Whether they have a value is checked with that function, which is a dependency. Its `requires` stays a
  point. The quantifier takes back the points of its triggers only; those of its body stay. An axiom of a domain takes back its own.
- **By ending the path:** `bound` gives `false` only together with `r.err`, so the whole function is refused. A goal that is
  constantly false ends no path inside an expression, but it is a point, so the run stops.
- **By a fact in the state:** no. `value` hands no state on, and `bound` changes only the variables of `in`; its facts and
  stores are those of `s`. What `x && y` or a pure call learns stays inside the evaluation.
- **By a fact outside the state:** `always` and `meaning` reach every later query. Those that an argument can add are
  definitions, or are guarded by the condition itself: what `ensures` says holds only under `requires` (`raw_fe_call.go:710`), what an
  instance holds only if it is held (`raw_abs_fold.go:464`), a value in an interface only for its type, an element of an
  array only for an index in range. So nothing follows from an argument that Gobra never evaluates.
- **`&a[i]`** with `i` out of range adds no condition, here or upstream (`U/translator/encodings/arrays/ArrayEncoding.scala:245-262`).

A condition that always holds, but not as the constant true, now makes the function undecided. That costs agreement
and no soundness. The controls say what they should: the four unused arguments must not be refuted, and the one that is
used must not be proved. The new test fails on a type error instead of passing by it.

**CLEARED at `433aa3e`**, for `1d1793e` together with the fix.

## `334dfdf`: not finished

The integrator gave this part to the first review. There is **no verdict** here, only what I had found.

### X3. Nil or termination first

Gobra adds "the receiver is not nil" to the `requires` of an interface's method (`U/translator/encodings/interfaces/InterfaceEncoding.scala:94-103`),
and Viper puts the termination check before the call (`MethodCheck.scala:136`). So termination is asked first, then nil, then
`requires`. Native checks nil in `Through`, which `bound` runs before `ends` (`raw_fe_call.go:247` and `:255`).

    type I interface {
        m()
    }

    decreases
    func f(i I) {
        i.m()
    }

Gobra: `function_termination_error` at the call. Native: `precondition_error:receiver_is_nil_error` there.
*Fix:* `call` has to run `ends` before the nil check; `Through` could hand its goal back instead of checking it.

### X4. A call under `decreases _`

`ends` starts with a goal that is false and keeps it if the callee has no measure, also if the caller's own is `_`.
Viper asks only a caller with a tuple (`MethodCheck.scala:138`). It is P7 of `PROOFS2.md` for ordinary calls, and reached by every
call, through an interface or not.

    func g() {
    }

    decreases _
    func f() {
        g()
    }

Gobra: verified. Native: `function_termination_error`. *Fix:* return at once if the caller's measure is a wildcard.

### Read without a finding

- **Which proofs a call depends on.** Uses of a type as an interface are recorded while the file is checked, in every
  function, before anything is lowered. So a conversion further down counts. `demanded` stops the run at a conversion
  without a record, and `absProofs` refuses a file in which lowering found another one.
- **Embedded interfaces.** An embedded method is one entity in both interfaces, so `p.want == n` finds its proofs. An
  interface used as another one with a contract of its own is refused.
- **A promoted method** is proved for the embedded type, not for the outer one. A contract could tell the two apart only
  by a predicate or a pure method of the receiver; `absProofs` sets no predicates and pure ones are refused, so both stop.
  Whoever sets `absProof.preds` later has to bring the outer type in.
- **`x.(T)` with `ok` on nil** gives false and the zero value, since nil has a dynamic type of its own. A named interface or one
  with methods as `T` is refused. For `interface{}` the answer is true, nil included, as upstream (`U/translator/encodings/interfaces/TypeComponentImpl.scala:165-172`);
  Go says false.

Not looked at: imports of a type that implements an interface, beyond that its method becomes a dependency.
