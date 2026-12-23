# Cross review of `lane/flow` d2204a6..08cb71b: both kinds of switch

By the abstraction lane, by reading only; nothing was compiled or run, Gobra neither, so each
program below is a prediction. In scope: the lane's own commits de762ab and 08cb71b, that is
`raw_flow_switch.go`, `raw_flow_rewrite.go`, the hunks in `raw_fe_check.go` and
`raw_fe_ghost.go`, the tests, `flow/SEMANTICS.md`. Upstream is `d2c5af5`; `S` is
`src/main/scala/viper/gobra`, `I` is `S/frontend/info/implementation`, `D` is
`S/frontend/Desugar.scala`. Severities as in `TYPING.md`: (a) an error on what upstream
accepts, (b) upstream's error is missed, (c) wrong line, (d) guessed instead of refused.

## Findings

### W1. (b) A type switch over a call without exactly one result ends the process

`flowTypeSwitchTyping`: `u := feUnder(feSingle(base))`, then `itf = u.Itf`. For a call with no
result or with several, `base` is a tuple. `feBad` is false for it, `feSingle` gives nil
(`raw_fe_types.go:176`), `feUnder(nil)` gives nil (`:199`), and `u.Itf` reads through nil. That
panic is no `feStop`, so `feCheckIn` (`raw_fe_check.go:160`) and `flowLoad`
(`raw_flow_packages.go:71`) both pass it on.

    package w1

    func two() (a interface{}, b int)

    func f() {
        switch two().(type) {
        case int:
        }
    }

Gobra: `type_error` at the `switch`, since the type is no interface (`I/typing/StmtTyping.scala:107-112`).
Native: a Go panic, and no verdict for any function of the run.
*Fix:* `case u == nil || u.Kind != "interface":`. A control with `two()` and one with a function
without a result.

### W2. (c) A comparison that fails in a case is reported at the `switch`

`cases` builds `value == (e)` with the one identifier that `hold` made, whose position is that of the
tag. `BinaryExpr.Pos()` is the position of its left side, and `sameItf` reports there
(`raw_abs_value.go:511`). Gobra gives the comparison the position of the expression in the case
(`D:2018-2019`, `in.EqCmp(scrutinee, expr)(expr.info)`), and the check has that position
(`S/translator/encodings/interfaces/InterfaceEncoding.scala:148-159`).

    package w2

    func f(x interface{}, y interface{}) {
        switch x {
        case y:
        }
    }

Gobra: `comparison_error:incomparable_error` in line 5. Native: the same id in line 4. It is older than
this range, but the chain is now made here. The conditions of a type switch check nothing, so they
are not concerned.
*Fix:* a new identifier for each case, `&ast.Ident{NamePos: e.Pos(), Name: value.Name}`, with
`w.t.typed(it, value)`.

### W3. (d) `case nil` in a switch over a value is decided, and Gobra stops at it

`flowSwitchTyping` sets `c.nils[id] = feSingle(tag)`. Upstream looks for the type of a nil by its
parent, here a `PExprSwitchCase`. The list has `PExprSwitchStmt` and `PTypeSwitchCase`, not this one, so it
ends at "Encountered unexpected parent of nil" (`I/resolution/Enclosing.scala:175-176` and `:233`), an
exception when `D:3128` asks. The type checker accepts the file before that.

    package w3

    func f(p *int) {
        r := 0
        switch p {
        case nil:
            r = 1
        }
        assert p == nil ==> r == 1
    }

Gobra: no verdict. Native: verified as soon as `==` of pointers is lowered, and at once with
`p interface{}`. The proof is right for Go. But the control "a pointer and nil" names `proved` as
Gobra's answer, which it is not, and an interface as a case, where Gobra stops too, is refused.
*Fix:* leave out the entry, as `raw_fe_nil.go:8-11` says for such places; `nilValue` then
refuses it. Control: `undecided`.

## Read without a finding

**Type switch**

- **The operand** is evaluated once, into a new variable, also if a case assigns to it (`D:1903-1910`). With an
  initializer Gobra evaluates it before that as well. `total` lets through only what has a value in any
  state, and the second value wins in both.
- **`case nil`** is `v == nil`; its nil has the type of the operand (`Enclosing.scala:176-178`), and no comparable
  operand is asked for (`InterfaceEncoding.scala:139-147`). In `h` and `l` of `type-switch-simple1` nil and `int` have other
  heads, so the case is decided.
- **The variable** has the type of the case if that is one type, else that of the operand, `nil` alone included
  (`I/typing/IdTyping.scala:239-243`, `D:2043-2050`). Upstream asserts `v.(I)` for the second kind, also
  if the variable is not used. That never fails: `typeOf(v)` comes with the fact that it is a subtype of `I`
  (`InterfaceEncoding.scala:213`, `:296-302`). So `i := v` loses no error, and neither does leaving out
  an unused variable. In a case of one type the assertion follows from the condition.
- **The variable in the default** is refused. Upstream puts nothing in its place there (`D:1914-1915`).
- **An interface as a case** is refused, as `D:2032` stops at it. A type error comes first in both, if the
  interface does not have the members of the operand's.
- **Default** last wherever it stands, twice an error at the `switch`. Its facts are the negations of all
  conditions, by the `else` of the chain.
- **Impossible cases** are errors at the type, and only if the checks of the `switch` found nothing (`StmtTyping.scala:115-122`).
  **The same type twice** is no error, the first counts. Go rejects it.
- **`typeOf(v) == type[T]`** and not `v, ok := v.(T)` is right: only the second makes the axioms that
  separate `*int` from `*bool` (`InterfaceEncoding.scala:414-416`). `absPrecise` looks for two values on the
  left, and the rewriting makes one.
- **Proofs of implementations.** `implemented` records the need while typing, so the generated proof of a `T` in a
  case is in the file, and `demanded` finds it.
- **An unused variable** is an error in Go only.
- **Names.** The variable is defined after the operand is typed, so `switch y := y.(type)` reads the outer
  one. Each clause has an entity of its own, `uniqueLocals` renames by entity, and the recorded identifier is in
  `c.uses`, so its declaration is renamed with its uses.

**Switch over a value**

- **No tag** is `true`; each case has to be comparable with bool. The initializer's names end with the switch.
- **Order.** The lowering of `||` evaluates the right side only where the left one is false
  (`raw_fe_lower.go:387`), as Viper does, and a later clause is in the `else`. So a case that is not
  reached needs no value.
- **A case that runs a call** is refused, since Gobra runs those of all cases first (`D:1822`). A pure
  one stays in the condition, with the error at the call.
- **Duplicate constants** are no error upstream.
- **`break`** without a label is refused in either kind, inside a loop and without one. One to the label
  of an outer loop leaves that loop in Go and in Gobra. `fallthrough` stops at `feAdmit`, before the
  typing of jumps could call it an error.

**Around them**

- **Loops.** Bodies are rewritten before `writes` is asked, which then sees blocks and if statements
  only. So the head forgets what any case assigns, results of calls included.
- **Termination and dependencies.** A call in the tag becomes a statement of its own, so `ends` and `deps`
  are those of any call; `reaches` walks the rewritten bodies. Pure calls in cases are those of a condition.
- **`defer` in a case**: `chain` asks for the bodies in source order, which `later` needs.
- **The hunk in `feAdmit`** is needed: a clause is an `ast.Stmt` without a key. **The hunk in the
  separation** asks for the operand and the types, which are the children that can be ghost
  (`I/typing/ghost/separation/GhostTyping.scala:208-226`; the bodies are statements and do not count). A ghost operand
  gives one error, with a variable too, since a rule is skipped after an error in a child.
- **`ghost switch x.(type)`** is refused (`raw_fe_control.go`, `special`). Only undecided.

**Correct files**: I followed `type-switch-simple1`, `examples/switch`, `iota-simple-02` and both `tour/Test2` through parser, typing
and separation and found no false type error. The switch in `tour/Test2` is a comment. In
`type-switch-fail1` there is one error for each annotation.

## Verdict

W1 is one condition, and without it one wrong program takes down the whole run. W2 and W3 can go with
it; alone they would not have held up the merge. No file of the corpus has a form of W1, W2 or W3.

**BLOCKED by W1.**

## Second reading: `a06b66b`

The lane's own commits in 08cb71b..a06b66b; again nothing was compiled or run. `60d5dd5` (reports of
imported functions) was read and cleared by the inventory lane, not by me.

- **W1 closed.** `u == nil` is the `type_error` at the `switch`. The loop over the cases runs with `good` unset, so
  the missing interface is not used. With a variable it is refused: undecided, not wrong.
- **W2 closed.** Each case has an identifier of its own at the position of its expression, with the type of
  the value. Its name is that of the value, so it reads the same variable.
- **W3 closed, and my fix was not enough.** `heapPointerTerm` (`raw_heap_lower.go`) lowers a literal nil without `c.nils`, so
  leaving out the entry would still have proved the pointer case. The rewriting now refuses nil as a case, in
  parentheses too. A nil in the case of a number is still the type error that comes first.
- **Controls.** The lines and ids of the nine controls are right by count.

- **`0d1256f` and `2c7e59a`** have no code: controls for deferred calls with a shared result, the order in
  `SEMANTICS.md`, and request 12, which is P25 of review-2. The order is upstream's: a return assigns its operands,
  the deferred calls run, and the results are read after them, since `resultAssignments` stands behind the
  `MethodBodySeqn` (`D:711-722`). So a result whose permission a call took fails at its declaration. The
  verdicts and lines of the eleven controls follow from that.

**CLEARED at a06b66b**, for 08cb71b..a06b66b without `60d5dd5`.
