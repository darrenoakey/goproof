# Cross review of `lane/frontend` 95c904b..e108cc1

By the abstraction lane, by reading only; nothing was compiled or run, Gobra neither. In
scope: `raw_fe_types.go`, `raw_fe_parse.go`, `raw_fe_expr.go`, `raw_fe_test.go` and
`own/comparable_errors.gobra` (T22, T51). Upstream is `d2c5af5`; `I` is
`src/main/scala/viper/gobra/frontend/info/implementation`, `G` is `src/main/antlr4`.
Severities as in `TYPING.md`: (a) an error on what upstream accepts, (b) upstream's error
is missed, (c) wrong line, (d) guessed instead of refused.

## Part 1: T22, `feComparableType`

**The rule** (`I/property/Comparability.scala:42-54`): a struct is comparable if all of
`structMemberSet` is, that is its fields and embedded fields and those promoted from
embedded ones (`I/resolution/MemberResolution.scala:64-68`, `:241-260`); a slice, a ghost
slice, a map and a function are not; everything else is. One relation serves `==` and `!=`
(`I/typing/ExprTyping.scala:496`, through `comparableTypes`, `:15-29`), map keys
(`I/typing/TypeTyping.scala:58`, `ExprTyping.scala:634`), measures
(`TerminationTyping.scala:58`) and the tag of a `switch` (`StmtTyping.scala:102`).
`===` asks for assignability only (`Comparability.scala:31-40`).

| Case | Upstream | `e108cc1` |
|---|---|---|
| embedded pointer | the pointer is comparable, but what it promotes counts (`:246`, one dereference) | same |
| embedded pointer to a named pointer type | nothing promoted | same |
| embedded interface | comparable, promotes no field (`fieldSuffix`, no case for it) | same |
| a name at two depths | the shallower (`AdvancedMemberSet.scala:28-40`) | same |
| a name twice at one depth | the last embedded one; an error of the declaration | same, except Z3 |
| blank fields | each has its own name (`ParseTreeTranslator.scala:136-139`) | same |
| ghost fields | count like others (`ast/frontend/Ast.scala:740-743`) | same |
| arrays | comparable, whatever is in them (`:51`) | same |
| channels, predicates, ADTs, domains, collections | comparable (`:51`) | same |
| types of other packages | each field in the context of its declaration (`:46-47`) | same: fields are typed there, and `*feDecl` is the identity |

**It ends.** `feStructMembers` visits a declaration once: a second visit is at the same or a
greater depth and adds no name. `feComparableIn` asks each declaration once, and a negative
answer ends the search, so `true` for a type already asked is right. `asked` and `seen` are
new for each question.

**Can it report an error on a correct upstream file? I found none.** The answer differs from
95c904b only for a struct with an embedded pointer: what an embedded value promotes is
part of a field that was asked for already. In the 1213 files under `src/test/resources`,
10 fields are embedded and none is a pointer (counted by script).

**`isComparable` is another notion, on purpose.** `isComparable(type[T])` and the check of
`i == j` follow `ast/internal/theory/Comparability.scala:32-79`, which looks at the parts of
a type and knows no promotion. Upstream's two disagree with each other:

| `T` | `==` on `T` is well-typed | `isComparable(type[T])` |
|---|---|---|
| `struct{ *Base }`, `Base` with a slice | no | true |
| `chan int` | yes | false |
| `[2][]int` | yes | false |
| named struct with a slice | no | true, since a named type has no parts there |

`absComparableType` (`raw_abs_value.go`) follows the second, and says nothing for embedded
fields and for named types where the two differ. Neither uses the other, so nothing has to
be changed.

## Part 2: T51, a function type in an expression

`doubt` turns a syntax error into a refusal and does nothing else, so the change adds no
error and no refusal of a file that parsed before. It holds until the member ends, which is
only too careful. A body after the type (`{`) takes it back rightly: every way to go on from
there refuses and does not reject.

| Expression | Upstream | `e108cc1` |
|---|---|---|
| `[]func(){f}`, `map[int]func() int{}` | literal | same |
| `[](func())(xs)`, `([]func())(xs)` | conversion | same |
| `[]func() int(xs)`, `[]func()(int)(xs)` | conversion | same |
| `[]func()(xs)`, `[]func()(f())` | conversion | **refused** |
| `func()`, `func() int` as a value | a literal without a body | **refused** |
| `(func())(f)`, `func()(f())` | see Z1 | Z1 |

So it does refuse files that upstream accepts, the two rows in bold. That is undecided, not
wrong, and no upstream file has either form: the only function type with results in
parentheses is a parameter's (`issues/000697/pkg/pkg.gobra:18`).

## Findings

**Z1. (b) Low, older than the range. A function type in parentheses is a literal for
Gobra.** `closureDecl` has an optional body (`G/GobraParser.g4:439`), so `func()` is an
expression. `(func())(f)` can be read as a call of that literal or as a conversion.
`primaryExpr` lists `operand` before `conversion` (`:404-405`), and ANTLR takes the first of
two readings that both fit. A call of a literal without `as` is an error
(`AmbiguityResolution.scala:110-124`, `ExprTyping.scala:359`). Here it is a conversion, and
well-typed. This rests on ANTLR's rule for ambiguities and should be confirmed with Gobra.

    package p
    func g(f func()) {
        h := (func())(f)    // type_error upstream, none here
    }

The same makes `func()(f())` an error upstream, so the comments in `raw_fe_test.go`
("a conversion for Gobra") and at `resultsOrOperand` are right only behind another type.
Fix: refuse a conversion whose type is a bare function type, in parentheses or not.

**Z2. (a) Low, contrived, older than the range. An operand that was read as results is
looked up as a type.** T51 for the checker: if the operand is a name, nothing is rejected by
the parser. As a value such a type is refused, but before a selector the type is typed
first (`selection`, then `absOfType` of this lane), and the operand gets an error.

    package p
    requires c.IsChannel()
    func g(c chan func()) {
        assert chan func()(c).IsChannel()    // "expected type, but got c"; fine upstream
    }

Upstream reads the conversion, which comes before `methodExpr` (`:405-406`). Fix: let the
parser mark a function type whose results may be an operand, and let `typeExpr` refuse
instead of report inside a marked one. That covers every caller.

**Z3. (c) Low, only in a file with another error.** In a struct with a field and an embedded
field of one name, upstream goes on with the embedded one (`MemberResolution.scala:32`,
`union` keeps the right side at equal depth), `feStructMembers` with the last one written.

    package p
    type Base struct { n int }
    type S struct { *Base; Base []int }    // type_error, both
    func g(a, b S) bool { return a == b }   // a second error here only

Fix: at each depth, take the embedded fields of a struct before its other fields.

**Z4. (b) Medium, older than the range, `cyclic` in `raw_fe_check.go`. A struct that embeds a
pointer to itself is accepted.** Upstream counts embedded types without their `*`
(`TypeTyping.scala:265`, `_.typ.typ`), so this is "invalid recursive struct". `cyclic` looks
at names only and skips `*T`. `TestComparableThroughACircle` tests a type of this kind; the
test is right about ending, but no such type is valid upstream.

    package p
    type T struct {
        *T
        v int
    }

I could not settle whether upstream reports this or fails to end first: `structMemberSet`
is evaluated before the check (`:119-120`) and makes a new attribute at each step
(`MemberResolution.scala:243`). It does not accept it in either case. Fix: in `cyclic`, take
the `*` off an embedded field.

**Z5. (b) Low, not this lane's: `thFits` in `raw_th_match.go`.** A pattern that is not of an
ADT needs `comparableTypes` upstream (`GhostStmtTyping.scala:43`, `GhostExprTyping.scala:159`).
`thFits` asks `feGhostComparable`, which has no part in T22.

    package p
    type S struct { data []int }
    func g(ghost a S, ghost b S) {
        match a {
        case b:              // type_error upstream, none here
        }
    }

**For whoever types `switch`:** no lane has the key `stmt:switch` at `e108cc1`, so such a file
is refused. The tag needs `feComparableType` (`StmtTyping.scala:102`), and each case
`feComparable` (`:105`).

## Controls

`comparable_errors.gobra`: the four lines marked `error` and the six others agree with the
rule, worked out by hand. Missing: an embedded interface, a ghost field, and a type of
another package. `TestSyntaxErrorBesideAFunctionType` and the T51 rows of
`TestNoSyntaxErrorInDoubt` test what they say, apart from the comment named in Z1.

## Verdict

T22 and T51 are closed as reported. Z1, Z2, Z4 and Z5 are older than the range or outside it,
Z3 needs a file with another error. No upstream file has the forms of Z1 to Z4 (searched by
script); for Z5 I did not look.

**CLEARED at e108cc1.**
