# fastparse (pure-Go port of the used subset of Scala fastparse 2.x)

Import path: `gobra-direct/viper/deps/fastparse`, package name `fastparse`.
Tuples come from `gobra-direct/viper/rt` (`rt.Tuple2[A,B]` with fields `F1`, `F2`); options are `rt.Option[T]`.

## Core types

| Scala | Go |
|---|---|
| `ParsingRun[_]` / `P[_]` context | `*fastparse.Ctx` (fields: `Input []rune`, `Index int`, `Cut bool`). Parsers never take a ctx argument; the ctx is passed when a parser is run. |
| `P[T]` | `fastparse.P[T]` = `func(c *Ctx) (T, bool)`. The bool is success; on success `c.Index` has advanced. On failure the caller decides where to continue (every choice/repeat/option combinator restores `c.Index`). |
| `Parsed[T]` | `fastparse.Parsed[T]` with methods `IsSuccess() bool`, `Value() T`, `Index() int`, `Failure() *Failure` (nil on success). |
| `Parsed.Success(v, i)` | `fastparse.ParsedSuccess(v, i)` |
| `Parsed.Failure(label, index, extra)` | `*fastparse.Failure` with fields `Label string`, `Index int`; method `Extra() *Extra`; `Extra.Trace() *Trace`. |
| `Trace` | fields `Input string`, `Index int`, `Label string`, `Stack []Frame`; methods/fields `AggregateMsg`, `LongAggregateMsg` (`AggregateMsg()`/`LongAggregateMsg()` are methods in Go). `Frame{Name string; Index int}` |
| `Parsed.Failure.formatStack(input, stack)` | `fastparse.FormatStack(input string, stack []Frame) string` |
| `Index` (parser) | `fastparse.Index` (a `P[int]`); the raw `ctx.index` is the field `c.Index` |
| `Unit` | `fastparse.Unit` (`type Unit struct{}`, value `fastparse.Unit{}`) |

Index counts runes (code points). For BMP-only input this equals Scala's UTF-16 `Index`.

Whitespace: the Scala implicit `whitespace` is passed to `Parse` (see below) and stored in `c.Whitespace`. There is no implicit scope; a `~` or `rep` variant is chosen per call site:
* `~` (whitespace-aware) -> `Seq2`, `.rep` -> `Rep`/`RepOf`
* `~~` (no whitespace) -> `Seq2NW`, `.repX` -> `RepX`/`RepOf` with `NoWS: true`
* Inside a Scala body with `import NoWhitespace._` every `~` / `rep` in that body is the NW variant.

## Entry point

```go
r := fastparse.Parse[T](input string, p fastparse.P[T], ws fastparse.P[fastparse.Unit], verboseFailures bool, startIndex int) fastparse.Parsed[T]
```
`verboseFailures` is accepted for signature parity and ignored (traces are always produced). Scala `fastparse.parse(s, p)` with no whitespace -> `Parse(s, p, nil, false, 0)`.

## Combinators (all top-level generic functions; Go has no methods with type parameters)

Sequencing (binary, left-nested exactly like Scala's `~`; Scala drops Unit slots, Go keeps them):
* `Seq2(a, b) P[rt.Tuple2[A,B]]` = `a ~ b`
* `Seq2NW(a, b) P[rt.Tuple2[A,B]]` = `a ~~ b`
* `Cut(p) P[T]` = `p./` ; `a ~/ b` -> `Seq2(Cut(a), b)`; `a ~~/ b` -> `Seq2NW(Cut(a), b)`

Choice and options:
* `Alt(ps ...P[T]) P[T]` = `a | b | c` (one variadic call; all alternatives same T)
* `Opt(p) P[rt.Option[T]]` = `p.?`
* `Not(p) P[Unit]` = `!p`; `Lookahead(p) P[Unit]` = `&(p)`; neither consumes.

Repetition (`Min`, `Max`, `Exactly`, `NoWS` must ALL be given; zero value is not a default):
```go
type RepOpts struct { Min, Max, Exactly int; NoWS bool }   // Max: MaxRep (= math.MaxInt) for unbounded; Exactly: -1 for unset
const MaxRep = math.MaxInt
func Rep[T](p P[T]) P[[]T]                  // p.rep        (ws, min 0, unbounded)
func RepX[T](p P[T]) P[[]T]                 // p.repX       (no ws, min 0, unbounded)
func RepOf[T](p P[T], o RepOpts) P[[]T]     // p.rep(min, max, exactly) / repX with o.NoWS
func RepSepOf[T, U](p P[T], sep P[U], o RepOpts) P[[]T]   // p.rep(sep = s, ...)
```
Repetition with Scala `Repeater[Unit,...]` yields `[]Unit` in Go. The separator and repeated items are parsed as `ws sep ws item`, as in fastparse.

Mapping and filtering:
* `Map(p, f func(A) B) P[B]` = `.map`
* `FlatMap(p, f func(A) P[B]) P[B]` = `.flatMap`
* `Filter(p, f func(A) bool) P[A]` = `.filter`
* `Capture(p P[T]) P[string]` = `.!` (matched text, as string)
* `Opaque(p, label string) P[T]` = `.opaque(label)`
* `NoTrace(p) P[T]` = `NoTrace(p)`: runs p without adding trace frames or expected-labels

Labels and failure labels:
* `Named(label, p) P[T]` = `P(p)` where the label is the enclosing Scala def name.
* `Def(label, body func() P[T]) P[T]` = `def name[$: P]: P[T] = P(body)`. The body is evaluated each time the parser runs. This is REQUIRED for recursive grammars: a body that refers to a parser that refers back to itself would recurse at construction time otherwise.

Terminals:
* `Lit(s string) P[Unit]` = `"..."` (string literal)
* `CharIn(specs ...string) P[Unit]` = `CharIn("0-9", "A-Z", "a-z", "$_")`. Spec grammar as fastparse: `x-y` is a range, `\c` is a literal `c`, other characters are literal.
* `CharsWhile(pred func(rune) bool, min int) P[Unit]` = `CharsWhile(pred)` (Scala default min is 1: pass `1`).
* `StringIn(vals ...string) P[Unit]` = `StringIn(...)` (longest match wins).
* `AnyChar`, `End`, `Start`: `var P[Unit]`s.
* `PassV(v T) P[T]` = `Pass(v)`; `Pass` is `P[Unit]` (`var Pass`).
* `Fail[T]() P[T]` = `Fail`.
* `Index` = `P[int]`.

## Worked examples: Scala -> Go

1. Identifier (`def identifier[$: P] = P(identStart ~~ identCont.repX).!`):
```go
func Identifier() fastparse.P[string] {
    return fastparse.Def("identifier", func() fastparse.P[string] {
        return fastparse.Capture(fastparse.Seq2NW(IdentStart(), fastparse.RepX(IdentCont())))
    })
}
func IdentStart() fastparse.P[fastparse.Unit] { return fastparse.CharIn("A-Z", "a-z", "$_") }
```

2. Parenthesised expression with unit slots dropped (`"(" ~ exp ~ ")"` mapped to `exp`):
```go
fastparse.Map(
    fastparse.Seq2(fastparse.Seq2(fastparse.Lit("("), Exp()), fastparse.Lit(")")),
    func(t rt.Tuple2[rt.Tuple2[fastparse.Unit, PExp], fastparse.Unit]) PExp { return t.F1.F2 })
```

3. Cut (`"{" ~/ mappingContent ~ "}"`):
```go
fastparse.Seq2(fastparse.Seq2(fastparse.Cut(fastparse.Lit("{")), MappingContent()), fastparse.Lit("}"))
```

4. Choice (`definition = P(mapping | value)`):
```go
func Definition() fastparse.P[ModelEntry] {
    return fastparse.Def("definition", func() fastparse.P[ModelEntry] {
        return fastparse.Alt(Mapping(), Value())   // both P[ModelEntry]
    })
}
```

5. Repetition with separator and min (`argList(...)` style, `.rep(min = 1, sep = ",")`):
```go
fastparse.RepSepOf(Item(), fastparse.Lit(","),
    fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1})
```

6. Negative lookahead (`(!StringIn("*/") ~ AnyChar).rep`):
```go
fastparse.Rep(fastparse.Map(fastparse.Seq2(fastparse.Not(fastparse.StringIn("*/")), fastparse.AnyChar), /* drop unit */ func(t rt.Tuple2[fastparse.Unit, fastparse.Unit]) fastparse.Unit { return fastparse.Unit{} }))
```
(`Map` is needed only because the result must be Unit-typed; the NW form is `Seq2NW`.)

7. Option and filter (`p.?.filter(x => x.isDefined)`):
```go
fastparse.Filter(fastparse.Opt(p), func(x rt.Option[T]) bool { return x.IsDefined() })
```

8. Parsing and reading the result (`fastparse.parse(s, entireProgram(_)) match { case Parsed.Success(v, _) => ...; case _: Parsed.Failure => ...}`):
```go
r := fastparse.Parse(s, EntireProgram(), Whitespace, false, 0)
if r.IsSuccess() { v := r.Value(); _ = v } else { /* r.Failure() */ }
```

9. Failure trace (`fail.trace()`, `trace.aggregateMsg`, `fastparse.Parsed.Failure.formatStack(trace.input, trace.stack)`):
```go
tr := r.Failure().Extra().Trace()
msg := tr.AggregateMsg()
full := fastparse.FormatStack(tr.Input, tr.Stack)
```

10. Raw ctx access (`val startIndex = ctx.index` in `PositionParsing`): write a closure of type `fastparse.P[T]`:
```go
var startIndex int
p := fastparse.P[rt.Unit](func(c *fastparse.Ctx) (fastparse.Unit, bool) { startIndex = c.Index; return fastparse.Unit{}, true })
```

## Whitespace

`Parse(..., ws, ...)`: `ws` is the whitespace parser. `Seq2` runs `ws` between its two operands; `Rep`/`RepOf` runs `ws` before each element after the first and before/after a separator. `NoTrace(ws)` keeps the whitespace out of expected-label messages. Pass `nil` for no whitespace.

## Message text (approximation, flagged)

fastparse's exact message text is reproduced in the shape `Expected <labels>:<line>:<col>, found "<text>"`, where `<text>` is the next 10 runes of input (quoted, `...` if truncated), or `end-of-input`. Labels: literal `"x"` -> `"\"x\""`; `CharIn` -> `CharIn("spec",...)`; `End` -> `end-of-input`; `AnyChar` -> `any character`; named parsers -> their name. `LongAggregateMsg` appends `FormatStack`, whose frames read `name:line:col` joined by ` / `. The exact upstream spacing is NOT verified against fastparse 2.x output; treat these as approximations.
