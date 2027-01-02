// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/parser/FastParser.scala

package silver

import (
	"embed"
	"fmt"
	"path/filepath"
	"strings"

	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/rt"
 "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
)

// How the grammar is carried over: a Scala rule `def r[$: P]: P[T] = P(body)` becomes a method returning
// fastparse.Def("r", func() ... body). The body is built when the rule runs, as in Scala, so recursive
// rules terminate and the parser state (_file, ParserExtension) is read at parse time.
// `a ~ b` is Seq2, `a ~~ b` is Seq2NW, `a ~~~ b.lw.?` is Seq2NW(a, Opt(fpLw(b))), `p.pos` is b.pos(p).

// Pos is the type alias Pos = (FilePosition, FilePosition). Positions are carried as the general
// (Position, Position) pair.
type Pos = rt.Tuple2[Position, Position]

// PosFunc is the Go form of the function type `Pos => T`.
type PosFunc[T any] = func(Pos) T

// SuffixedExpressionGenerator is the case class SuffixedExpressionGenerator[+E <: PExp](func: PExp => E)
// extends (PExp => PExp).
type SuffixedExpressionGenerator[E PExp] struct {
	fn func(PExp) E
}

func NewSuffixedExpressionGenerator[E PExp](fn func(PExp) E) *SuffixedExpressionGenerator[E] {
	return &SuffixedExpressionGenerator[E]{fn: fn}
}
func (x *SuffixedExpressionGenerator[E]) Func() func(PExp) E     { return x.fn }
func (x *SuffixedExpressionGenerator[E]) Apply(v1 PExp) E        { return x.fn(v1) }
func (*SuffixedExpressionGenerator[E]) ProductPrefix() string    { return "SuffixedExpressionGenerator" }
func (x *SuffixedExpressionGenerator[E]) ProductElements() []any { return []any{x.fn} }

///////////////////////////////////////////////////////////////////////////
// Typing helpers: Scala's Sequencer flattens tuples and P is covariant; Go needs both written out.

func fpSeq3[A, B, C any](a fastparse.P[A], b fastparse.P[B], c fastparse.P[C]) fastparse.P[rt.Tuple3[A, B, C]] {
	return fastparse.Map(fastparse.Seq2(fastparse.Seq2(a, b), c), func(t rt.Tuple2[rt.Tuple2[A, B], C]) rt.Tuple3[A, B, C] {
		return rt.T3(t.F1.F1, t.F1.F2, t.F2)
	})
}

func fpSeq4[A, B, C, D any](a fastparse.P[A], b fastparse.P[B], c fastparse.P[C], d fastparse.P[D]) fastparse.P[rt.Tuple4[A, B, C, D]] {
	return fastparse.Map(fastparse.Seq2(fpSeq3(a, b, c), d), func(t rt.Tuple2[rt.Tuple3[A, B, C], D]) rt.Tuple4[A, B, C, D] {
		return rt.T4(t.F1.F1, t.F1.F2, t.F1.F3, t.F2)
	})
}

func fpSeq5[A, B, C, D, E any](a fastparse.P[A], b fastparse.P[B], c fastparse.P[C], d fastparse.P[D], e fastparse.P[E]) fastparse.P[rt.Tuple5[A, B, C, D, E]] {
	return fastparse.Map(fastparse.Seq2(fpSeq4(a, b, c, d), e), func(t rt.Tuple2[rt.Tuple4[A, B, C, D], E]) rt.Tuple5[A, B, C, D, E] {
		return rt.T5(t.F1.F1, t.F1.F2, t.F1.F3, t.F1.F4, t.F2)
	})
}

// fpUp widens the result type of a parser.
func fpUp[U, T any](p fastparse.P[T]) fastparse.P[U] {
	return fastparse.Map(p, func(t T) U { return any(t).(U) })
}

// fpUnit drops the result of a parser.
func fpUnit[T any](p fastparse.P[T]) fastparse.P[fastparse.Unit] {
	return fastparse.Map(p, func(T) fastparse.Unit { return fastparse.Unit{} })
}

// fpRight drops the Unit on the left of a sequence.
func fpRight[T any](p fastparse.P[rt.Tuple2[fastparse.Unit, T]]) fastparse.P[T] {
	return fastparse.Map(p, func(t rt.Tuple2[fastparse.Unit, T]) T { return t.F2 })
}

// fpLeft drops the Unit on the right of a sequence.
func fpLeft[T any](p fastparse.P[rt.Tuple2[T, fastparse.Unit]]) fastparse.P[T] {
	return fastparse.Map(p, func(t rt.Tuple2[T, fastparse.Unit]) T { return t.F1 })
}

// fpLw is `p.lw` = `Pass ~ p` as a plain parser.
func fpLw[T any](p fastparse.P[T]) fastparse.P[T] { return fpRight(fastparse.Seq2(fastparse.Pass, p)) }

// fpKw is `rule.map(_(PReserved(kw)(pos)))`, with the result widened to U.
func fpKw[U, T any](p fastparse.P[func(*PReserved) PosFunc[T]], kw PReservedString, pos Pos) fastparse.P[PosFunc[U]] {
	return fastparse.Map(p, func(f func(*PReserved) PosFunc[T]) PosFunc[U] {
		g := f(NewPReserved(kw, pos))
		return func(p Pos) U { return any(g(p)).(U) }
	})
}

// fpPass is `Pass.map(_ => f(PReserved(kw)(pos))(_))`.
func fpPass[U any](kw PReservedString, pos Pos, f func(*PReserved, Pos) U) fastparse.P[PosFunc[U]] {
	return fastparse.Map(fastparse.Pass, func(fastparse.Unit) PosFunc[U] {
		return func(p Pos) U { return f(NewPReserved(kw, pos), p) }
	})
}

// fpGen builds the generator `SuffixedExpressionGenerator(e => f(e, (e.pos._1, pos._2)))`.
func fpGen[E PExp](pos Pos, f func(e PExp, p Pos) E) *SuffixedExpressionGenerator[E] {
	return NewSuffixedExpressionGenerator[E](func(e PExp) E { return f(e, rt.T2[Position, Position](e.Pos().F1, pos.F2)) })
}

///////////////////////////////////////////////////////////////////////////
// object FastParserCompanion

type FastParserCompanionT struct{ _ byte }

var FastParserCompanion = &FastParserCompanionT{}

// WhitespaceWithoutNewlineOrComments is NoTrace(space.rep), without implicit whitespace.
func (c *FastParserCompanionT) WhitespaceWithoutNewlineOrComments() fastparse.P[fastparse.Unit] {
	return fastparse.NoTrace(fpUnit(fastparse.RepX(c.Space())))
}

// BlockComment is "/*" ~ (!StringIn("*/") ~ AnyChar).rep ~ "*/", without implicit whitespace.
func (c *FastParserCompanionT) BlockComment() fastparse.P[fastparse.Unit] {
	body := fastparse.RepX(fastparse.Seq2NW(fastparse.Not(fastparse.StringIn("*/")), fastparse.AnyChar))
	return fpUnit(fastparse.Seq2NW(fastparse.Seq2NW(fastparse.Lit("/*"), body), fastparse.Lit("*/")))
}

// LineComment is "//" ~ CharsWhile(_ != '\n').? ~ ("\n" | End), without implicit whitespace.
func (c *FastParserCompanionT) LineComment() fastparse.P[fastparse.Unit] {
	text := fastparse.Opt(fastparse.CharsWhile(func(r rune) bool { return r != '\n' }, 1))
	return fpUnit(fastparse.Seq2NW(fastparse.Seq2NW(fastparse.Lit("//"), text), fastparse.Alt(fastparse.Lit("\n"), fastparse.End)))
}

// Space is " " | "\t".
func (c *FastParserCompanionT) Space() fastparse.P[fastparse.Unit] {
	return fastparse.Alt(fastparse.Lit(" "), fastparse.Lit("\t"))
}

// Newline is StringIn("\r\n") | "\n" | "\r".
func (c *FastParserCompanionT) Newline() fastparse.P[fastparse.Unit] {
	return fastparse.Alt(fastparse.StringIn("\r\n"), fastparse.Lit("\n"), fastparse.Lit("\r"))
}

// Whitespace is the implicit val whitespace: NoTrace((blockComment | lineComment | space | newline).rep), without implicit whitespace.
func (c *FastParserCompanionT) Whitespace() fastparse.P[fastparse.Unit] {
	return fastparse.NoTrace(fpUnit(fastparse.RepX(fastparse.Alt(c.BlockComment(), c.LineComment(), c.Space(), c.Newline()))))
}

func (c *FastParserCompanionT) IdentStarts() fastparse.P[fastparse.Unit] {
	return fastparse.CharIn("A-Z", "a-z", "$_")
}
func (c *FastParserCompanionT) IdentContinues() fastparse.P[fastparse.Unit] {
	return fastparse.CharIn("0-9", "A-Z", "a-z", "$_")
}

// LeadingWhitespaceStr is implicit def LeadingWhitespaceStr[$: P](p: String): LeadingWhitespace[Unit].
func (c *FastParserCompanionT) LeadingWhitespaceStr(p string) LeadingWhitespace[fastparse.Unit] {
	return NewLeadingWhitespace(func() fastparse.P[fastparse.Unit] { return fastparse.Lit(p) })
}

// LeadingWhitespace is implicit def LeadingWhitespace[T](p: => P[T]).
func (c *FastParserCompanionT) LeadingWhitespace[T any](p func() fastparse.P[T]) LeadingWhitespace[T] {
	return NewLeadingWhitespace(p)
}

// PositionParsing is implicit def PositionParsing[T](p: => P[Pos => T]).
func (c *FastParserCompanionT) PositionParsing[T any](p func() fastparse.P[PosFunc[T]]) PositionParsing[T] {
	return NewPositionParsing(p)
}

// ExtendedParsing is implicit def ExtendedParsing[T](p: => P[T]).
func (c *FastParserCompanionT) ExtendedParsing[T any](p func() fastparse.P[T]) ExtendedParsing[T] {
	return NewExtendedParsing(p)
}

// ReservedKw is implicit def reservedKw: P(P(r.token).map { _ => PReserved(r)(_) } ~~ !identContinues)./.pos.
func (c *FastParserCompanionT) ReservedKw(r PKeyword, lineCol *LineCol, file *rt.Path) fastparse.P[*PReserved] {
	return NewPositionParsing(func() fastparse.P[PosFunc[*PReserved]] {
		return fastparse.Cut(fastparse.Def("reservedKw", func() fastparse.P[PosFunc[*PReserved]] {
			token := fastparse.Def("reservedKw", func() fastparse.P[fastparse.Unit] { return fastparse.Lit(r.Token()) })
			return fpLeft(fastparse.Seq2NW(fastparse.Map(token, func(fastparse.Unit) PosFunc[*PReserved] {
				return func(pos Pos) *PReserved { return NewPReserved(r, pos) }
			}), fastparse.Not(c.IdentContinues())))
		}))
	}).Pos(lineCol, file)
}

// ReservedSym is implicit def reservedSym: P(r.token./ map { _ => PReserved(r)(_) }).pos.
func (c *FastParserCompanionT) ReservedSym(r PSymbol, lineCol *LineCol, file *rt.Path) fastparse.P[*PReserved] {
	return NewPositionParsing(func() fastparse.P[PosFunc[*PReserved]] {
		return fastparse.Def("reservedSym", func() fastparse.P[PosFunc[*PReserved]] {
			return fastparse.Map(fastparse.Cut(fastparse.Lit(r.Token())), func(fastparse.Unit) PosFunc[*PReserved] {
				return func(pos Pos) *PReserved { return NewPReserved(r, pos) }
			})
		})
	}).Pos(lineCol, file)
}

// LeadingWhitespace is class LeadingWhitespace[T](val p: () => P[T]).
type LeadingWhitespace[T any] struct{ p func() fastparse.P[T] }

func NewLeadingWhitespace[T any](p func() fastparse.P[T]) LeadingWhitespace[T] {
	return LeadingWhitespace[T]{p}
}
func (x LeadingWhitespace[T]) P() func() fastparse.P[T] { return x.p }

// Lw is shorthand for `Pass ~ p` (the same parser but with possibly leading whitespace).
//
// A parser of the form `(p0 ~ p1.?).pos` or `(p0 ~ p2.rep).pos` may return an end position which
// includes trailing whitespaces (incl. comments, newlines) if `p1` or `p2` fail to match (the `~` does this).
// Instead we would like to use `(p0 ~~ (Pass ~ p1).?).pos` or `(p0 ~~ (Pass ~ p2).rep).pos`, which avoids this issue.
func (x LeadingWhitespace[T]) Lw() LW[T] {
	return NewLW(func() fastparse.P[T] { return fpLw(x.p()) })
}

// TildeTildeTilde is `~~~`.
func (x LeadingWhitespace[T]) TildeTildeTilde[V any](other LW[V]) fastparse.P[rt.Tuple2[T, V]] {
	return fastparse.Seq2NW(x.p(), other.p())
}

// TildeTildeTildeDiv is `~~~/`.
func (x LeadingWhitespace[T]) TildeTildeTildeDiv[V any](other LW[V]) fastparse.P[rt.Tuple2[T, V]] {
	return fastparse.Seq2NW(fastparse.Cut(x.p()), other.p())
}

// PositionParsing is class PositionParsing[T](val p: () => P[((FilePosition, FilePosition)) => T]).
type PositionParsing[T any] struct{ p func() fastparse.P[PosFunc[T]] }

func NewPositionParsing[T any](p func() fastparse.P[PosFunc[T]]) PositionParsing[T] {
	return PositionParsing[T]{p}
}
func (x PositionParsing[T]) P() func() fastparse.P[PosFunc[T]] { return x.p }

// Pos applies the parsed function to the start and end position of the match.
func (x PositionParsing[T]) Pos(lineCol *LineCol, file *rt.Path) fastparse.P[T] {
	// TODO: switch over to this?
	// Index ~~ p() ~~ Index map { case (start, f, end) => {
	//   val startPos = FilePosition(lineCol.getPos(start))
	//   val finishPos = FilePosition(lineCol.getPos(end))
	//   f((startPos, finishPos))
	// }}
	return func(ctx *fastparse.Ctx) (T, bool) {
		startIndex := ctx.Index
		res, ok := x.p()(ctx)
		finishIndex := ctx.Index
		// Compute the positions only on success, so that failed parses do not pay for them
		if !ok {
			var zero T
			return zero, false
		}
		sl, sc := lineCol.GetPos(startIndex)
		fl, fc := lineCol.GetPos(finishIndex)
		return res(rt.T2[Position, Position](NewFilePosition(file, sl, sc), NewFilePosition(file, fl, fc))), true
	}
}

// ExtendedParsing is class ExtendedParsing[T](val p: () => P[T]).
type ExtendedParsing[T any] struct{ p func() fastparse.P[T] }

func NewExtendedParsing[T any](p func() fastparse.P[T]) ExtendedParsing[T] {
	return ExtendedParsing[T]{p}
}
func (x ExtendedParsing[T]) P() func() fastparse.P[T] { return x.p }

// grouped is P((P(l) ~ p() ~ r) map (PGrouped.apply _).tupled).pos, the shape shared by the five methods below.
func (x ExtendedParsing[T]) grouped(name string, l, r PSymbol, lineCol *LineCol, file *rt.Path) fastparse.P[*PGrouped[T]] {
	return NewPositionParsing(func() fastparse.P[PosFunc[*PGrouped[T]]] {
		return fastparse.Def(name, func() fastparse.P[PosFunc[*PGrouped[T]]] {
			return fastparse.Map(fpSeq3(FastParserCompanion.ReservedSym(l, lineCol, file), x.p(), FastParserCompanion.ReservedSym(r, lineCol, file)),
				func(t rt.Tuple3[*PReserved, T, *PReserved]) PosFunc[*PGrouped[T]] {
					return func(pos Pos) *PGrouped[T] { return NewPGrouped(t.F1, t.F2, t.F3, pos) }
				})
		})
	}).Pos(lineCol, file)
}

// Parens is `(`...`)`.
func (x ExtendedParsing[T]) Parens(lineCol *LineCol, file *rt.Path) fastparse.P[*PGrouped[T]] {
	return x.grouped("parens", LParen, RParen, lineCol, file)
}

// Angles is `<`...`>`.
func (x ExtendedParsing[T]) Angles(lineCol *LineCol, file *rt.Path) fastparse.P[*PGrouped[T]] {
	return x.grouped("angles", LAngle, RAngle, lineCol, file)
}

// Quotes is `"`...`"`.
func (x ExtendedParsing[T]) Quotes(lineCol *LineCol, file *rt.Path) fastparse.P[*PGrouped[T]] {
	return x.grouped("quotes", Quote, Quote, lineCol, file)
}

// Braces is `{`...`}`.
func (x ExtendedParsing[T]) Braces(lineCol *LineCol, file *rt.Path) fastparse.P[*PGrouped[T]] {
	return x.grouped("braces", LBrace, RBrace, lineCol, file)
}

// Brackets is `[`...`]`.
func (x ExtendedParsing[T]) Brackets(lineCol *LineCol, file *rt.Path) fastparse.P[*PGrouped[T]] {
	return x.grouped("brackets", LBracket, RBracket, lineCol, file)
}

// Delimited is def delimited[$: P, U](sep: => P[U], min: Int = 0, max: Int = Int.MaxValue, exactly: Int = -1).
func (x ExtendedParsing[T]) Delimited[U any](sep func() fastparse.P[U], min, max, exactly int, lineCol *LineCol, file *rt.Path) fastparse.P[*PDelimited[T, U]] {
	return NewPositionParsing(func() fastparse.P[PosFunc[*PDelimited[T, U]]] {
		return fastparse.Def("delimited", func() fastparse.P[PosFunc[*PDelimited[T, U]]] {
			first := fastparse.Filter(fastparse.Opt(fpLw(fastparse.Cut(fpLeft(fastparse.Seq2(x.p(), fastparse.Pass))))), func(p rt.Option[T]) bool {
				return (p.IsEmpty() && min <= 0 && exactly <= 0) || (!p.IsEmpty() && max > 0 && exactly != 0)
			}) // Parse first element
			opts := fastparse.RepOpts{Min: min - 1, Max: max - 1, Exactly: exactly - 1}
			if min == 0 {
				opts.Min = 0
			}
			if exactly == -1 {
				opts.Exactly = -1
			}
			others := fastparse.RepOf(fpLw(fastparse.Seq2(sep(), x.p())), opts) // Parse other elements
			both := fastparse.Filter(fastparse.Seq2NW(first, others), func(p rt.Tuple2[rt.Option[T], []rt.Tuple2[U, T]]) bool {
				return p.F1.IsDefined() || len(p.F2) == 0
			}) // Cannot start with delimiter
			return fastparse.Map(both, func(t rt.Tuple2[rt.Option[T], []rt.Tuple2[U, T]]) PosFunc[*PDelimited[T, U]] {
				return func(pos Pos) *PDelimited[T, U] { return NewPDelimited(t.F1, t.F2, rt.None[U](), pos) }
			})
		})
	}).Pos(lineCol, file)
}

// DelimitedTrailing is def delimitedTrailing[$: P, U, V](sep: => P[U], map: Option[U] => V, min: Int = 0, max: Int = Int.MaxValue, exactly: Int = -1).
func (x ExtendedParsing[T]) DelimitedTrailing[U, V any](sep func() fastparse.P[U], mapFn func(rt.Option[U]) V, min, max, exactly int, lineCol *LineCol, file *rt.Path) fastparse.P[*PDelimited[T, V]] {
	return NewPositionParsing(func() fastparse.P[PosFunc[*PDelimited[T, V]]] {
		return fastparse.Def("delimitedTrailing", func() fastparse.P[PosFunc[*PDelimited[T, V]]] {
			item := fastparse.Seq2NW(fpLw(x.p()), fastparse.Cut(fastparse.Opt(fpLw(sep()))))
			rep := fastparse.RepOf(item, fastparse.RepOpts{Min: min, Max: max, Exactly: exactly, NoWS: true})
			return fastparse.Map(rep, func(seq []rt.Tuple2[T, rt.Option[U]]) PosFunc[*PDelimited[T, V]] {
				first, end := rt.None[T](), rt.None[V]()
				var inner []rt.Tuple2[V, T]
				for i, e := range seq {
					if i == 0 {
						first = rt.Some(e.F1)
					} else {
						inner = append(inner, rt.T2(end.Get(), e.F1))
					}
					end = rt.Some(mapFn(e.F2))
				}
				return func(pos Pos) *PDelimited[T, V] { return NewPDelimited(first, inner, end, pos) }
			})
		})
	}).Pos(lineCol, file)
}

/* These special parser methods are only used in the reformatter
to parse and interpret the whitespaces and comments between two AST nodes.
*/

func (c *FastParserCompanionT) PSpace() fastparse.P[*PSpace] {
	return fastparse.Def("pSpace", func() fastparse.P[*PSpace] {
		return fastparse.Map(c.Space(), func(fastparse.Unit) *PSpace { return NewPSpace() })
	})
}
func (c *FastParserCompanionT) PNewline() fastparse.P[*PNewLine] {
	return fastparse.Def("pNewline", func() fastparse.P[*PNewLine] {
		return fastparse.Map(c.Newline(), func(fastparse.Unit) *PNewLine { return NewPNewLine() })
	})
}
func (c *FastParserCompanionT) PLineComment() fastparse.P[*PComment] {
	return fastparse.Def("pLineComment", func() fastparse.P[*PComment] {
		return fastparse.Map(fastparse.Capture(c.LineComment()), func(content string) *PComment { return PCommentObj.Apply(content) })
	})
}
func (c *FastParserCompanionT) PBlockComment() fastparse.P[*PComment] {
	return fastparse.Def("pBlockComment", func() fastparse.P[*PComment] {
		return fastparse.Map(fastparse.Capture(c.BlockComment()), func(content string) *PComment { return PCommentObj.Apply(content) })
	})
}
func (c *FastParserCompanionT) PComment() fastparse.P[*PComment] {
	return fastparse.Alt(c.PLineComment(), c.PBlockComment())
}

// PTrivia is P((pSpace | pNewline | pComment).repX).
func (c *FastParserCompanionT) PTrivia() fastparse.P[[]PTrivia] {
	return fastparse.Def("pTrivia", func() fastparse.P[[]PTrivia] {
		return fastparse.RepX(fastparse.Alt(fpUp[PTrivia](c.PSpace()), fpUp[PTrivia](c.PNewline()), fpUp[PTrivia](c.PComment())))
	})
}

// LW is a parser which matches leading whitespaces. See LeadingWhitespace.Lw for more info. Can only be operated on in
// restricted ways (e.g. `?`, `rep`, `|` or `map`), requiring that it is eventually appended to a normal parser (of type `P[V]`).
//
// For example, the following two are equivalent:
//
//	("hello" ~~~ "world".lw.?).pos
//	("hello" ~~ (Pass ~ "world").?).pos
//
// The type system prevents one from erroneously writing:
//
//	("hello" ~ "world".lw.?).pos
type LW[T any] struct{ p func() fastparse.P[T] }

func NewLW[T any](p func() fastparse.P[T]) LW[T] { return LW[T]{p} }
func (x LW[T]) P() func() fastparse.P[T]         { return x.p }

// LWQ is LW's `?`. It is a function, as are LWRep and LWRep2: a method of LW[T] whose result is an LW of a type
// built from T (LW[rt.Option[T]], LW[[]T]) is an instantiation cycle, which Go rejects.
func LWQ[T any](x LW[T]) LW[rt.Option[T]] {
	return NewLW(func() fastparse.P[rt.Option[T]] { return fastparse.Opt(x.p()) })
}

// Div is `/`.
func (x LW[T]) Div() LW[T] { return NewLW(func() fastparse.P[T] { return fastparse.Cut(x.p()) }) }

// LWRep is LW's rep(min, sep, max, exactly); sep may be nil.
func LWRep[U, T any](x LW[T], min int, sep func() fastparse.P[U], max, exactly int) LW[[]T] {
	return NewLW(func() fastparse.P[[]T] {
		opts := fastparse.RepOpts{Min: min, Max: max, Exactly: exactly}
		if sep == nil {
			return fastparse.RepOf(x.p(), opts)
		}
		return fastparse.RepSepOf(x.p(), sep(), opts)
	})
}

// LWRep2 is LW's rep without arguments.
func LWRep2[T any](x LW[T]) LW[[]T] { return NewLW(func() fastparse.P[[]T] { return fastparse.Rep(x.p()) }) }

// Or is `|`.
func (x LW[T]) Or(other LW[T]) LW[T] {
	return NewLW(func() fastparse.P[T] { return fastparse.Alt(x.p(), other.p()) })
}

// Filter is filter.
func (x LW[T]) Filter(f func(T) bool) LW[T] {
	return NewLW(func() fastparse.P[T] { return fastparse.Filter(x.p(), f) })
}

// Map is map.
func (x LW[T]) Map[V any](f func(T) V) LW[V] {
	return NewLW(func() fastparse.P[V] { return fastparse.Map(x.p(), f) })
}

// TildeTilde is `~~`.
func (x LW[T]) TildeTilde[V any](other func() fastparse.P[V]) fastparse.P[rt.Tuple2[T, V]] {
	return fastparse.Seq2NW(x.p(), other())
}

// TildeTildeDiv is `~~/`.
func (x LW[T]) TildeTildeDiv[V any](other func() fastparse.P[V]) fastparse.P[rt.Tuple2[T, V]] {
	return fastparse.Seq2NW(fastparse.Cut(x.p()), other())
}

// TildeTildeTilde is `~~~`.
func (x LW[T]) TildeTildeTilde[V any](other LW[V]) fastparse.P[rt.Tuple2[T, V]] {
	return fastparse.Seq2NW(x.p(), other.p())
}

// TildeTildeTildeDiv is `~~~/`.
func (x LW[T]) TildeTildeTildeDiv[V any](other LW[V]) fastparse.P[rt.Tuple2[T, V]] {
	return fastparse.Seq2NW(fastparse.Cut(x.p()), other.p())
}

// BasicKeywords is the val basicKeywords: Set[PKeyword].
func (c *FastParserCompanionT) BasicKeywords() rt.Set[PKeyword] {
	return rt.SetOf[PKeyword](
		ResultObj,
		// types
		IntObj, PermObj, BoolObj, RefObj, RationalObj,
		// boolean constants
		True, False,
		// null
		Null,
		// preamble importing
		ImportObj,
		// declaration keywords
		PKw_MethodObj, PKw_FunctionObj, PredicateObj, PKw_DomainObj, Axiom, Var, Returns, FieldObj, Define, Interpretation,
		// specifications
		Requires, Ensures, Invariant,
		// statements
		FoldObj, UnfoldObj, InhaleObj, ExhaleObj, New, AssertObj, AssumeObj, PackageObj, ApplyObj, QuasihavocObj, QuasihavocallObj,
		// control flow
		WhileObj, IfObj, Elseif, Else, GotoObj, LabelObj,
		// sequences
		Seq,
		// sets and multisets
		Set, Multiset, Union, Intersection, Setminus, Subset,
		// maps
		Map, Range, PKwOp_DomainObj,
		// prover hint expressions
		UnfoldingObj, In, ApplyingObj, AssertingObj,
		// old expression
		OldObj, LhsObj,
		// other expressions
		LetObj,
		// quantification
		ForallObj, ExistsObj, Forperm,
		// permission syntax
		Acc, Wildcard, Write, None, Epsilon, PermObj,
		// modifiers
		Unique)
}

///////////////////////////////////////////////////////////////////////////
// class FastParser

// FastParserHost is any instance of the class FastParser, including silicon's DebugParser subclass.
type FastParserHost interface {
	Is_FastParser()
	Base() *FastParserBase
	Line_offset_() []int
}

// FastParser is the class FastParser; subclasses embed FastParserBase.
type FastParser struct {
	FastParserBase
}

func NewFastParser() *FastParser {return newFastParser(false)}
func NewScopedSourceFastParser()*FastParser{return newFastParser(true)}
func newFastParser(sourceMode bool)*FastParser{
	x := &FastParser{}
    x.sourceParserMode=sourceMode
	x.InitSelf(x)
	x.InitFastParser(x)
	return x
}

// FastParserBase holds the state and the grammar rules of the class FastParser.
type FastParserBase struct {
    sourceParserMode bool
    sourceWarnings sourcewriterlist.List[*ParseWarning]
 sourceParserExtension rt.Lazy[*sourceParserExtensionOwner]
 sourceKeywords scalachamp.Set[string]
	rt.SelfHolder
	whitespace_               fastparse.P[fastparse.Unit]
	lineCol_                  *LineCol
	standard_import_directory string
	line_offset_              []int
 sourceLineOffsets *sourceParserLineOffsetArray
	file_                     *rt.Path // The file we are currently parsing (for creating positions later).
	warnings_                 []*ParseWarning
	keywords_                 rt.Lazy[rt.Set[string]]
	parserExtension_          *ParserExtensionT
}

// InitFastParser runs the constructor body of FastParser; self is the most derived object.
func (b *FastParserBase) InitFastParser(self FastParserHost) {
    if b.sourceParserMode{b.sourceWarnings=sourcewriterlist.Nil[*ParseWarning]()}
	b.whitespace_ = FastParserCompanion.Whitespace()
	b.lineCol_ = NewLineCol(self)
	/* When importing a file from standard library, e.g. `include <inc.vpr>`, the file is expected
	 * to be located in `resources/${standard_import_directory}`, e.g. `resources/import/inv.vpr`.
	 */
	b.standard_import_directory = "import"
	b.parserExtension_ = newParserExtensionT()
}

func (*FastParserBase) Is_FastParser()           {}
func (b *FastParserBase) Base() *FastParserBase { return b }

// FastParser is this object as a FastParser.
func (b *FastParserBase) FastParser() FastParserHost { return b.Self().(FastParserHost) }

func (b *FastParserBase) Whitespace() fastparse.P[fastparse.Unit] { return b.whitespace_ }
func (b *FastParserBase) LineCol() *LineCol                       { return b.lineCol_ }
func (b *FastParserBase) Standard_import_directory() string       { return b.standard_import_directory }
func (b *FastParserBase) Line_offset_() []int                     { return b.line_offset_ }
func (b *FastParserBase) SetLine_offset(v []int)                  { b.sourceLineOffsets=nil;b.line_offset_ = v }
func (b *FastParserBase) File_() *rt.Path                         { return b.file_ }
func (b *FastParserBase) SetFile_(v *rt.Path)                     { b.file_ = v }

// ParserExtension is the member object ParserExtension: every FastParser has its own.
func (b *FastParserBase) ParserExtension() *ParserExtensionT { return b.parserExtension_ }

// Parse is def parse(s: String, f: Path, plugins: Option[SilverPluginManager] = None, loader: FileLoader = DiskLoader, expandMacros: Boolean = true).
func (b *FastParserBase) Parse(s string, f *rt.Path, plugins rt.Option[*SilverPluginManager], loader FileLoader, expandMacros bool) *PProgram {
    if b.sourceParserMode{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FastParser Parse requires retained plugin Option"})}
	// Strategy to handle imports
	// Idea: Import every import reference and merge imported methods, functions, imports, .. into current program
	//       iterate until no new imports are present.
	//       To import each file at most once the absolute path is normalized (removes redundancies).
	//       For standard import the path relative to the import folder (in resources) is normalized and used.
	//       (normalize a path is a purely syntactic operation. if sally were a symbolic link removing sally/.. might
	//       result in a path that no longer locates the intended file. toRealPath() might be an alternative)

	file := f.ToAbsolutePath().Normalize()
	data := NewParserData(plugins, loader, rt.NewMutSet[*rt.Path](file), rt.NewMutSet[*rt.Path]())
	program := NewRecParser(b, file, data, false).Parses(s)
	if expandMacros {
		return MacroExpander.ExpandDefines(program)
	}
	return program
}

// ParserData is the case class ParserData(plugins, loader, local, std = mutable.HashSet.empty).
type ParserData struct {
    sourceData *sourceParserDataOwner
	plugins rt.Option[*SilverPluginManager]
	loader  FileLoader
	local   *rt.MutSet[*rt.Path]
	std     *rt.MutSet[*rt.Path]
}

func NewParserData(plugins rt.Option[*SilverPluginManager], loader FileLoader, local *rt.MutSet[*rt.Path], std *rt.MutSet[*rt.Path]) *ParserData {
	return &ParserData{plugins: plugins, loader: loader, local: local, std: std}
}
func (x *ParserData) Plugins() rt.Option[*SilverPluginManager] { return x.plugins }
func (x *ParserData) Loader() FileLoader                       { return x.loader }
func (x *ParserData) Local() *rt.MutSet[*rt.Path] {if x.sourceData!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ParserData native local exposure"})};return x.local}
func (x *ParserData) Std() *rt.MutSet[*rt.Path] {if x.sourceData!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ParserData native std exposure"})};return x.std}
func (*ParserData) ProductPrefix() string                      { return "ParserData" }
func (x *ParserData) ProductElements() []any {if x.sourceData!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ParserData native product held"})};return []any{x.plugins,x.loader,x.local,x.std}}

// RecParser is the case class RecParser(file: Path, data: ParserData, isStd: Boolean); fp is the enclosing FastParser.
type RecParser struct {
	fp    *FastParserBase
	file  *rt.Path
	data  *ParserData
	isStd bool
}

func NewRecParser(fp *FastParserBase, file *rt.Path, data *ParserData, isStd bool) *RecParser {
	return &RecParser{fp: fp, file: file, data: data, isStd: isStd}
}
func (x *RecParser) File() *rt.Path         { return x.file }
func (x *RecParser) Data() *ParserData      { return x.data }
func (x *RecParser) IsStd() bool            { return x.isStd }
func (*RecParser) ProductPrefix() string    { return "RecParser" }
func (x *RecParser) ProductElements() []any { return []any{pathOrNull(x.file), x.data, x.isStd} }

// Parses is def parses(s: String): PProgram.
func (x *RecParser) Parses(s string) *PProgram {
	program := x.fp.ParseFile(x.file, s)
    if x.fp.sourceParserMode{return x.sourceImported(program)}

	var imported []*PProgram
	for _, ip := range program.Imports() {
		// Normalize the path
		var importPath *rt.Path
		if ip.Local() {
			importPath = x.file.ResolveSibling(ip.File().Str()).Normalize()
		} else {
			importPath = rt.NewPath(ip.File().Str()).Normalize()
		}
		// Do the import
		if ip.Local() && !x.isStd {
			if x.data.Local().Add(importPath) {
				ip.SetResolved(rt.Some(importPath))
				imported = append(imported, x.fp.ImportLocal(importPath, ip, x.data))
			}
		} else {
			// if `ip.local && isStd` local import get transformed to standard imports
			if x.data.Std().Add(importPath) {
				ip.SetResolved(rt.Some(importPath))
				ip.SetLocal(false)
				imported = append(imported, x.fp.ImportStandard(importPath, ip, x.data))
			}
		}
	}
	return program.NewImported(imported)
}

// fastParserImportPos is SourcePosition(importStmt.pos._1.file, importStmt.pos._1, importStmt.pos._2).
func fastParserImportPos(importStmt *PImport) *SourcePosition {
	start, end := importStmt.Pos().F1.(*FilePosition), importStmt.Pos().F2.(*FilePosition)
	return SourcePositionObj.Apply2(start.File(), start, end)
}

// ImportProgram parses a file and converts it into a program.
//
// importedSource is the content of the file, path the path of the file to be imported, importStmt the import
// statement. The result is the PProgram node corresponding to the imported program.
func (b *FastParserBase) ImportProgram(imported_source string, path *rt.Path, importStmt *PImport, data *ParserData, isStd bool) *PProgram {
    if b.sourceParserMode{
        o,known:=sourceParserDataFields(data);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source import ParserData"})}
        transformed:=imported_source
        if o.plugins.IsDefined(){
            result,known:=sourcePluginManagerBeforeParse(o.plugins.Get(),imported_source,true)
            if !known||result.IsEmpty(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source import beforeParse plugin result"})}
            transformed=result.Get()
        }
        return NewRecParser(b,path,data,isStd).Parses(transformed)
    }
	transformed_source := imported_source
	if data.Plugins().IsDefined() {
		transformed := data.Plugins().Get().BeforeParse(imported_source, true)
		if transformed.IsEmpty() {
			pos := fastParserImportPos(importStmt)
			errors := rt.Map1(data.Plugins().Get().Errors(), func(e AbstractError) string { return rt.Str(e) })
			return b.parserProgramError(NewParseError(fmt.Sprintf("Plugin failed: %s", strings.Join(errors, ", ")), pos))
		}
		transformed_source = transformed.Get()
	}
	return NewRecParser(b, path, data, isStd).Parses(transformed_source)
}

// fastParserResources is Silver's src/main/resources, which the JVM version reads through its class loader.
//
//go:embed resources
var fastParserResources embed.FS

// ImportStandard opens (and closes) standard file to be imported, parses it and converts it into a program.
// Standard files are located in the resources inside a "import" folder.
func (b *FastParserBase) ImportStandard(path *rt.Path, importStmt *PImport, data *ParserData) *PProgram {
	/* Prefix the standard library import (`path`) with the directory in which standard library
	 * files are expected (`standard_import_directory`). The result is a OS-specific path, e.g.
	 * "import\my\stdlib.vpr".
	 */
	relativeImportPath := rt.NewPath(b.standard_import_directory, path.String())

	/* Extract the path component only, e.g. "import/my/stdlib.vpr" (URL.getPath drops #ref and ?query) */
	relativeImportStr := filepath.ToSlash(relativeImportPath.String())
	relativeImportStr, _, _ = strings.Cut(relativeImportStr, "#")
	relativeImportStr, _, _ = strings.Cut(relativeImportStr, "?")

	/* Resolve the import using the embedded resources. */
	source, err := fastParserResources.ReadFile("resources/" + relativeImportStr)
	if err != nil {
		// Scala reaches this case through the NullPointerException of a missing resource stream.
		return b.parserProgramError(NewParseError(fmt.Sprintf("file <%s> does not exist", rt.Str(path)), fastParserImportPos(importStmt)))
	}
	// source.getLines().mkString("\n") + "\n"
	text := strings.ReplaceAll(strings.ReplaceAll(string(source), "\r\n", "\n"), "\r", "\n")
	imported_source := strings.TrimSuffix(text, "\n") + "\n"
	return b.ImportProgram(imported_source, path, importStmt, data, true)
}

// ImportLocal opens (and closes) local file to be imported, parses it and converts it into a program.
func (b *FastParserBase) ImportLocal(path *rt.Path, importStmt *PImport, data *ParserData) *PProgram {
	value, exception := data.Loader().LoadContent(path)
	if exception != nil {
		return b.parserProgramError(NewParseError(fmt.Sprintf("could not import file (%s)", rt.Str(exception)), fastParserImportPos(importStmt)))
	}
	return b.ImportProgram(value, path, importStmt, data, false)
}

//////////////////////////
// Actual Parser starts from here
//////////////////////////

// Keywords is lazy val keywords: Set[String] = (FastParserCompanion.basicKeywords | ParserExtension.extendedKeywords).map(_.keyword).
func (b *FastParserBase) Keywords() rt.Set[string] {
 if b.sourceParserMode{if _,known:=sourceParserKeywords(b);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser keywords"})};return b.keywords_.Get(func()rt.Set[string]{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser keywords cache"})})}
	return b.keywords_.Get(func() rt.Set[string] {
		return FastParserCompanion.BasicKeywords().Union(b.parserExtension_.ExtendedKeywords()).Map(func(k PKeyword) string { return k.Keyword() })
	})
}

// addWarning is _warnings = _warnings :+ w.
func (b *FastParserBase) addWarning(message string, pos Pos) {
	start, end := pos.F1.(HasLineColumn), pos.F2.(HasLineColumn)
    if b.sourceParserMode{
        warnings:=b.sourceWarnings
        if !warnings.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser warnings owner"})}
        position,k:=newSourceDiagnosticPosition(b.file_,start,sourceoption.Some[HasLineColumn](end));if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser warning position"})}
        warning:=sourceDiagnosticReportRequired[*ParseWarning](2,message,position)
        b.sourceWarnings=sourcewriterlist.AppendOne(warnings,warning)
        return
    }
	b.warnings_ = rt.Append(b.warnings_, NewParseWarning(message, SourcePositionObj.Apply2(b.file_, start, end)))
}

// The next methods pass the implicit parameters lineCol and _file. They read them when the parser runs, because
// plugins create their parsers before a file is set.

// pos is `p.pos`.
func (b *FastParserBase) pos[T any](p fastparse.P[PosFunc[T]]) fastparse.P[T] {
	return func(ctx *fastparse.Ctx) (T, bool) {
		return NewPositionParsing(func() fastparse.P[PosFunc[T]] { return p }).Pos(b.lineCol_, b.file_)(ctx)
	}
}

// posRule is the common shape `def name[$: P]: P[T] = P(body).pos`.
func (b *FastParserBase) posRule[T any](name string, body func() fastparse.P[PosFunc[T]]) fastparse.P[T] {
	return b.pos(fastparse.Def(name, body))
}
func (b *FastParserBase) reservedKw(r PKeyword) fastparse.P[*PReserved] {
	return func(ctx *fastparse.Ctx) (*PReserved, bool) {
		return FastParserCompanion.ReservedKw(r, b.lineCol_, b.file_)(ctx)
	}
}
func (b *FastParserBase) reservedSym(r PSymbol) fastparse.P[*PReserved] {
	return func(ctx *fastparse.Ctx) (*PReserved, bool) {
		return FastParserCompanion.ReservedSym(r, b.lineCol_, b.file_)(ctx)
	}
}
func (b *FastParserBase) parens[T any](p fastparse.P[T]) fastparse.P[*PGrouped[T]] {
	return func(ctx *fastparse.Ctx) (*PGrouped[T], bool) {
		return NewExtendedParsing(func() fastparse.P[T] { return p }).Parens(b.lineCol_, b.file_)(ctx)
	}
}
func (b *FastParserBase) angles[T any](p fastparse.P[T]) fastparse.P[*PGrouped[T]] {
	return func(ctx *fastparse.Ctx) (*PGrouped[T], bool) {
		return NewExtendedParsing(func() fastparse.P[T] { return p }).Angles(b.lineCol_, b.file_)(ctx)
	}
}
func (b *FastParserBase) quotes[T any](p fastparse.P[T]) fastparse.P[*PGrouped[T]] {
	return func(ctx *fastparse.Ctx) (*PGrouped[T], bool) {
		return NewExtendedParsing(func() fastparse.P[T] { return p }).Quotes(b.lineCol_, b.file_)(ctx)
	}
}
func (b *FastParserBase) braces[T any](p fastparse.P[T]) fastparse.P[*PGrouped[T]] {
	return func(ctx *fastparse.Ctx) (*PGrouped[T], bool) {
		return NewExtendedParsing(func() fastparse.P[T] { return p }).Braces(b.lineCol_, b.file_)(ctx)
	}
}
func (b *FastParserBase) brackets[T any](p fastparse.P[T]) fastparse.P[*PGrouped[T]] {
	return func(ctx *fastparse.Ctx) (*PGrouped[T], bool) {
		return NewExtendedParsing(func() fastparse.P[T] { return p }).Brackets(b.lineCol_, b.file_)(ctx)
	}
}

// commaDelimited is `p.delimited(PSym.Comma, min = min)`.
func (b *FastParserBase) commaDelimited[T any](p fastparse.P[T], min int) fastparse.P[*PDelimited[T, *PReserved]] {
	return func(ctx *fastparse.Ctx) (*PDelimited[T, *PReserved], bool) {
        if b.sourceParserMode{return sourceParserDelimited(func()fastparse.P[T]{return p},func()fastparse.P[*PReserved]{return b.reservedSym(Comma)},min,fastparse.MaxRep,-1,b.lineCol_,b.file_)(ctx)}
		return NewExtendedParsing(func() fastparse.P[T] { return p }).Delimited(func() fastparse.P[*PReserved] { return b.reservedSym(Comma) },
			min, fastparse.MaxRep, -1, b.lineCol_, b.file_)(ctx)
	}
}

// ReservedSymMany is P(!clashes.getOrElse(Fail) ~~ s.!./.map { op => PReserved(f(op))(_) }).pos.
func (b *FastParserBase) ReservedSymMany(clashes rt.Option[fastparse.P[fastparse.Unit]], s func() fastparse.P[fastparse.Unit], f func(string) PSymbol) fastparse.P[*PReserved] {
	return b.posRule("reservedSymMany", func() fastparse.P[PosFunc[*PReserved]] {
		op := fastparse.Map(fastparse.Cut(fastparse.Capture(s())), func(op string) PosFunc[*PReserved] {
			return func(pos Pos) *PReserved { return NewPReserved(f(op), pos) }
		})
		return fpRight(fastparse.Seq2NW(fastparse.Not(clashes.GetOrElse(func() fastparse.P[fastparse.Unit] { return fastparse.Fail[fastparse.Unit]() })), op))
	})
}

// ReservedKwMany parses one of many possible reserved words, should only be used with
// `StringIn` as `s`. The parser given in `f` should be mostly
// pre-initialized (e.g. from a `def`), see
// [here](https://com-lihaoyi.github.io/fastparse/#FlatMap). If only a single
// reserved word is to be parsed, use `reservedKw` instead.
func (b *FastParserBase) ReservedKwMany[U any](s func() fastparse.P[fastparse.Unit], f func(string) func(Pos) fastparse.P[U]) fastparse.P[U] {
	parser := b.pos(fastparse.Map(fastparse.Cut(fpLeft(fastparse.Seq2NW(fastparse.Capture(s()), fastparse.Not(FastParserCompanion.IdentContinues())))),
		func(s string) PosFunc[rt.Tuple2[string, Pos]] {
			return func(p Pos) rt.Tuple2[string, Pos] { return rt.T2(s, p) }
		}))
	return fastparse.FlatMap(parser, func(t rt.Tuple2[string, Pos]) fastparse.P[U] { return fpLw(f(t.F1)(t.F2)) })
}

// ArgList is `(`...`,` ...`,` ...`)`.
func (b *FastParserBase) ArgList[T any](p fastparse.P[T]) fastparse.P[*PGrouped[*PDelimited[T, *PReserved]]] {
	return b.parens(b.commaDelimited(p, 0))
}

// TypeList is `[`...`,` ...`,` ...`]`.
func (b *FastParserBase) TypeList[T any](p fastparse.P[T]) fastparse.P[*PGrouped[*PDelimited[T, *PReserved]]] {
	return b.brackets(b.commaDelimited(p, 0))
}

// SemiSeparated is ...`;`? ...`;`? ...`;`?
func (b *FastParserBase) SemiSeparated[T any](p fastparse.P[T]) fastparse.P[*PDelimited[T, *ND[rt.Option[*PReserved]]]] {
	return func(ctx *fastparse.Ctx) (*PDelimited[T, *ND[rt.Option[*PReserved]]], bool) {
        if b.sourceParserMode{return sourceParserSemiDelimited(func()fastparse.P[T]{return p},func()fastparse.P[*PReserved]{return b.reservedSym(Semi)},b.lineCol_,b.file_)(ctx)}
		return NewExtendedParsing(func() fastparse.P[T] { return p }).DelimitedTrailing(func() fastparse.P[*PReserved] { return b.reservedSym(Semi) },
			func(u rt.Option[*PReserved]) *ND[rt.Option[*PReserved]] { return NewND(u) }, 0, fastparse.MaxRep, -1, b.lineCol_, b.file_)(ctx)
	}
}

// FoldPExp is es.foldLeft(e) { (t, a) => a(t) }.
func (*FastParserBase) FoldPExp[E PExp](e PExp, es []*SuffixedExpressionGenerator[E]) PExp {
	for _, a := range es {
		e = a.Apply(e)
	}
	return e
}

func (b *FastParserBase) AtomReservedKw() fastparse.P[PExp] {
	return b.pos(b.ReservedKwMany(
		func() fastparse.P[fastparse.Unit] {
			return fastparse.StringIn("true", "false", "null", "old", "result", "acc", "none", "wildcard", "write", "epsilon", "perm", "let", "forall", "exists", "forperm",
				"unfolding", "applying", "asserting", "Set", "Seq", "Multiset", "Map", "range", "domain", "new")
		},
		func(str string) func(Pos) fastparse.P[PosFunc[PExp]] {
			return func(pos Pos) fastparse.P[PosFunc[PExp]] {
				switch str {
				case "true":
					return fpPass(True, pos, func(k *PReserved, p Pos) PExp { return NewPBoolLit(k, p) })
				case "false":
					return fpPass(False, pos, func(k *PReserved, p Pos) PExp { return NewPBoolLit(k, p) })
				case "null":
					return fpPass(Null, pos, func(k *PReserved, p Pos) PExp { return NewPNullLit(k, p) })
				case "old":
					return fpKw[PExp](b.Old(), OldObj, pos)
				case "result":
					return fpPass(ResultObj, pos, func(k *PReserved, p Pos) PExp { return NewPResultLit(k, p) })
				case "acc":
					return fpKw[PExp](b.AccessPredImpl(), Acc, pos)
				case "none":
					return fpPass(None, pos, func(k *PReserved, p Pos) PExp { return NewPNoPerm(k, p) })
				case "wildcard":
					return fpPass(Wildcard, pos, func(k *PReserved, p Pos) PExp { return NewPWildcard(k, p) })
				case "write":
					return fpPass(Write, pos, func(k *PReserved, p Pos) PExp { return NewPFullPerm(k, p) })
				case "epsilon":
					return fpPass(Epsilon, pos, func(k *PReserved, p Pos) PExp { return NewPEpsilon(k, p) })
				case "perm":
					return fpKw[PExp](b.Perm(), PKwOp_PermObj, pos)
				case "let":
					return fpKw[PExp](b.Let(), LetObj, pos)
				case "forall":
					return fpKw[PExp](b.Forall(), ForallObj, pos)
				case "exists":
					return fpKw[PExp](b.Exists(), ExistsObj, pos)
				case "forperm":
					return fpKw[PExp](b.Forperm(), Forperm, pos)
				case "unfolding":
					return fpKw[PExp](b.Unfolding(), UnfoldingObj, pos)
				case "applying":
					return fpKw[PExp](b.Applying(), ApplyingObj, pos)
				case "asserting":
					return fpKw[PExp](b.Asserting(), AssertingObj, pos)
				case "Set":
					return fpKw[PExp](b.SetConstructor(), SetObj, pos)
				case "Seq":
					return fpKw[PExp](b.SeqConstructor(), SeqObj, pos)
				case "Multiset":
					return fpKw[PExp](b.MultisetConstructor(), MultisetObj, pos)
				case "Map":
					return fpKw[PExp](b.MapConstructor(), MapObj, pos)
				case "range":
					return fpKw[PExp](b.MapRange(), Range, pos)
				case "domain":
					return fpKw[PExp](b.MapDomain(), PKwOp_DomainObj, pos)
				case "new":
					return fpKw[PExp](b.NewExp(), New, pos)
				}
				panic(rt.NewMatchError(str))
			}
		}))
}

func (b *FastParserBase) Atom(bracketed bool) fastparse.P[PExp] {
	return fastparse.Def("atom", func() fastparse.P[PExp] {
		return fastparse.Alt(b.sourceOrNativeNewExpAtStart(), b.AnnotatedAtom(),
			b.AtomReservedKw(), fpUp[PExp](b.Integer()), fpUp[PExp](b.UnExp()), b.Size(), b.LbracketExp(),
			fpUp[PExp](b.MaybeTypedFuncApp(bracketed)), fpUp[PExp](b.Idnuse()), b.sourceOrNativeNewExpAtEnd())
	})
}

func (b *FastParserBase) AtomParen(bracketed bool) fastparse.P[PExp] {
	return fastparse.Def("atomParen", func() fastparse.P[PExp] {
		return fastparse.Alt(fastparse.Map(b.parens(b.ExpParen(true)), func(g *PGrouped[PExp]) PExp {
            if b.sourceParserMode{
                inner:=g.Inner()
                if !sourceParserSetBrackets(inner,sourceoption.Some(g)){panic(SourceAnnotationInfoUnavailable{Stage:"actual source atomParen brackets"})}
                return g.Inner()
            }
			g.Inner().SetBrackets(rt.Some(g))
			return g.Inner()
		}), b.Atom(bracketed))
	})
}

func (b *FastParserBase) StringLiteral() fastparse.P[*PStringLiteral] {
	return b.posRule("stringLiteral", func() fastparse.P[PosFunc[*PStringLiteral]] {
		chars := fastparse.Capture(fastparse.CharsWhile(func(r rune) bool { return r != '"' }, 1))
		return fastparse.Map(b.quotes(b.pos(fastparse.Map(chars, fpRawString))), func(g *PGrouped[*PRawString]) PosFunc[*PStringLiteral] {
			return func(pos Pos) *PStringLiteral { return NewPStringLiteral(g, pos) }
		})
	})
}

// fpRawString is PRawString.apply.
func fpRawString(s string) PosFunc[*PRawString] {
	return func(pos Pos) *PRawString { return NewPRawString(s, pos) }
}

func (b *FastParserBase) Annotation() fastparse.P[*PAnnotation] {
	return b.posRule("annotation", func() fastparse.P[PosFunc[*PAnnotation]] {
		return fastparse.Map(fastparse.Seq2(fastparse.Seq2NW(b.reservedSym(At), b.AnnotationIdentifier()), b.ArgList(b.StringLiteral())),
			func(t rt.Tuple2[rt.Tuple2[*PReserved, *PRawString], *PGrouped[*PDelimited[*PStringLiteral, *PReserved]]]) PosFunc[*PAnnotation] {
				return func(pos Pos) *PAnnotation { return NewPAnnotation(t.F1.F1, t.F1.F2, t.F2, pos) }
			})
	})
}

func (b *FastParserBase) Annotated[T any](inner fastparse.P[func(*PAnnotationsPosition) T]) fastparse.P[T] {
    if b.sourceParserMode{
        return b.posRule("annotated",func()fastparse.P[PosFunc[T]]{
            // Actual FastParse repetition Buffer.toSeq source List
            // produced before independent inner parser success.
            annotations:=fastparse.Map(fastparse.Rep(b.Annotation()),func(v []*PAnnotation)sourcewriterlist.List[*PAnnotation]{return sourcewriterlist.Literal(v...)})
            return fastparse.Map(fastparse.Seq2(annotations,inner),func(t rt.Tuple2[sourcewriterlist.List[*PAnnotation],func(*PAnnotationsPosition) T])PosFunc[T]{
                return func(pos Pos)T{return t.F2(sourceNewAnnotationsPosition(t.F1,pos))}
            })
        })
    }
	return b.posRule("annotated", func() fastparse.P[PosFunc[T]] {
		return fastparse.Map(fastparse.Seq2(fastparse.Rep(b.Annotation()), inner), func(t rt.Tuple2[[]*PAnnotation, func(*PAnnotationsPosition) T]) PosFunc[T] {
			return func(pos Pos) T { return t.F2(NewPAnnotationsPosition(t.F1, pos)) }
		})
	})
}

func (b *FastParserBase) AnnotatedAtom() fastparse.P[PExp] {
	return b.posRule("annotatedAtom", func() fastparse.P[PosFunc[PExp]] {
		return fastparse.Map(fastparse.Seq2(b.Annotation(), b.AtomParen(false)), func(t rt.Tuple2[*PAnnotation, PExp]) PosFunc[PExp] {
			return func(pos Pos) PExp { return NewPAnnotatedExp(t.F1, t.F2, pos) }
		})
	})
}

func (b *FastParserBase) Result() fastparse.P[*PResultLit] {
	return b.posRule("result", func() fastparse.P[PosFunc[*PResultLit]] {
		return fastparse.Map(b.reservedKw(ResultObj), func(k *PReserved) PosFunc[*PResultLit] {
			return func(pos Pos) *PResultLit { return NewPResultLit(k, pos) }
		})
	})
}

func (b *FastParserBase) UnExp() fastparse.P[*PUnExp] {
	return b.posRule("unExp", func() fastparse.P[PosFunc[*PUnExp]] {
		return fastparse.Map(fastparse.Seq2(fastparse.Alt(b.reservedSym(Neg), b.reservedSym(NotObj)), b.SuffixExpr(false)), func(t rt.Tuple2[*PReserved, PExp]) PosFunc[*PUnExp] {
			return func(pos Pos) *PUnExp { return NewPUnExp(t.F1, t.F2, pos) }
		})
	})
}

func (b *FastParserBase) StrInteger() fastparse.P[string] {
	return fastparse.Def("strInteger", func() fastparse.P[string] {
		return fastparse.Cut(fastparse.Capture(fastparse.RepOf(fastparse.CharIn("0-9"), fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1, NoWS: true})))
	})
}

func (b *FastParserBase) Integer() fastparse.P[*PIntLit] {
	return b.posRule("integer", func() fastparse.P[PosFunc[*PIntLit]] {
		return fastparse.Map(b.StrInteger(), func(s string) PosFunc[*PIntLit] {
			return func(pos Pos) *PIntLit { return NewPIntLit(rt.NewBigIntString(s), pos) }
		})
	})
}

func (b *FastParserBase) Identifier() fastparse.P[fastparse.Unit] {
	return fpUnit(fastparse.Seq2NW(FastParserCompanion.IdentStarts(), fastparse.RepX(FastParserCompanion.IdentContinues())))
}

func (b *FastParserBase) AnnotationIdentifier() fastparse.P[*PRawString] {
	return b.posRule("annotationIdentifier", func() fastparse.P[PosFunc[*PRawString]] {
		id := fastparse.Seq2NW(FastParserCompanion.IdentStarts(), fastparse.RepX(fastparse.CharIn("0-9", "A-Z", "a-z", "$_.")))
		return fastparse.Map(fastparse.Cut(fastparse.Capture(id)), fpRawString)
	})
}

func (b *FastParserBase) Ident() fastparse.P[string] {
	return fastparse.Opaque(fastparse.Filter(fastparse.Capture(b.Identifier()), func(a string) bool { if b.sourceParserMode{contains,known:=sourceParserKeywordContains(b,a);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser identifier keyword"})};return !contains};return !b.Keywords().Contains(a) }), "identifier")
}

func (b *FastParserBase) Idnuse() fastparse.P[*PIdnUseExp] {
	return fastparse.Def("idnuse", func() fastparse.P[*PIdnUseExp] { return fastparse.Map(b.Idnref[PTypedVarDecl](), NewPIdnUseExp) })
}

// Idnref is def idnref[$: P, T <: PDeclarationInner](implicit ctag: ClassTag[T]): P[PIdnRef[T]]; T is kept in the reference.
func (b *FastParserBase) Idnref[T PDeclarationInner]() fastparse.P[*PIdnRef] {
	return b.posRule("idnref", func() fastparse.P[PosFunc[*PIdnRef]] {
		return fastparse.Map(b.Ident(), func(name string) PosFunc[*PIdnRef] {
			return func(pos Pos) *PIdnRef {
                ref:=NewPIdnRef[T](name,pos)
                if b.sourceParserMode&&!sourceInitIdnUse(ref){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed PIdnRef"})}
                return ref
            }
		})
	})
}

func (b *FastParserBase) OldLabel() fastparse.P[rt.Either[*PReserved, *PIdnRef]] {
	return fastparse.Def("oldLabel", func() fastparse.P[rt.Either[*PReserved, *PIdnRef]] {
		return fastparse.Alt(fastparse.Map(b.reservedKw(LhsObj), rt.Left[*PReserved, *PIdnRef]), fastparse.Map(b.Idnref[*PLabel](), rt.Right[*PReserved, *PIdnRef]))
	})
}

func (b *FastParserBase) Old() fastparse.P[func(*PReserved) PosFunc[*POldExp]] {
    if b.sourceParserMode{return sourceParserOld(b)}
	return fastparse.Map(fastparse.Def("old", func() fastparse.P[rt.Tuple2[rt.Option[*PGrouped[rt.Either[*PReserved, *PIdnRef]]], *PGrouped[PExp]]] {
		return fastparse.Seq2(fastparse.Opt(b.brackets(b.OldLabel())), b.parens(b.Exp()))
	}), func(t rt.Tuple2[rt.Option[*PGrouped[rt.Either[*PReserved, *PIdnRef]]], *PGrouped[PExp]]) func(*PReserved) PosFunc[*POldExp] {
		return func(k *PReserved) PosFunc[*POldExp] {
			return func(pos Pos) *POldExp { return NewPOldExp(k, t.F1, t.F2, pos) }
		}
	})
}

// infix is P((lhs ~~~ (op ~ rhs).lw.?).map { case (lhs, b) => pos: Pos => b.map { case (op, rhs) => mk(lhs, op, rhs)(pos) }.getOrElse(lhs) }).pos,
// the body shared by the right-associative operator rules.
func (b *FastParserBase) infix(name string, lhs func() fastparse.P[PExp], op func() fastparse.P[*PReserved], rhs func() fastparse.P[PExp], mk func(l PExp, op *PReserved, r PExp, pos Pos) PExp) fastparse.P[PExp] {
	return b.posRule(name, func() fastparse.P[PosFunc[PExp]] {
		return fastparse.Map(fastparse.Seq2NW(lhs(), fastparse.Opt(fpLw(fastparse.Seq2(op(), rhs())))), func(t rt.Tuple2[PExp, rt.Option[rt.Tuple2[*PReserved, PExp]]]) PosFunc[PExp] {
			return func(pos Pos) PExp {
				if t.F2.IsDefined() {
					return mk(t.F1, t.F2.Get().F1, t.F2.Get().F2, pos)
				}
				return t.F1
			}
		})
	})
}

func fpBinExp(l PExp, op *PReserved, r PExp, pos Pos) PExp { return NewPBinExp(l, op, r, pos) }

func (b *FastParserBase) MagicWandExp(bracketed bool) fastparse.P[PExp] {
	return b.infix("magicWandExp", func() fastparse.P[PExp] { return b.OrExp(bracketed) }, func() fastparse.P[*PReserved] { return b.reservedSym(WandObj) }, b.Exp,
		func(l PExp, op *PReserved, r PExp, pos Pos) PExp { return NewPMagicWandExp(l, op, r, pos) })
}

func (b *FastParserBase) RealMagicWandExp() fastparse.P[*PMagicWandExp] {
	return b.posRule("realMagicWandExp", func() fastparse.P[PosFunc[*PMagicWandExp]] {
		return fastparse.Map(fpSeq3(b.OrExp(false), b.reservedSym(WandObj), b.Exp()), func(t rt.Tuple3[PExp, *PReserved, PExp]) PosFunc[*PMagicWandExp] {
			return func(pos Pos) *PMagicWandExp { return NewPMagicWandExp(t.F1, t.F2, t.F3, pos) }
		})
	})
}

func (b *FastParserBase) ImplExp(bracketed bool) fastparse.P[PExp] {
	return b.infix("implExp", func() fastparse.P[PExp] { return b.MagicWandExp(bracketed) }, func() fastparse.P[*PReserved] { return b.reservedSym(ImpliesObj) },
		func() fastparse.P[PExp] { return b.ImplExp(false) }, fpBinExp)
}

func (b *FastParserBase) IffExp(bracketed bool) fastparse.P[PExp] {
	return b.infix("iffExp", func() fastparse.P[PExp] { return b.ImplExp(bracketed) }, func() fastparse.P[*PReserved] { return b.reservedSym(Iff) },
		func() fastparse.P[PExp] { return b.IffExp(false) }, fpBinExp)
}

func (b *FastParserBase) IteExpr(bracketed bool) fastparse.P[PExp] {
	return b.posRule("iteExpr", func() fastparse.P[PosFunc[PExp]] {
		rest := fpSeq4(b.reservedSym(Question), b.IteExpr(false), b.reservedSym(ColonObj), b.IteExpr(false))
		return fastparse.Map(fastparse.Seq2NW(b.IffExp(bracketed), fastparse.Opt(fpLw(rest))), func(t rt.Tuple2[PExp, rt.Option[rt.Tuple4[*PReserved, PExp, *PReserved, PExp]]]) PosFunc[PExp] {
			return func(pos Pos) PExp {
				if t.F2.IsDefined() {
					r := t.F2.Get()
					return NewPCondExp(t.F1, r.F1, r.F2, r.F3, r.F4, pos)
				}
				return t.F1
			}
		})
	})
}

// ExpParen is an expression which had parens around it if `bracketed` is true.
func (b *FastParserBase) ExpParen(bracketed bool) fastparse.P[PExp] {
	return fastparse.Def("expParen", func() fastparse.P[PExp] { return b.IteExpr(bracketed) })
}

func (b *FastParserBase) Exp() fastparse.P[PExp] {
	return fastparse.Def("exp", func() fastparse.P[PExp] { return b.ExpParen(false) })
}

// ParenthesizedExp is an expression that should be parenthesized (e.g. for `if (exp)`). We could consider making these parentheses optional in the future.
func (b *FastParserBase) ParenthesizedExp() fastparse.P[*PGrouped[PExp]] { return b.parens(b.Exp()) }

// IndexSuffixFunc is the function type (PSymOp.LBracket, PExp, PSymOp.RBracket) => Pos => SuffixedExpressionGenerator[PExp].
type IndexSuffixFunc = func(l *PReserved, i PExp, r *PReserved) PosFunc[*SuffixedExpressionGenerator[PExp]]

func (b *FastParserBase) IndexSuffix() fastparse.P[IndexSuffixFunc] {
	return fastparse.Def("indexSuffix", func() fastparse.P[IndexSuffixFunc] {
		return fastparse.Alt(
			fastparse.Map(fastparse.Seq2(b.reservedSym(Assign), b.Exp()), func(t rt.Tuple2[*PReserved, PExp]) IndexSuffixFunc {
				return func(l *PReserved, i PExp, r *PReserved) PosFunc[*SuffixedExpressionGenerator[PExp]] {
					return func(pos Pos) *SuffixedExpressionGenerator[PExp] {
						return fpGen(pos, func(e PExp, p Pos) PExp { if b.sourceParserMode{return sourceNewPUpdate(e,l,i,t.F1,t.F2,r,p)};return NewPUpdate(e, l, i, t.F1, t.F2, r, p) })
					}
				}
			}),
			sourceParserIndexSliceSuffix(b),
			fastparse.Map(fastparse.Pass, func(fastparse.Unit) IndexSuffixFunc {
				return func(l *PReserved, e1 PExp, r *PReserved) PosFunc[*SuffixedExpressionGenerator[PExp]] {
					return func(pos Pos) *SuffixedExpressionGenerator[PExp] {
						return fpGen(pos, func(e0 PExp, p Pos) PExp { if b.sourceParserMode{return sourceNewPLookup(e0,l,e1,r,p)};return NewPLookup(e0, l, e1, r, p) })
					}
				}
			}))
	})
}

func (b *FastParserBase) FieldAccess() fastparse.P[*SuffixedExpressionGenerator[PExp]] {
	return b.posRule("fieldAccess", func() fastparse.P[PosFunc[*SuffixedExpressionGenerator[PExp]]] {
		dot := fpRight(fastparse.Seq2NW(fastparse.Not(b.reservedSym(DotDot)), b.reservedSym(Dot)))
		return fastparse.Map(fastparse.Seq2(dot, b.Idnref[*PFieldDecl]()), func(t rt.Tuple2[*PReserved, *PIdnRef]) PosFunc[*SuffixedExpressionGenerator[PExp]] {
			return func(pos Pos) *SuffixedExpressionGenerator[PExp] {
				return fpGen(pos, func(e PExp, p Pos) PExp { return NewPFieldAccess(e, t.F1, t.F2, p) })
			}
		})
	})
}

// IndexFunc is the function type ((PSymOp.LBracket, PSymOp.RBracket)) => Pos => SuffixedExpressionGenerator[PExp].
type IndexFunc = func(rt.Tuple2[*PReserved, *PReserved]) PosFunc[*SuffixedExpressionGenerator[PExp]]

func (b *FastParserBase) SliceEnd() fastparse.P[IndexFunc] {
	return fastparse.Def("sliceEnd", func() fastparse.P[IndexFunc] {
		return fastparse.Map(fastparse.Seq2(b.reservedSym(DotDot), b.Exp()), func(t rt.Tuple2[*PReserved, PExp]) IndexFunc {
			return func(br rt.Tuple2[*PReserved, *PReserved]) PosFunc[*SuffixedExpressionGenerator[PExp]] {
				return func(pos Pos) *SuffixedExpressionGenerator[PExp] {
					return fpGen(pos, func(e PExp, p Pos) PExp { if b.sourceParserMode{return sourceNewPSeqSlice(e,br.F1,sourceoption.None[PExp](),t.F1,sourceoption.Some(t.F2),br.F2,p)};return NewPSeqSlice(e, br.F1, rt.None[PExp](), t.F1, rt.Some(t.F2), br.F2, p) })
				}
			}
		})
	})
}

func (b *FastParserBase) IndexContinue() fastparse.P[IndexFunc] {
	return fastparse.Def("indexContinue", func() fastparse.P[IndexFunc] {
		return fastparse.Map(fastparse.Seq2(b.Exp(), b.IndexSuffix()), func(t rt.Tuple2[PExp, IndexSuffixFunc]) IndexFunc {
			return func(br rt.Tuple2[*PReserved, *PReserved]) PosFunc[*SuffixedExpressionGenerator[PExp]] { return t.F2(br.F1, t.F1, br.F2) }
		})
	})
}

func (b *FastParserBase) Index() fastparse.P[*SuffixedExpressionGenerator[PExp]] {
	return b.posRule("index", func() fastparse.P[PosFunc[*SuffixedExpressionGenerator[PExp]]] {
		return fastparse.Map(fpSeq3(b.reservedSym(LBracketObj), fastparse.Alt(b.SliceEnd(), b.IndexContinue()), b.reservedSym(RBracketObj)),
			func(t rt.Tuple3[*PReserved, IndexFunc, *PReserved]) PosFunc[*SuffixedExpressionGenerator[PExp]] { return t.F2(rt.T2(t.F1, t.F3)) })
	})
}

func (b *FastParserBase) Suffix() fastparse.P[*SuffixedExpressionGenerator[PExp]] {
	return fastparse.Def("suffix", func() fastparse.P[*SuffixedExpressionGenerator[PExp]] { return fastparse.Alt(b.FieldAccess(), b.Index()) })
}

func (b *FastParserBase) SuffixExpr(bracketed bool) fastparse.P[PExp] {
	return fastparse.Def("suffixExpr", func() fastparse.P[PExp] {
		return fastparse.Map(fastparse.Seq2NW(b.AtomParen(bracketed), fastparse.Rep(fpLw(b.Suffix()))), func(t rt.Tuple2[PExp, []*SuffixedExpressionGenerator[PExp]]) PExp {
			return b.FoldPExp(t.F1, t.F2)
		})
	})
}

func (b *FastParserBase) TermOp() fastparse.P[*PReserved] {
	return fastparse.Def("termOp", func() fastparse.P[*PReserved] {
		return b.ReservedSymMany(rt.None[fastparse.P[fastparse.Unit]](), func() fastparse.P[fastparse.Unit] { return fastparse.StringIn("*", "/", "\\", "%") }, func(op string) PSymbol {
			switch op {
			case "*":
				return MulObj
			case "/":
				return DivObj
			case "\\":
				return ArithDiv
			case "%":
				return ModObj
			}
			panic(rt.NewMatchError(op))
		})
	})
}

func (b *FastParserBase) Term(bracketed bool) fastparse.P[PExp] {
	return fastparse.Def("term", func() fastparse.P[PExp] {
		return fastparse.Map(fastparse.Seq2NW(b.SuffixExpr(bracketed), fastparse.Rep(fpLw(b.Termd()))), func(t rt.Tuple2[PExp, []*SuffixedExpressionGenerator[PBinExp]]) PExp {
			return b.FoldPExp(t.F1, t.F2)
		})
	})
}

// fpBinGen is `pos => SuffixedExpressionGenerator(e => PBinExp(e, op, id)(e.pos._1, pos._2))`.
func fpBinGen(t rt.Tuple2[*PReserved, PExp]) PosFunc[*SuffixedExpressionGenerator[PBinExp]] {
	return func(pos Pos) *SuffixedExpressionGenerator[PBinExp] {
		return fpGen(pos, func(e PExp, p Pos) PBinExp { return NewPBinExp(e, t.F1, t.F2, p) })
	}
}

func (b *FastParserBase) Termd() fastparse.P[*SuffixedExpressionGenerator[PBinExp]] {
	return b.posRule("termd", func() fastparse.P[PosFunc[*SuffixedExpressionGenerator[PBinExp]]] {
		return fastparse.Map(fastparse.Seq2(b.TermOp(), b.SuffixExpr(false)), fpBinGen)
	})
}

func (b *FastParserBase) SumOp() fastparse.P[*PReserved] {
	return fastparse.Def("sumOp", func() fastparse.P[*PReserved] {
		return fastparse.Alt(
			b.ReservedSymMany(rt.Some(fastparse.Lit("--*")), func() fastparse.P[fastparse.Unit] { return fastparse.StringIn("++", "+", "-") }, func(op string) PSymbol {
				switch op {
				case "++":
					return AppendObj
				case "+":
					return PlusObj
				case "-":
					return PSymOp_MinusObj
				}
				panic(rt.NewMatchError(op))
			}),
			b.pos(b.ReservedKwMany(func() fastparse.P[fastparse.Unit] { return fastparse.StringIn("union", "intersection", "setminus", "subset") }, func(str string) func(Pos) fastparse.P[PosFunc[*PReserved]] {
				return func(_ Pos) fastparse.P[PosFunc[*PReserved]] {
					var kw PReservedString
					switch str {
					case "union":
						kw = Union
					case "intersection":
						kw = Intersection
					case "setminus":
						kw = Setminus
					case "subset":
						kw = Subset
					default:
						panic(rt.NewMatchError(str))
					}
					return fastparse.Map(fastparse.Pass, func(fastparse.Unit) PosFunc[*PReserved] {
						return func(pos Pos) *PReserved { return NewPReserved(kw, pos) }
					})
				}
			})))
	})
}

func (b *FastParserBase) Sum(bracketed bool) fastparse.P[PExp] {
	return fastparse.Def("sum", func() fastparse.P[PExp] {
		return fastparse.Map(fastparse.Seq2NW(b.Term(bracketed), fastparse.Rep(fpLw(b.Sumd()))), func(t rt.Tuple2[PExp, []*SuffixedExpressionGenerator[PBinExp]]) PExp {
			return b.FoldPExp(t.F1, t.F2)
		})
	})
}

func (b *FastParserBase) Sumd() fastparse.P[*SuffixedExpressionGenerator[PBinExp]] {
	return b.posRule("sumd", func() fastparse.P[PosFunc[*SuffixedExpressionGenerator[PBinExp]]] {
		return fastparse.Map(fastparse.Seq2(b.SumOp(), b.Term(false)), fpBinGen)
	})
}

func (b *FastParserBase) CmpOp() fastparse.P[*PReserved] {
	return fastparse.Def("cmpOp", func() fastparse.P[*PReserved] {
		return fastparse.Alt(b.ReservedSymMany(rt.Some(fastparse.Lit("<==>")), func() fastparse.P[fastparse.Unit] { return fastparse.StringIn("<=", ">=", "<", ">") }, func(op string) PSymbol {
			switch op {
			case "<=":
				return Le
			case ">=":
				return Ge
			case "<":
				return Lt
			case ">":
				return Gt
			}
			panic(rt.NewMatchError(op))
		}), b.reservedKw(In))
	})
}

var fastParserCmpOps = rt.SetOf("<=", ">=", "<", ">", "in")

// CmpOps is val cmpOps = Set("<=", ">=", "<", ">", "in").
func (*FastParserBase) CmpOps() rt.Set[string] { return fastParserCmpOps }

func (b *FastParserBase) Cmpd() fastparse.P[func(PExp) *SuffixedExpressionGenerator[PBinExp]] {
	return b.posRule("cmpd", func() fastparse.P[PosFunc[func(PExp) *SuffixedExpressionGenerator[PBinExp]]] {
		return fastparse.Map(fastparse.Seq2(b.CmpOp(), b.Sum(false)), func(t rt.Tuple2[*PReserved, PExp]) PosFunc[func(PExp) *SuffixedExpressionGenerator[PBinExp]] {
			return func(pos Pos) func(PExp) *SuffixedExpressionGenerator[PBinExp] {
				return func(from PExp) *SuffixedExpressionGenerator[PBinExp] { return b.ChainComp(t.F1, t.F2, pos, from) }
			}
		})
	})
}

func (b *FastParserBase) ChainComp(op *PReserved, right PExp, pos Pos, from PExp) *SuffixedExpressionGenerator[PBinExp] {
	isCmp := func(op0 *PReserved) bool { return b.CmpOps().Contains(op0.Rs().Token()) }
	return NewSuffixedExpressionGenerator[PBinExp](func(e PExp) PBinExp {
		chain := func(left PBinExp, middle PExp) PBinExp {
			next := NewPBinExp(PNode_DeepCopyAll[PNode](middle).(PExp), op, right, rt.T2[Position, Position](middle.Pos().F1, pos.F2))
			return NewPBinExp(left, NewPReserved(AndAnd, rt.T2[Position, Position](NoPosition, NoPosition)), next, rt.T2[Position, Position](left.Pos().F1, pos.F2))
		}
		if left, ok := e.(PBinExp); ok {
			if isCmp(left.Op()) && !rt.Equal(left, from) {
				return chain(left, left.Right())
			}
			if last, ok := left.Right().(PBinExp); ok && rt.Equal(left.Op().Rs(), AndAnd) && isCmp(last.Op()) && !rt.Equal(left, from) {
				return chain(left, last.Right())
			}
		}
		return NewPBinExp(e, op, right, rt.T2[Position, Position](e.Pos().F1, pos.F2))
	})
}

func (b *FastParserBase) CmpExp(bracketed bool) fastparse.P[PExp] {
	return fastparse.Def("cmpExp", func() fastparse.P[PExp] {
		return fastparse.Map(fastparse.Seq2NW(b.Sum(bracketed), fastparse.Rep(fpLw(b.Cmpd()))), func(t rt.Tuple2[PExp, []func(PExp) *SuffixedExpressionGenerator[PBinExp]]) PExp {
			return b.FoldPExp(t.F1, rt.Map1(t.F2, func(f func(PExp) *SuffixedExpressionGenerator[PBinExp]) *SuffixedExpressionGenerator[PBinExp] { return f(t.F1) }))
		})
	})
}

func (b *FastParserBase) EqOp() fastparse.P[*PReserved] {
	return fastparse.Def("eqOp", func() fastparse.P[*PReserved] {
		return b.ReservedSymMany(rt.Some(fastparse.Lit("==>")), func() fastparse.P[fastparse.Unit] { return fastparse.StringIn("==", "!=") }, func(op string) PSymbol {
			switch op {
			case "==":
				return EqEq
			case "!=":
				return Ne
			}
			panic(rt.NewMatchError(op))
		})
	})
}

func (b *FastParserBase) EqExpParen(bracketed bool) fastparse.P[PExp] {
	return b.infix("eqExpParen", func() fastparse.P[PExp] { return b.CmpExp(bracketed) }, b.EqOp, b.EqExp, fpBinExp)
}
func (b *FastParserBase) EqExp() fastparse.P[PExp] { return b.EqExpParen(false) }

func (b *FastParserBase) AndExp(bracketed bool) fastparse.P[PExp] {
	return b.infix("andExp", func() fastparse.P[PExp] { return b.EqExpParen(bracketed) }, func() fastparse.P[*PReserved] { return b.reservedSym(AndAnd) },
		func() fastparse.P[PExp] { return b.AndExp(false) }, fpBinExp)
}

func (b *FastParserBase) OrExp(bracketed bool) fastparse.P[PExp] {
	return b.infix("orExp", func() fastparse.P[PExp] { return b.AndExp(bracketed) }, func() fastparse.P[*PReserved] { return b.reservedSym(OrOr) },
		func() fastparse.P[PExp] { return b.OrExp(false) }, fpBinExp)
}

func (b *FastParserBase) PairArgument[T, U any](t fastparse.P[T], u fastparse.P[U]) fastparse.P[*PPairArgument[T, U]] {
	return b.posRule("pairArgument", func() fastparse.P[PosFunc[*PPairArgument[T, U]]] {
		return fastparse.Map(fpSeq3(t, b.reservedSym(Comma), u), func(t rt.Tuple3[T, *PReserved, U]) PosFunc[*PPairArgument[T, U]] {
			return func(pos Pos) *PPairArgument[T, U] { return NewPPairArgument(t.F1, t.F2, t.F3, pos) }
		})
	})
}

func (b *FastParserBase) MaybePairArgument[T, U any](t fastparse.P[T], u fastparse.P[U]) fastparse.P[*PMaybePairArgument[T, U]] {
    if b.sourceParserMode{return sourceParserMaybePair(b,t,u)}
	return b.posRule("maybePairArgument", func() fastparse.P[PosFunc[*PMaybePairArgument[T, U]]] {
		return fastparse.Map(fastparse.Seq2NW(t, fastparse.Opt(fpLw(fastparse.Seq2(b.reservedSym(Comma), u)))), func(t rt.Tuple2[T, rt.Option[rt.Tuple2[*PReserved, U]]]) PosFunc[*PMaybePairArgument[T, U]] {
			return func(pos Pos) *PMaybePairArgument[T, U] { return NewPMaybePairArgument(t.F1, t.F2, pos) }
		})
	})
}

func (b *FastParserBase) AccessPredImpl() fastparse.P[func(*PReserved) PosFunc[*PAccPred]] {
	return fastparse.Def("accessPredImpl", func() fastparse.P[func(*PReserved) PosFunc[*PAccPred]] {
		return fastparse.Map(b.parens(b.MaybePairArgument(b.LocAcc(), b.Exp())), func(arg *PGrouped[*PMaybePairArgument[PLocationAccess, PExp]]) func(*PReserved) PosFunc[*PAccPred] {
			return func(k *PReserved) PosFunc[*PAccPred] {
				return func(pos Pos) *PAccPred { if b.sourceParserMode{return sourceNewPAccPred(k,arg,pos)};return NewPAccPred(k, arg, pos) }
			}
		})
	})
}

func (b *FastParserBase) AccessPred() fastparse.P[*PAccPred] {
	return b.posRule("accessPred", func() fastparse.P[PosFunc[*PAccPred]] {
		return fastparse.Map(fastparse.Seq2(b.reservedKw(Acc), b.AccessPredImpl()), func(t rt.Tuple2[*PReserved, func(*PReserved) PosFunc[*PAccPred]]) PosFunc[*PAccPred] { return t.F2(t.F1) })
	})
}

func (b *FastParserBase) ResAcc() fastparse.P[PResourceAccess] {
	return fastparse.Def("resAcc", func() fastparse.P[PResourceAccess] {
		return fastparse.Alt(fpUp[PResourceAccess](b.LocAcc()), fpUp[PResourceAccess](b.RealMagicWandExp()))
	})
}

func (b *FastParserBase) LocAcc() fastparse.P[PLocationAccess] {
	return fastparse.Def("locAcc", func() fastparse.P[PLocationAccess] {
		return fastparse.Alt(fpUp[PLocationAccess](b.FieldAcc()), fpUp[PLocationAccess](b.PredAcc()))
	})
}

func (b *FastParserBase) FieldAcc() fastparse.P[*PFieldAccess] {
	return fastparse.Def("fieldAcc", func() fastparse.P[*PFieldAccess] {
		return fastparse.FlatMapWS(fastparse.NoCut(b.SuffixExpr(false)), func(e PExp) fastparse.P[*PFieldAccess] {
			if fa, ok := e.(*PFieldAccess); ok {
				return fastparse.Map(fastparse.Pass, func(fastparse.Unit) *PFieldAccess { return fa })
			}
			return fastparse.Fail[*PFieldAccess]()
		})
	})
}

func (b *FastParserBase) PredAcc() fastparse.P[*PCall] { return b.FuncApp() }

func (b *FastParserBase) Perm() fastparse.P[func(*PReserved) PosFunc[*PCurPerm]] {
	return fastparse.Def("perm", func() fastparse.P[func(*PReserved) PosFunc[*PCurPerm]] {
		return fastparse.Map(b.parens(b.ResAcc()), func(r *PGrouped[PResourceAccess]) func(*PReserved) PosFunc[*PCurPerm] {
			return func(k *PReserved) PosFunc[*PCurPerm] {
				return func(pos Pos) *PCurPerm { if b.sourceParserMode{return sourceNewPCurPerm(k,r,pos)};return NewPCurPerm(k, r, pos) }
			}
		})
	})
}

func (b *FastParserBase) Let() fastparse.P[func(*PReserved) PosFunc[PExp]] {
    if b.sourceParserMode{return sourceParserLet(b)}
	return fastparse.Map(fastparse.Def("let", func() fastparse.P[rt.Tuple5[*PIdnDef, *PReserved, *PGrouped[PExp], *PReserved, PExp]] {
		return fpSeq5(b.Idndef(), b.reservedSym(EqEq), b.ParenthesizedExp(), b.reservedKw(In), b.Exp())
	}), func(t rt.Tuple5[*PIdnDef, *PReserved, *PGrouped[PExp], *PReserved, PExp]) func(*PReserved) PosFunc[PExp] {
		nestedScope := NewPLetNestedScope(t.F5, t.F5.Pos())
		return func(k *PReserved) PosFunc[PExp] {
			return func(pos Pos) PExp { return NewPLet(k, t.F1, t.F2, t.F3, t.F4, nestedScope, pos) }
		}
	})
}

func (b *FastParserBase) Idndef() fastparse.P[*PIdnDef] {
	return b.posRule("idndef", func() fastparse.P[PosFunc[*PIdnDef]] {
		return fastparse.Map(b.Ident(), func(name string) PosFunc[*PIdnDef] {
			return func(pos Pos) *PIdnDef { return NewPIdnDef(name, pos) }
		})
	})
}

// quantified is P(nonEmptyIdnTypeList(PLogicalVarDecl(_)) ~ PSym.ColonColon ~ trigger.rep ~ exp), the body of forall and exists.
func (b *FastParserBase) quantified(name string) fastparse.P[rt.Tuple4[*PDelimited[*PLogicalVarDecl, *PReserved], *PReserved, []*PTrigger, PExp]] {
	return fastparse.Def(name, func() fastparse.P[rt.Tuple4[*PDelimited[*PLogicalVarDecl, *PReserved], *PReserved, []*PTrigger, PExp]] {
		return fpSeq4(b.NonEmptyIdnTypeList(PLogicalVarDeclObj.Apply), b.reservedSym(ColonColon), fastparse.Rep(b.Trigger()), b.Exp())
	})
}

func (b *FastParserBase) Forall() fastparse.P[func(*PReserved) PosFunc[PExp]] {
    if b.sourceParserMode{return sourceParserQuantifier(b,"forall",true)}
	return fastparse.Map(b.quantified("forall"), func(t rt.Tuple4[*PDelimited[*PLogicalVarDecl, *PReserved], *PReserved, []*PTrigger, PExp]) func(*PReserved) PosFunc[PExp] {
		return func(k *PReserved) PosFunc[PExp] {
			return func(pos Pos) PExp { return NewPForall(k, t.F1, t.F2, t.F3, t.F4, pos) }
		}
	})
}
func (b *FastParserBase) Exists() fastparse.P[func(*PReserved) PosFunc[PExp]] {
    if b.sourceParserMode{return sourceParserQuantifier(b,"exists",false)}
	return fastparse.Map(b.quantified("exists"), func(t rt.Tuple4[*PDelimited[*PLogicalVarDecl, *PReserved], *PReserved, []*PTrigger, PExp]) func(*PReserved) PosFunc[PExp] {
		return func(k *PReserved) PosFunc[PExp] {
			return func(pos Pos) PExp { return NewPExists(k, t.F1, t.F2, t.F3, t.F4, pos) }
		}
	})
}

func (b *FastParserBase) NonEmptyIdnTypeList[T any](f func(*PIdnTypeBinding) T) fastparse.P[*PDelimited[T, *PReserved]] {
	return fastparse.Def("nonEmptyIdnTypeList", func() fastparse.P[*PDelimited[T, *PReserved]] {
		return b.commaDelimited(fastparse.Map(b.IdnTypeBinding(), f), 1)
	})
}

func (b *FastParserBase) IdnTypeBinding() fastparse.P[*PIdnTypeBinding] {
	return b.posRule("idnTypeBinding", func() fastparse.P[PosFunc[*PIdnTypeBinding]] {
		return fastparse.Map(fpSeq3(b.Idndef(), b.reservedSym(Colon), b.Typ()), func(t rt.Tuple3[*PIdnDef, *PReserved, PType]) PosFunc[*PIdnTypeBinding] {
			return func(pos Pos) *PIdnTypeBinding { return NewPIdnTypeBinding(t.F1, t.F2, t.F3, pos) }
		})
	})
}

func (b *FastParserBase) TypReservedKw() fastparse.P[PType] {
	return b.pos(b.ReservedKwMany(
		func() fastparse.P[fastparse.Unit] {
			return fastparse.StringIn("Rational", "Int", "Bool", "Perm", "Ref", "Seq", "Set", "Multiset", "Map")
		},
		func(str string) func(Pos) fastparse.P[PosFunc[PType]] {
			return func(pos Pos) fastparse.P[PosFunc[PType]] {
				switch str {
				case "Rational":
					return fastparse.Map(fastparse.Pass, func(fastparse.Unit) PosFunc[PType] {
						b.addWarning("Rational is deprecated, use Perm instead", pos)
						return func(p Pos) PType { return NewPPrimitiv[*RationalObjT](NewPReserved(RationalObj, pos), p) }
					})
				case "Int":
					return fpPass(IntObj, pos, func(k *PReserved, p Pos) PType { return NewPPrimitiv[*IntObjT](k, p) })
				case "Bool":
					return fpPass(BoolObj, pos, func(k *PReserved, p Pos) PType { return NewPPrimitiv[*BoolObjT](k, p) })
				case "Perm":
					return fpPass(PermObj, pos, func(k *PReserved, p Pos) PType { return NewPPrimitiv[*PermObjT](k, p) })
				case "Ref":
					return fpPass(RefObj, pos, func(k *PReserved, p Pos) PType { return NewPPrimitiv[*RefObjT](k, p) })
				case "Seq":
					return fpKw[PType](b.SeqType(), Seq, pos)
				case "Set":
					return fpKw[PType](b.SetType(), Set, pos)
				case "Multiset":
					return fpKw[PType](b.MultisetType(), Multiset, pos)
				case "Map":
					return fpKw[PType](b.MapType(), Map, pos)
				}
				panic(rt.NewMatchError(str))
			}
		}))
}

func (b *FastParserBase) Typ() fastparse.P[PType] {
	return fastparse.Def("typ", func() fastparse.P[PType] {
		return fastparse.Alt(b.TypReservedKw(), fpUp[PType](b.DomainTyp()), fpUp[PType](b.MacroType()))
	})
}

func (b *FastParserBase) DomainTyp() fastparse.P[*PDomainType] {
    if b.sourceParserMode{return sourceParserDomainTyp(b)}
	return b.posRule("domainTyp", func() fastparse.P[PosFunc[*PDomainType]] {
		return fastparse.Map(fastparse.Seq2NW(b.Idnref[PTypeDeclaration](), fastparse.Opt(fpLw(b.TypeList(b.Typ())))), func(t rt.Tuple2[*PIdnRef, rt.Option[*PGrouped[*PDelimited[PType, *PReserved]]]]) PosFunc[*PDomainType] {
			return func(pos Pos) *PDomainType { return NewPDomainType(t.F1, t.F2, pos) }
		})
	})
}

// fpWrap is `P(p map { t => mk(_, t) })`, the shape of the rules that only add a keyword to one parsed operand.
func fpWrap[T, R any](name string, p func() fastparse.P[T], mk func(k *PReserved, t T, pos Pos) R) fastparse.P[func(*PReserved) PosFunc[R]] {
	return fastparse.Def(name, func() fastparse.P[func(*PReserved) PosFunc[R]] {
		return fastparse.Map(p(), func(t T) func(*PReserved) PosFunc[R] {
			return func(k *PReserved) PosFunc[R] {
				return func(pos Pos) R { return mk(k, t, pos) }
			}
		})
	})
}

func (b *FastParserBase) SeqType() fastparse.P[func(*PReserved) PosFunc[*PSeqType]] {
    if b.sourceParserMode{return fpWrap("seqType", func() fastparse.P[*PGrouped[PType]] { return b.brackets(b.Typ()) }, sourceNewPSeqType)}
	return fpWrap("seqType", func() fastparse.P[*PGrouped[PType]] { return b.brackets(b.Typ()) }, NewPSeqType)
}
func (b *FastParserBase) SetType() fastparse.P[func(*PReserved) PosFunc[*PSetType]] {
    if b.sourceParserMode{return fpWrap("setType", func() fastparse.P[*PGrouped[PType]] { return b.brackets(b.Typ()) }, sourceNewPSetType)}
	return fpWrap("setType", func() fastparse.P[*PGrouped[PType]] { return b.brackets(b.Typ()) }, NewPSetType)
}
func (b *FastParserBase) MultisetType() fastparse.P[func(*PReserved) PosFunc[*PMultisetType]] {
    if b.sourceParserMode{return fpWrap("multisetType", func() fastparse.P[*PGrouped[PType]] { return b.brackets(b.Typ()) }, sourceNewPMultisetType)}
	return fpWrap("multisetType", func() fastparse.P[*PGrouped[PType]] { return b.brackets(b.Typ()) }, NewPMultisetType)
}
func (b *FastParserBase) MapType() fastparse.P[func(*PReserved) PosFunc[*PMapType]] {
    if b.sourceParserMode{return fpWrap("mapType", func() fastparse.P[*PGrouped[*PPairArgument[PType, PType]]] { return b.brackets(b.PairArgument(b.Typ(), b.Typ())) }, sourceNewPMapType)}
	return fpWrap("mapType", func() fastparse.P[*PGrouped[*PPairArgument[PType, PType]]] { return b.brackets(b.PairArgument(b.Typ(), b.Typ())) }, NewPMapType)
}

// MacroType is only for call-like macros, `idnuse`-like ones are parsed by `domainTyp`.
func (b *FastParserBase) MacroType() fastparse.P[*PMacroType] {
	return fastparse.Map(b.FuncApp(), NewPMacroType)
}

func (b *FastParserBase) Trigger() fastparse.P[*PTrigger] {
	return b.posRule("trigger", func() fastparse.P[PosFunc[*PTrigger]] {
		return fastparse.Map(b.braces(b.commaDelimited(b.Exp(), 0)), func(g *PGrouped[*PDelimited[PExp, *PReserved]]) PosFunc[*PTrigger] {
			return func(pos Pos) *PTrigger { if b.sourceParserMode{return newSourcePTrigger(g,pos)};return NewPTrigger(g, pos) }
		})
	})
}

func (b *FastParserBase) Forperm() fastparse.P[func(*PReserved) PosFunc[PExp]] {
    if b.sourceParserMode{return sourceParserForPerm(b)}
	return fastparse.Map(fastparse.Def("forperm", func() fastparse.P[rt.Tuple4[*PDelimited[*PLogicalVarDecl, *PReserved], *PGrouped[PResourceAccess], *PReserved, PExp]] {
		return fpSeq4(b.NonEmptyIdnTypeList(PLogicalVarDeclObj.Apply), b.brackets(b.ResAcc()), b.reservedSym(ColonColon), b.Exp())
	}), func(t rt.Tuple4[*PDelimited[*PLogicalVarDecl, *PReserved], *PGrouped[PResourceAccess], *PReserved, PExp]) func(*PReserved) PosFunc[PExp] {
		return func(k *PReserved) PosFunc[PExp] {
			return func(pos Pos) PExp { return NewPForPerm(k, t.F1, NewPPermTrigger(t.F2), t.F3, t.F4, pos) }
		}
	})
}

func (b *FastParserBase) Unfolding() fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fastparse.Map(fastparse.Def("unfolding", func() fastparse.P[rt.Tuple3[PAccAssertion, *PReserved, PExp]] {
		return fpSeq3(b.PredicateAccessAssertion(), b.reservedKw(In), b.Exp())
	}), func(t rt.Tuple3[PAccAssertion, *PReserved, PExp]) func(*PReserved) PosFunc[PExp] {
		return func(k *PReserved) PosFunc[PExp] {
			return func(pos Pos) PExp { if b.sourceParserMode{return sourceNewPUnfolding(k,t.F1,t.F2,t.F3,pos)};return NewPUnfolding(k, t.F1, t.F2, t.F3, pos) }
		}
	})
}

func (b *FastParserBase) Applying() fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fastparse.Map(fastparse.Def("applying", func() fastparse.P[rt.Tuple3[*PGrouped[PExp], *PReserved, PExp]] {
		return fpSeq3(b.parens(b.MagicWandExp(false)), b.reservedKw(In), b.Exp())
	}), func(t rt.Tuple3[*PGrouped[PExp], *PReserved, PExp]) func(*PReserved) PosFunc[PExp] {
		wand := t.F1
        if b.sourceParserMode{
            receiver:=wand.Inner()
            if !sourceParserSetBrackets(receiver,sourceoption.Some(wand)){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PApplying brackets"})}
            actual:=wand.Inner()
            return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPApplying(k,actual,t.F2,t.F3,pos)}}
        }
		wand.Inner().SetBrackets(rt.Some(wand))
		return func(k *PReserved) PosFunc[PExp] {
			return func(pos Pos) PExp { return NewPApplying(k, wand.Inner(), t.F2, t.F3, pos) }
		}
	})
}

func (b *FastParserBase) Asserting() fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fastparse.Map(fastparse.Def("asserting", func() fastparse.P[rt.Tuple3[*PGrouped[PExp], *PReserved, PExp]] {
		return fpSeq3(b.parens(b.Exp()), b.reservedKw(In), b.Exp())
	}), func(t rt.Tuple3[*PGrouped[PExp], *PReserved, PExp]) func(*PReserved) PosFunc[PExp] {
        if b.sourceParserMode{
            actual:=t.F1.Inner()
            return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPAsserting(k,actual,t.F2,t.F3,pos)}}
        }
		return func(k *PReserved) PosFunc[PExp] {
			return func(pos Pos) PExp { return NewPAsserting(k, t.F1.Inner(), t.F2, t.F3, pos) }
		}
	})
}

func (b *FastParserBase) PredicateAccessAssertion() fastparse.P[PAccAssertion] {
	return fastparse.Def("predicateAccessAssertion", func() fastparse.P[PAccAssertion] {
		return fastparse.Alt(fpUp[PAccAssertion](b.AccessPred()), fpUp[PAccAssertion](b.PredAcc()))
	})
}

func (b *FastParserBase) SetConstructor() fastparse.P[func(*PReserved) PosFunc[PExp]] {
    if b.sourceParserMode{
        return sourceParserBuiltinCollection(b,b.Typ,b.Exp,
            func(t sourceoption.Option[*PGrouped[PType]],g *PGrouped[*PDelimited[PExp,*PReserved]])func(*PReserved)PosFunc[PExp]{
                return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPEmptySet(k,t,g,pos)}}
            },
            func(g *PGrouped[*PDelimited[PExp,*PReserved]])func(*PReserved)PosFunc[PExp]{
                return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPExplicitSet(k,g,pos)}}
            })
    }
	return b.BuiltinConstructor(b.Typ(), b.Exp(),
		func(t rt.Option[*PGrouped[PType]], g *PGrouped[*PDelimited[PExp, *PReserved]]) func(*PReserved) PosFunc[PExp] {
			return func(k *PReserved) PosFunc[PExp] {
				return func(pos Pos) PExp { return NewPEmptySet(k, t, g, pos) }
			}
		},
		func(t *PGrouped[*PDelimited[PExp, *PReserved]]) func(*PReserved) PosFunc[PExp] {
			return func(k *PReserved) PosFunc[PExp] {
				return func(pos Pos) PExp { return NewPExplicitSet(k, t, pos) }
			}
		})
}

func (b *FastParserBase) SeqConstructor() fastparse.P[func(*PReserved) PosFunc[PExp]] {
    if b.sourceParserMode{
        return sourceParserBuiltinCollection(b,b.Typ,b.Exp,
            func(t sourceoption.Option[*PGrouped[PType]],g *PGrouped[*PDelimited[PExp,*PReserved]])func(*PReserved)PosFunc[PExp]{
                return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPEmptySeq(k,t,g,pos)}}
            },
            func(g *PGrouped[*PDelimited[PExp,*PReserved]])func(*PReserved)PosFunc[PExp]{
                return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPExplicitSeq(k,g,pos)}}
            })
    }
	return b.BuiltinConstructor(b.Typ(), b.Exp(),
		func(t rt.Option[*PGrouped[PType]], g *PGrouped[*PDelimited[PExp, *PReserved]]) func(*PReserved) PosFunc[PExp] {
			return func(k *PReserved) PosFunc[PExp] {
				return func(pos Pos) PExp { return NewPEmptySeq(k, t, g, pos) }
			}
		},
		func(t *PGrouped[*PDelimited[PExp, *PReserved]]) func(*PReserved) PosFunc[PExp] {
			return func(k *PReserved) PosFunc[PExp] {
				return func(pos Pos) PExp { return NewPExplicitSeq(k, t, pos) }
			}
		})
}

func (b *FastParserBase) MultisetConstructor() fastparse.P[func(*PReserved) PosFunc[PExp]] {
    if b.sourceParserMode{
        return sourceParserBuiltinCollection(b,b.Typ,b.Exp,
            func(t sourceoption.Option[*PGrouped[PType]],g *PGrouped[*PDelimited[PExp,*PReserved]])func(*PReserved)PosFunc[PExp]{
                return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPEmptyMultiset(k,t,g,pos)}}
            },
            func(g *PGrouped[*PDelimited[PExp,*PReserved]])func(*PReserved)PosFunc[PExp]{
                return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPExplicitMultiset(k,g,pos)}}
            })
    }
	return b.BuiltinConstructor(b.Typ(), b.Exp(),
		func(t rt.Option[*PGrouped[PType]], g *PGrouped[*PDelimited[PExp, *PReserved]]) func(*PReserved) PosFunc[PExp] {
			return func(k *PReserved) PosFunc[PExp] {
				return func(pos Pos) PExp { return NewPEmptyMultiset(k, t, g, pos) }
			}
		},
		func(t *PGrouped[*PDelimited[PExp, *PReserved]]) func(*PReserved) PosFunc[PExp] {
			return func(k *PReserved) PosFunc[PExp] {
				return func(pos Pos) PExp { return NewPExplicitMultiset(k, t, pos) }
			}
		})
}

func (b *FastParserBase) MapConstructor() fastparse.P[func(*PReserved) PosFunc[PExp]] {
    if b.sourceParserMode{
        return sourceParserBuiltinCollection(b,
            func()fastparse.P[*PPairArgument[PType,PType]]{return b.PairArgument(b.Typ(),b.Typ())},b.Maplet,
            func(t sourceParserMapAnnotation,g *PGrouped[*PDelimited[*PMaplet,*PReserved]])func(*PReserved)PosFunc[PExp]{
                return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPEmptyMap(k,t,g,pos)}}
            },
            func(g *PGrouped[*PDelimited[*PMaplet,*PReserved]])func(*PReserved)PosFunc[PExp]{
                return func(k *PReserved)PosFunc[PExp]{return func(pos Pos)PExp{return sourceNewPExplicitMap(k,g,pos)}}
            })
    }
	return b.BuiltinConstructor(b.PairArgument(b.Typ(), b.Typ()), b.Maplet(),
		func(t rt.Option[*PGrouped[*PPairArgument[PType, PType]]], g *PGrouped[*PDelimited[*PMaplet, *PReserved]]) func(*PReserved) PosFunc[PExp] {
			return func(k *PReserved) PosFunc[PExp] {
				return func(pos Pos) PExp { return NewPEmptyMap(k, t, g, pos) }
			}
		},
		func(t *PGrouped[*PDelimited[*PMaplet, *PReserved]]) func(*PReserved) PosFunc[PExp] {
			return func(k *PReserved) PosFunc[PExp] {
				return func(pos Pos) PExp { return NewPExplicitMap(k, t, pos) }
			}
		})
}

func (b *FastParserBase) BuiltinConstructor[T, U, E any](types fastparse.P[T], element fastparse.P[E],
	empty func(rt.Option[*PGrouped[T]], *PGrouped[*PDelimited[E, *PReserved]]) U,
	nonEmpty func(*PGrouped[*PDelimited[E, *PReserved]]) U) fastparse.P[U] {
	return fastparse.Def("builtinConstructor", func() fastparse.P[U] {
		both := fastparse.Seq2NW(fastparse.Opt(fpLw(b.brackets(types))), b.ArgList(element))
		return fastparse.Map(fastparse.Filter(both, func(t rt.Tuple2[rt.Option[*PGrouped[T]], *PGrouped[*PDelimited[E, *PReserved]]]) bool {
			return t.F2.Inner().Length() == 0 || t.F1.IsEmpty()
		}), func(t rt.Tuple2[rt.Option[*PGrouped[T]], *PGrouped[*PDelimited[E, *PReserved]]]) U {
			if t.F2.Inner().Length() == 0 {
				return empty(t.F1, t.F2.Update(t.F2.Inner().Update([]E(nil))))
			}
			return nonEmpty(t.F2)
		})
	})
}

func (b *FastParserBase) LbracketExp() fastparse.P[PExp] {
	return b.posRule("lbracketExp", func() fastparse.P[PosFunc[PExp]] {
		op := fastparse.Alt(
			fastparse.Map(b.InhaleExhale(), func(f func(lb *PReserved, lhs PExp) PosFunc[*PInhaleExhaleExp]) func(*PReserved, PExp) PosFunc[PExp] {
				return func(lb *PReserved, lhs PExp) PosFunc[PExp] { return func(pos Pos) PExp { return f(lb, lhs)(pos) } }
			}),
			fastparse.Map(b.SeqRange(), func(f func(lb *PReserved, lhs PExp) PosFunc[*PRangeSeq]) func(*PReserved, PExp) PosFunc[PExp] {
				return func(lb *PReserved, lhs PExp) PosFunc[PExp] { return func(pos Pos) PExp { return f(lb, lhs)(pos) } }
			}))
		return fastparse.Map(fpSeq3(b.reservedSym(LBracketObj), fastparse.NoCut(b.Exp()), op), func(t rt.Tuple3[*PReserved, PExp, func(*PReserved, PExp) PosFunc[PExp]]) PosFunc[PExp] {
			return t.F3(t.F1, t.F2)
		})
	})
}

func (b *FastParserBase) InhaleExhale() fastparse.P[func(lb *PReserved, lhs PExp) PosFunc[*PInhaleExhaleExp]] {
	return fastparse.Def("inhaleExhale", func() fastparse.P[func(lb *PReserved, lhs PExp) PosFunc[*PInhaleExhaleExp]] {
		return fastparse.Map(fpSeq3(b.reservedSym(CommaObj), b.Exp(), b.reservedSym(RBracketObj)), func(t rt.Tuple3[*PReserved, PExp, *PReserved]) func(lb *PReserved, lhs PExp) PosFunc[*PInhaleExhaleExp] {
			return func(lb *PReserved, lhs PExp) PosFunc[*PInhaleExhaleExp] {
				return func(pos Pos) *PInhaleExhaleExp { return NewPInhaleExhaleExp(lb, lhs, t.F1, t.F2, t.F3, pos) }
			}
		})
	})
}

func (b *FastParserBase) SeqRange() fastparse.P[func(lb *PReserved, lhs PExp) PosFunc[*PRangeSeq]] {
	return fastparse.Def("seqRange", func() fastparse.P[func(lb *PReserved, lhs PExp) PosFunc[*PRangeSeq]] {
		return fastparse.Map(fpSeq3(b.reservedSym(DotDot), b.Exp(), b.reservedSym(RParenObj)), func(t rt.Tuple3[*PReserved, PExp, *PReserved]) func(lb *PReserved, lhs PExp) PosFunc[*PRangeSeq] {
			return func(lb *PReserved, lhs PExp) PosFunc[*PRangeSeq] {
				return func(pos Pos) *PRangeSeq { if b.sourceParserMode{return sourceNewPRangeSeq(lb,lhs,t.F1,t.F2,t.F3,pos)};return NewPRangeSeq(lb, lhs, t.F1, t.F2, t.F3, pos) }
			}
		})
	})
}

func (b *FastParserBase) Size() fastparse.P[PExp] {
	return b.posRule("size", func() fastparse.P[PosFunc[PExp]] {
		return fastparse.Map(fpSeq3(b.reservedSym(OrObj), b.Exp(), b.reservedSym(OrObj)), func(t rt.Tuple3[*PReserved, PExp, *PReserved]) PosFunc[PExp] {
			return func(pos Pos) PExp { if b.sourceParserMode{return sourceNewPSize(t.F1,t.F2,t.F3,pos)};return NewPSize(t.F1, t.F2, t.F3, pos) }
		})
	})
}

func (b *FastParserBase) Maplet() fastparse.P[*PMaplet] {
	return b.posRule("maplet", func() fastparse.P[PosFunc[*PMaplet]] {
		return fastparse.Map(fpSeq3(b.Exp(), b.reservedSym(Assign), b.Exp()), func(t rt.Tuple3[PExp, *PReserved, PExp]) PosFunc[*PMaplet] {
			return func(pos Pos) *PMaplet { if b.sourceParserMode{return sourceNewPMaplet(t.F1,t.F2,t.F3,pos)};return NewPMaplet(t.F1, t.F2, t.F3, pos) }
		})
	})
}

func (b *FastParserBase) MapDomain() fastparse.P[func(*PReserved) PosFunc[*PMapDomain]] {
    if b.sourceParserMode{return fpWrap("mapDomain", func() fastparse.P[*PGrouped[PExp]] { return b.parens(b.Exp()) }, sourceNewPMapDomain)}
	return fpWrap("mapDomain", func() fastparse.P[*PGrouped[PExp]] { return b.parens(b.Exp()) }, NewPMapDomain)
}
func (b *FastParserBase) MapRange() fastparse.P[func(*PReserved) PosFunc[*PMapRange]] {
    if b.sourceParserMode{return fpWrap("mapRange", func() fastparse.P[*PGrouped[PExp]] { return b.parens(b.Exp()) }, sourceNewPMapRange)}
	return fpWrap("mapRange", func() fastparse.P[*PGrouped[PExp]] { return b.parens(b.Exp()) }, NewPMapRange)
}
func (b *FastParserBase) NewExp() fastparse.P[func(*PReserved) PosFunc[*PNewExp]] {
    if b.sourceParserMode{return sourceParserNewExp(b)}
	return fpWrap("newExp", func() fastparse.P[*PGrouped[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]]] { return b.parens(b.NewExpFields()) }, NewPNewExp)
}

func (b *FastParserBase) NewExpFields() fastparse.P[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]] {
	return fastparse.Def("newExpFields", func() fastparse.P[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]] {
		return fastparse.Alt(fastparse.Map(b.reservedSym(StarObj), rt.Left[*PReserved, *PDelimited[*PIdnRef, *PReserved]]),
			fastparse.Def("newExpFields", func() fastparse.P[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]] {
				return fastparse.Map(b.commaDelimited(b.Idnref[*PFieldDecl](), 0), rt.Right[*PReserved, *PDelimited[*PIdnRef, *PReserved]])
			}))
	})
}

func (b *FastParserBase) FuncApp() fastparse.P[*PCall] {
    if b.sourceParserMode{return sourceParserFuncApp(b)}
	type parts = rt.Tuple2[rt.Tuple2[*PIdnRef, rt.Option[Pos]], *PGrouped[*PDelimited[PExp, *PReserved]]]
	return b.pos(fastparse.Map(fastparse.Def("funcApp", func() fastparse.P[parts] {
		blanks := fastparse.RepOf(fastparse.Lit(" "), fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1, NoWS: true})
		space := b.pos(fastparse.Map(blanks, func([]fastparse.Unit) PosFunc[Pos] { return func(pos Pos) Pos { return pos } }))
		return fastparse.Seq2NW(fastparse.Seq2NW(b.Idnref[PCallable](), fastparse.Opt(space)), b.ArgList(b.Exp()))
	}), func(t parts) PosFunc[*PCall] {
		if t.F1.F2.IsDefined() {
			b.addWarning("Whitespace between a function identifier and the opening paren is deprecated, remove the spaces", t.F1.F2.Get())
		}
		return func(pos Pos) *PCall { return NewPCall(t.F1.F1, t.F2, rt.None[rt.Tuple2[*PReserved, PType]](), pos) }
	}))
}

func (b *FastParserBase) MaybeTypedFuncApp(bracketed bool) fastparse.P[*PCall] {
	return fastparse.Def("maybeTypedFuncApp", func() fastparse.P[*PCall] {
		if !bracketed {
			return b.FuncApp()
		}
        if b.sourceParserMode{return sourceParserTypedFuncApp(b)}
		typed := fastparse.Seq2NW(b.FuncApp(), fastparse.Opt(fpLw(fastparse.Seq2(b.reservedSym(Colon), b.Typ()))))
		return b.pos(fastparse.Map(typed, func(t rt.Tuple2[*PCall, rt.Option[rt.Tuple2[*PReserved, PType]]]) PosFunc[*PCall] {
			return func(pos Pos) *PCall { return NewPCall(t.F1.CallableIdnref(), t.F1.CallArgs(), t.F2, pos) }
		}))
	})
}

func (b *FastParserBase) StmtReservedKw(allowDefine bool) fastparse.P[PStmt] {
	return b.pos(b.ReservedKwMany(
		func() fastparse.P[fastparse.Unit] {
			return fastparse.StringIn("fold", "unfold", "exhale", "assert", "inhale", "assume", "if", "while", "var", "define",
				"goto", "label", "package", "apply", "quasihavoc", "quasihavocall")
		},
		func(str string) func(Pos) fastparse.P[PosFunc[PStmt]] {
			return func(pos Pos) fastparse.P[PosFunc[PStmt]] {
				switch str {
				case "fold":
					return fpKw[PStmt](b.Fold(), FoldObj, pos)
				case "unfold":
					return fpKw[PStmt](b.Unfold(), UnfoldObj, pos)
				case "exhale":
					return fpKw[PStmt](b.Exhale(), ExhaleObj, pos)
				case "assert":
					return fpKw[PStmt](b.AssertStmt(), AssertObj, pos)
				case "inhale":
					return fpKw[PStmt](b.Inhale(), InhaleObj, pos)
				case "assume":
					return fpKw[PStmt](b.Assume(), AssumeObj, pos)
				case "if":
					return fpKw[PStmt](b.IfThenElse(), IfObj, pos)
				case "while":
					return fpKw[PStmt](b.WhileStmt(), WhileObj, pos)
				case "var":
					return fpKw[PStmt](b.LocalVars(), Var, pos)
				case "define":
					if allowDefine {
						return fpKw[PStmt](b.DefineDeclStmt(), Define, pos)
					}
					return fastparse.Fail[PosFunc[PStmt]]()
				case "goto":
					return fpKw[PStmt](b.Goto(), GotoObj, pos)
				case "label":
					return fpKw[PStmt](b.Label(), LabelObj, pos)
				case "package":
					return fpKw[PStmt](b.PackageWand(), PackageObj, pos)
				case "apply":
					return fpKw[PStmt](b.ApplyWand(), ApplyObj, pos)
				case "quasihavoc":
					return fpKw[PStmt](b.Quasihavoc(), QuasihavocObj, pos)
				case "quasihavocall":
					return fpKw[PStmt](b.Quasihavocall(), QuasihavocallObj, pos)
				}
				panic(rt.NewMatchError(str))
			}
		}))
}

func (b *FastParserBase) Stmt(allowDefine bool) fastparse.P[PStmt] {
	return fastparse.Def("stmt", func() fastparse.P[PStmt] {
		return fastparse.Alt(b.sourceOrNativeNewStmtAtStart(), b.AnnotatedStmt(),
			b.StmtReservedKw(allowDefine), fpUp[PStmt](b.StmtBlock(allowDefine)),
			fpUp[PStmt](b.Assign()), b.sourceOrNativeNewStmtAtEnd())
	})
}

func (b *FastParserBase) AnnotatedStmt() fastparse.P[PStmt] {
	return b.posRule("annotatedStmt", func() fastparse.P[PosFunc[PStmt]] {
		return fastparse.Map(fastparse.Seq2(b.Annotation(), b.Stmt(true)), func(t rt.Tuple2[*PAnnotation, PStmt]) PosFunc[PStmt] {
			return func(pos Pos) PStmt { return NewPAnnotatedStmt(t.F1, t.F2, pos) }
		})
	})
}

func (b *FastParserBase) AssignTarget() fastparse.P[PAssignTarget] {
	return fastparse.Def("assignTarget", func() fastparse.P[PAssignTarget] {
		return fastparse.Alt(fpUp[PAssignTarget](b.FieldAcc()), fpUp[PAssignTarget](b.FuncApp()), fpUp[PAssignTarget](b.Idnuse()))
	})
}

// Assign parses any of `idn`, `idn(args)` or `... := exp` (where `...` is a comma
// delimited sequence of field access, function application or identifier)
func (b *FastParserBase) Assign() fastparse.P[*PAssign] {
    if b.sourceParserMode{return sourceParserAssign(b)}
	type parts = rt.Tuple2[*PDelimited[PAssignTarget, *PReserved], rt.Option[rt.Tuple2[rt.Option[*PReserved], PExp]]]
	return b.posRule("assign", func() fastparse.P[PosFunc[*PAssign]] {
		op := fastparse.Map(b.reservedSym(Assign), rt.Some[*PReserved])
		both := fastparse.Seq2NW(b.commaDelimited(b.AssignTarget(), 1), fastparse.Opt(fpLw(fastparse.Seq2(op, b.Exp()))))
		return fastparse.Map(fastparse.Filter(both, func(a parts) bool {
			if a.F2.IsDefined() {
				return true
			}
			_, isField := a.F1.Head().(*PFieldAccess)
			return a.F1.Length() == 1 && !isField
		}), func(a parts) PosFunc[*PAssign] {
			return func(pos Pos) *PAssign {
				if a.F2.IsDefined() {
					return NewPAssign(a.F1, a.F2.Get().F1, a.F2.Get().F2, pos)
				}
				return NewPAssign(PDelimitedObj.Empty[PAssignTarget, *PReserved](), rt.None[*PReserved](), a.F1.Head().(PExp), pos)
			}
		})
	})
}

func (b *FastParserBase) Fold() fastparse.P[func(*PReserved) PosFunc[*PFold]] {
	return fpWrap("fold", b.PredicateAccessAssertion, func(k *PReserved, e PAccAssertion, pos Pos) *PFold { return NewPFold(k, e, pos) })
}
func (b *FastParserBase) Unfold() fastparse.P[func(*PReserved) PosFunc[*PUnfold]] {
	return fpWrap("unfold", b.PredicateAccessAssertion, func(k *PReserved, e PAccAssertion, pos Pos) *PUnfold { return NewPUnfold(k, e, pos) })
}
func (b *FastParserBase) Exhale() fastparse.P[func(*PReserved) PosFunc[*PExhale]] {
	return fpWrap("exhale", b.Exp, NewPExhale)
}
func (b *FastParserBase) AssertStmt() fastparse.P[func(*PReserved) PosFunc[*PAssert]] {
	return fpWrap("assertStmt", b.Exp, NewPAssert)
}
func (b *FastParserBase) Inhale() fastparse.P[func(*PReserved) PosFunc[*PInhale]] {
	return fpWrap("inhale", b.Exp, NewPInhale)
}
func (b *FastParserBase) Assume() fastparse.P[func(*PReserved) PosFunc[*PAssume]] {
	return fpWrap("assume", b.Exp, NewPAssume)
}

// Parsing Havoc statements
// Havoc statements have two forms:
// in the grammar. Note that it is still possible to express "(<exp1> ==> <exp2>) ==> <resource>
// using parentheses.

// Havocall follows a similar pattern to havoc but allows quantifying over variables.

// havocLhs is (NoCut(magicWandExp()) ~ PSymOp.Implies).?
func (b *FastParserBase) havocLhs() fastparse.P[rt.Option[rt.Tuple2[PExp, *PReserved]]] {
	return fastparse.Opt(fastparse.Seq2(fastparse.NoCut(b.MagicWandExp(false)), b.reservedSym(ImpliesObj)))
}

func (b *FastParserBase) Quasihavoc() fastparse.P[func(*PReserved) PosFunc[*PQuasihavoc]] {
    if b.sourceParserMode{return sourceParserQuasihavoc(b)}
	return fpWrap("quasihavoc", func() fastparse.P[rt.Tuple2[rt.Option[rt.Tuple2[PExp, *PReserved]], PExp]] { return fastparse.Seq2(b.havocLhs(), b.Exp()) },
		func(k *PReserved, t rt.Tuple2[rt.Option[rt.Tuple2[PExp, *PReserved]], PExp], pos Pos) *PQuasihavoc {
			return NewPQuasihavoc(k, t.F1, t.F2, pos)
		})
}

func (b *FastParserBase) Quasihavocall() fastparse.P[func(*PReserved) PosFunc[*PQuasihavocall]] {
    if b.sourceParserMode{return sourceParserQuasihavocall(b)}
	type parts = rt.Tuple4[*PDelimited[*PLogicalVarDecl, *PReserved], *PReserved, rt.Option[rt.Tuple2[PExp, *PReserved]], PExp]
	return fpWrap("quasihavocall", func() fastparse.P[parts] {
		return fpSeq4(b.NonEmptyIdnTypeList(PLogicalVarDeclObj.Apply), b.reservedSym(ColonColon), b.havocLhs(), b.Exp())
	}, func(k *PReserved, t parts, pos Pos) *PQuasihavocall { return NewPQuasihavocall(k, t.F1, t.F2, t.F3, t.F4, pos) })
}

func (b *FastParserBase) IfThenElse() fastparse.P[func(*PReserved) PosFunc[*PIf]] {
    if b.sourceParserMode{return sourceParserIf(b)}
	type parts = rt.Tuple2[rt.Tuple2[*PGrouped[PExp], *PSeqn], rt.Option[PIfContinuation]]
	return fpWrap("ifThenElse", func() fastparse.P[parts] {
		return fastparse.Seq2NW(fastparse.Seq2(b.ParenthesizedExp(), b.StmtBlock(true)), fastparse.Opt(fpLw(b.ElseIfOrElse())))
	}, func(k *PReserved, t parts, pos Pos) *PIf { return NewPIf(k, t.F1.F1, t.F1.F2, t.F2, pos) })
}

func (b *FastParserBase) StmtBlock(allowDefine bool) fastparse.P[*PSeqn] {
	return b.posRule("stmtBlock", func() fastparse.P[PosFunc[*PSeqn]] {
		return fastparse.Map(b.braces(b.SemiSeparated(b.Stmt(allowDefine))), func(ss *PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]]) PosFunc[*PSeqn] {
			return func(pos Pos) *PSeqn {
                if b.sourceParserMode{return newSourcePSeqn(ss,pos)}
                return NewPSeqn(ss,pos)
            }
		})
	})
}

// ElseIfOrElse is elseIf | elseBlock. The rule has no P(...) upstream; the parsers it refers to are deferred themselves.
func (b *FastParserBase) ElseIfOrElse() fastparse.P[PIfContinuation] {
	return fastparse.Alt(fpUp[PIfContinuation](b.ElseIf()), fpUp[PIfContinuation](b.ElseBlock()))
}

func (b *FastParserBase) ElseIf() fastparse.P[*PIf] {
    if b.sourceParserMode{return sourceParserElseIf(b)}
	return b.posRule("elseIf", func() fastparse.P[PosFunc[*PIf]] {
		head := fpSeq3(b.reservedKw(Elseif), b.ParenthesizedExp(), b.StmtBlock(true))
		return fastparse.Map(fastparse.Seq2NW(head, fastparse.Opt(fpLw(b.ElseIfOrElse()))), func(t rt.Tuple2[rt.Tuple3[*PReserved, *PGrouped[PExp], *PSeqn], rt.Option[PIfContinuation]]) PosFunc[*PIf] {
			return func(pos Pos) *PIf { return NewPIf(t.F1.F1, t.F1.F2, t.F1.F3, t.F2, pos) }
		})
	})
}

func (b *FastParserBase) ElseBlock() fastparse.P[*PElse] {
	return b.posRule("elseBlock", func() fastparse.P[PosFunc[*PElse]] {
		return fastparse.Map(fastparse.Seq2(b.reservedKw(Else), b.StmtBlock(true)), func(t rt.Tuple2[*PReserved, *PSeqn]) PosFunc[*PElse] {
			return func(pos Pos) *PElse { return NewPElse(t.F1, t.F2, pos) }
		})
	})
}

func (b *FastParserBase) WhileStmt() fastparse.P[func(*PReserved) PosFunc[*PWhile]] {
	type parts = rt.Tuple2[rt.Tuple2[*PGrouped[PExp], *PSpecs], *PSeqn]
	return fpWrap("whileStmt", func() fastparse.P[parts] {
		return fastparse.Seq2(fastparse.Seq2NW(b.ParenthesizedExp(), b.Specifications(b.Invariant())), b.StmtBlock(true))
	}, func(k *PReserved, t parts, pos Pos) *PWhile { return NewPWhile(k, t.F1.F1, t.F1.F2, t.F2, pos) })
}

// specification is P((P(kw) ~ exp).map((PSpecification.apply _).tupled).pos | ext(ctx)), the body of invariant, precondition and postcondition.
func (b *FastParserBase) specification(name string, kw PKeyword, ext func() Extension[*PSpecification]) fastparse.P[*PSpecification] {
	return fastparse.Def(name, func() fastparse.P[*PSpecification] {
		return fastparse.Alt(b.pos(fastparse.Map(fastparse.Seq2(b.reservedKw(kw), b.Exp()), func(t rt.Tuple2[*PReserved, PExp]) PosFunc[*PSpecification] {
			return func(pos Pos) *PSpecification { return NewPSpecification(t.F1, t.F2, pos) }
		})), ext())
	})
}

func (b *FastParserBase) Invariant() fastparse.P[*PSpecification] {
	return b.specification("invariant", Invariant, b.sourceOrNativeInvSpecification)
}

func (b *FastParserBase) LocalVars() fastparse.P[func(*PReserved) PosFunc[*PVars]] {
    if b.sourceParserMode{return sourceParserLocalVars(b)}
	type parts = rt.Tuple2[*PDelimited[*PLocalVarDecl, *PReserved], rt.Option[rt.Tuple2[*PReserved, PExp]]]
	return fpWrap("localVars", func() fastparse.P[parts] {
		return fastparse.Seq2NW(b.NonEmptyIdnTypeList(PLocalVarDeclObj.Apply), fastparse.Opt(fpLw(fastparse.Seq2(b.reservedSym(Assign), b.Exp()))))
	}, func(k *PReserved, t parts, pos Pos) *PVars { return NewPVars(k, t.F1, t.F2, pos) })
}

// fpMember is `k => ap: PAnnotationsPosition => mk(ap.annotations, k, t)(ap.pos)` for the member rules.
func fpMember[T, R any](mk func(ap *PAnnotationsPosition, k *PReserved, t T) R) func(T) func(*PReserved) func(*PAnnotationsPosition) R {
	return func(t T) func(*PReserved) func(*PAnnotationsPosition) R {
		return func(k *PReserved) func(*PAnnotationsPosition) R {
			return func(ap *PAnnotationsPosition) R { return mk(ap, k, t) }
		}
	}
}

func (b *FastParserBase) DefineDecl() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PDefine] {
	type parts = rt.Tuple2[rt.Tuple2[*PIdnDef, rt.Option[*PGrouped[*PDelimited[*PDefineParam, *PReserved]]]], PDefineBody]
	return fastparse.Def("defineDecl", func() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PDefine] {
		param := b.pos(fastparse.Map(b.Idndef(), func(d *PIdnDef) PosFunc[*PDefineParam] {
			return func(pos Pos) *PDefineParam { return NewPDefineParam(d, pos) }
		}))
		head := fastparse.Seq2NW(fastparse.Cut(b.Idndef()), fastparse.Opt(fpLw(fastparse.NoCut(b.ArgList(param)))))
		body := fastparse.Alt(fpUp[PDefineBody](b.StmtBlock(false)), fpUp[PDefineBody](b.Exp()))
		return fastparse.Map(fastparse.Seq2(head, body), fpMember(func(ap *PAnnotationsPosition, k *PReserved, t parts) *PDefine {
            x:=NewPDefine(ap.Annotations(), k, t.F1.F1, t.F1.F2, NewPDefineInner(t.F2), ap.Pos())
            if b.sourceParserMode{sourceBindParsedAnnotations(x,ap)}
            return x
		}))
	})
}

func (b *FastParserBase) DefineDeclStmt() fastparse.P[func(*PReserved) PosFunc[*PDefine]] {
	return fpWrap("defineDeclStmt", b.DefineDecl, func(k *PReserved, f func(*PReserved) func(*PAnnotationsPosition) *PDefine, pos Pos) *PDefine {
        if b.sourceParserMode{return f(k)(sourceNewAnnotationsPosition(sourcewriterlist.Nil[*PAnnotation](),pos))}
		return f(k)(NewPAnnotationsPosition(nil, pos))
	})
}

func (b *FastParserBase) Goto() fastparse.P[func(*PReserved) PosFunc[*PGoto]] {
	return fpWrap("goto", b.Idnref[*PLabel], NewPGoto)
}

func (b *FastParserBase) Label() fastparse.P[func(*PReserved) PosFunc[*PLabel]] {
	type parts = rt.Tuple2[*PIdnDef, *PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]]]
	return fpWrap("label", func() fastparse.P[parts] { return fastparse.Seq2NW(b.Idndef(), b.SemiSeparated(b.Invariant())) },
		func(k *PReserved, t parts, pos Pos) *PLabel {
            if b.sourceParserMode{return newSourcePLabel(k,t.F1,t.F2,pos)}
            return NewPLabel(k,t.F1,t.F2,pos)
        })
}

func (b *FastParserBase) PackageWand() fastparse.P[func(*PReserved) PosFunc[*PPackageWand]] {
    if b.sourceParserMode{return sourceParserPackageWand(b)}
	type parts = rt.Tuple2[PExp, rt.Option[*PSeqn]]
	return fpWrap("packageWand", func() fastparse.P[parts] {
		return fastparse.Seq2NW(b.MagicWandExp(false), fastparse.Opt(fpLw(b.StmtBlock(true))))
	}, func(k *PReserved, t parts, pos Pos) *PPackageWand { return NewPPackageWand(k, t.F1, t.F2, pos) })
}

func (b *FastParserBase) ApplyWand() fastparse.P[func(*PReserved) PosFunc[*PApplyWand]] {
	return fpWrap("applyWand", func() fastparse.P[PExp] { return b.MagicWandExp(false) }, NewPApplyWand)
}

// fpMemberKw is `rule.map(_(PReserved(kw)(pos)))`, with the member widened to PMember.
func fpMemberKw[T PMember](p fastparse.P[func(*PReserved) func(*PAnnotationsPosition) T], kw PReservedString, pos Pos) fastparse.P[func(*PAnnotationsPosition) PMember] {
	return fastparse.Map(p, func(f func(*PReserved) func(*PAnnotationsPosition) T) func(*PAnnotationsPosition) PMember {
		g := f(NewPReserved(kw, pos))
		return func(ap *PAnnotationsPosition) PMember { return g(ap) }
	})
}

func (b *FastParserBase) MemberReservedKw() fastparse.P[func(*PAnnotationsPosition) PMember] {
	return b.ReservedKwMany(
		func() fastparse.P[fastparse.Unit] {
			return fastparse.StringIn("import", "define", "field", "method", "domain", "function", "predicate")
		},
		func(str string) func(Pos) fastparse.P[func(*PAnnotationsPosition) PMember] {
			return func(pos Pos) fastparse.P[func(*PAnnotationsPosition) PMember] {
				switch str {
				case "import":
					return fpMemberKw(b.PreambleImport(), ImportObj, pos)
				case "define":
					return fpMemberKw(b.DefineDecl(), Define, pos)
				case "field":
					return fpMemberKw(b.FieldDecl(), FieldObj, pos)
				case "method":
					return fpMemberKw(b.MethodDecl(), PKw_MethodObj, pos)
				case "domain":
					return fpMemberKw(b.DomainDecl(), PKw_DomainObj, pos)
				case "function":
					return fpMemberKw(b.FunctionDecl(), PKw_FunctionObj, pos)
				case "predicate":
					return fpMemberKw(b.PredicateDecl(), PredicateObj, pos)
				}
				panic(rt.NewMatchError(str))
			}
		})
}

func (b *FastParserBase) ProgramMember() fastparse.P[PMember] {
	return func(ctx *fastparse.Ctx) (PMember, bool) {
		return b.Annotated(fastparse.Alt(b.sourceOrNativeNewDeclAtStart(), b.MemberReservedKw(), b.sourceOrNativeNewDeclAtEnd()))(ctx)
	}
}

func (b *FastParserBase) ProgramDecl() fastparse.P[*PProgram] {
    if b.sourceParserMode{
        return b.posRule("programDecl",func()fastparse.P[PosFunc[*PProgram]]{
            return fastparse.Map(fastparse.SourceRepList(b.ProgramMember()),func(members sourcewriterlist.List[PMember])PosFunc[*PProgram]{
                warnings:=b.sourceWarnings
                b.sourceWarnings=sourcewriterlist.Nil[*ParseWarning]()
                return func(pos Pos)*PProgram{
                    reports,known:=sourcewriterlist.CovariantView[*ParseWarning,ParseReport](warnings);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser warnings covariance"})}
                    return newSourcePProgram(sourcewriterlist.Nil[*PProgram](),members,pos,reports,nil,"")
                }
            })
        })
    }
	return b.posRule("programDecl", func() fastparse.P[PosFunc[*PProgram]] {
		return fastparse.Map(fastparse.Rep(b.ProgramMember()), func(members []PMember) PosFunc[*PProgram] {
			warnings := b.warnings_
			b.warnings_ = nil
			return func(pos Pos) *PProgram { return NewPProgram(nil, members, pos, rt.Up[ParseReport](warnings), nil, "") }
		})
	})
}

func (b *FastParserBase) PreambleImport() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PImport] {
	type file = rt.Tuple2[bool, *PStringLiteral]
	return fastparse.Def("preambleImport", func() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PImport] {
		literal := func(local bool) func(*PGrouped[*PRawString]) PosFunc[file] {
			return func(s *PGrouped[*PRawString]) PosFunc[file] {
				return func(pos Pos) file { return rt.T2(local, NewPStringLiteral(s, pos)) }
			}
		}
		name := b.pos(fastparse.Alt(fastparse.Map(b.quotes(b.RelativeFilePath()), literal(true)), fastparse.Map(b.angles(b.RelativeFilePath()), literal(false))))
		return fastparse.Map(name, fpMember(func(ap *PAnnotationsPosition, k *PReserved, t file) *PImport {
			i := NewPImport(ap.Annotations(), k, t.F2, ap.Pos())
            if b.sourceParserMode{sourceBindParsedAnnotations(i,ap);if !sourceInitPImport(i){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PImport constructor"})}}
			i.SetLocal(t.F1)
			return i
		}))
	})
}

func (b *FastParserBase) RelativeFilePath() fastparse.P[*PRawString] {
	part := fastparse.Seq2NW(fastparse.Opt(fastparse.CharIn("/")), fastparse.CharIn(".", "A-Z", "a-z", "0-9", "_\\- \n\t"))
	path := fastparse.Seq2NW(fastparse.Opt(fastparse.CharIn("~.")), fastparse.RepOf(part, fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1}))
	return b.pos(fastparse.Map(fastparse.Capture(path), fpRawString))
}

func (b *FastParserBase) DomainInterp() fastparse.P[*PDomainInterpretation] {
	return b.posRule("domainInterp", func() fastparse.P[PosFunc[*PDomainInterpretation]] {
		return fastparse.Map(fpSeq3(b.pos(fastparse.Map(b.Ident(), fpRawString)), b.reservedSym(Colon), b.StringLiteral()), func(t rt.Tuple3[*PRawString, *PReserved, *PStringLiteral]) PosFunc[*PDomainInterpretation] {
			return func(pos Pos) *PDomainInterpretation { return NewPDomainInterpretation(t.F1, t.F2, t.F3, pos) }
		})
	})
}

func (b *FastParserBase) DomainInterps() fastparse.P[*PDomainInterpretations] {
	return b.posRule("domainInterps", func() fastparse.P[PosFunc[*PDomainInterpretations]] {
		return fastparse.Map(fastparse.Seq2(b.reservedKw(Interpretation), b.ArgList(b.DomainInterp())), func(t rt.Tuple2[*PReserved, *PGrouped[*PDelimited[*PDomainInterpretation, *PReserved]]]) PosFunc[*PDomainInterpretations] {
			return func(pos Pos) *PDomainInterpretations { if b.sourceParserMode{return sourceNewPDomainInterpretations(t.F1,t.F2,pos)};return NewPDomainInterpretations(t.F1, t.F2, pos) }
		})
	})
}

func (b *FastParserBase) DomainDecl() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PDomain] {
    if b.sourceParserMode{return sourceParserDomainDecl(b)}
	type head = rt.Tuple2[rt.Tuple2[*PIdnDef, rt.Option[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]]], rt.Option[*PDomainInterpretations]]
	type parts = rt.Tuple2[head, *PGrouped[*PDelimited[PDomainMember, *ND[rt.Option[*PReserved]]]]]
	return fastparse.Map(fastparse.Def("domainDecl", func() fastparse.P[parts] {
		member := fastparse.Alt(
			fastparse.Map(b.DomainFunctionDecl(), func(f func(*PAnnotationsPosition) *PDomainFunction) func(*PAnnotationsPosition) PDomainMember {
				return func(ap *PAnnotationsPosition) PDomainMember { return f(ap) }
			}),
			fastparse.Map(b.AxiomDecl(), func(f func(*PAnnotationsPosition) *PAxiom) func(*PAnnotationsPosition) PDomainMember {
				return func(ap *PAnnotationsPosition) PDomainMember { return f(ap) }
			}))
		names := fastparse.Seq2NW(b.Idndef(), fastparse.Opt(fpLw(b.TypeList(b.DomainTypeVarDecl()))))
		return fastparse.Seq2(fastparse.Seq2NW(names, fastparse.Opt(fpLw(b.DomainInterps()))), b.braces(b.SemiSeparated(b.Annotated(member))))
	}), fpMember(func(ap *PAnnotationsPosition, k *PReserved, t parts) *PDomain {
		return NewPDomain(ap.Annotations(), k, t.F1.F1.F1, t.F1.F1.F2, t.F1.F2, t.F2, ap.Pos())
	}))
}

func (b *FastParserBase) DomainTypeVarDecl() fastparse.P[*PTypeVarDecl] {
	return b.posRule("domainTypeVarDecl", func() fastparse.P[PosFunc[*PTypeVarDecl]] {
		return fastparse.Map(b.Idndef(), func(d *PIdnDef) PosFunc[*PTypeVarDecl] {
			return func(pos Pos) *PTypeVarDecl { return NewPTypeVarDecl(d, pos) }
		})
	})
}

func (b *FastParserBase) DomainFunctionInterpretation() fastparse.P[*PDomainFunctionInterpretation] {
	return b.posRule("domainFunctionInterpretation", func() fastparse.P[PosFunc[*PDomainFunctionInterpretation]] {
		return fastparse.Map(fastparse.Seq2(b.reservedKw(Interpretation), b.StringLiteral()), func(t rt.Tuple2[*PReserved, *PStringLiteral]) PosFunc[*PDomainFunctionInterpretation] {
			return func(pos Pos) *PDomainFunctionInterpretation { return NewPDomainFunctionInterpretation(t.F1, t.F2, pos) }
		})
	})
}

// DomainFunctionSignatureParts is the tuple (function, idn, args, c, typ) returned by domainFunctionSignature.
type DomainFunctionSignatureParts = rt.Tuple5[*PReserved, *PIdnDef, *PGrouped[*PDelimited[*PDomainFunctionArg, *PReserved]], *PReserved, PType]

func (b *FastParserBase) DomainFunctionDecl() fastparse.P[func(*PAnnotationsPosition) *PDomainFunction] {
    if b.sourceParserMode{return sourceParserDomainFunctionDecl(b)}
	type parts = rt.Tuple3[rt.Option[*PReserved], DomainFunctionSignatureParts, rt.Option[*PDomainFunctionInterpretation]]
	return fastparse.Map(fastparse.Def("domainFunctionDecl", func() fastparse.P[parts] {
		return fpSeq3(fastparse.Opt(b.reservedKw(Unique)), b.DomainFunctionSignature(), fastparse.Opt(b.DomainFunctionInterpretation()))
	}), func(t parts) func(*PAnnotationsPosition) *PDomainFunction {
		return func(ap *PAnnotationsPosition) *PDomainFunction {
			s := t.F2
			return NewPDomainFunction(ap.Annotations(), t.F1, s.F1, s.F2, s.F3, s.F4, s.F5, t.F3, ap.Pos())
		}
	})
}

func (b *FastParserBase) DomainFunctionSignature() fastparse.P[DomainFunctionSignatureParts] {
	return fastparse.Def("domainFunctionSignature", func() fastparse.P[DomainFunctionSignatureParts] {
		return fpSeq5(b.reservedKw(FunctionD), b.Idndef(), b.ArgList(b.DomainFunctionArg()), b.reservedSym(Colon), b.Typ())
	})
}

func (b *FastParserBase) DomainFunctionArg() fastparse.P[*PDomainFunctionArg] {
    if b.sourceParserMode{return sourceParserDomainArg(b)}
	return fastparse.Def("domainFunctionArg", func() fastparse.P[*PDomainFunctionArg] {
		return fastparse.Alt(fastparse.Map(b.IdnTypeBinding(), PDomainFunctionArgObj.Apply), b.pos(fastparse.Map(b.Typ(), func(t PType) PosFunc[*PDomainFunctionArg] {
			return func(pos Pos) *PDomainFunctionArg { return NewPDomainFunctionArg(rt.None[*PIdnDef](), rt.None[*PReserved](), t, pos) }
		})))
	})
}

func (b *FastParserBase) FormalArg() fastparse.P[*PFormalArgDecl] {
	return fastparse.Def("formalArg", func() fastparse.P[*PFormalArgDecl] { return fastparse.Map(b.IdnTypeBinding(), PFormalArgDeclObj.Apply) })
}

func (b *FastParserBase) BracedExp() fastparse.P[*PBracedExp] {
	return b.posRule("bracedExp", func() fastparse.P[PosFunc[*PBracedExp]] {
		return fastparse.Map(b.braces(b.Exp()), func(e *PGrouped[PExp]) PosFunc[*PBracedExp] {
			return func(pos Pos) *PBracedExp { return NewPBracedExp(e, pos) }
		})
	})
}

func (b *FastParserBase) AxiomDecl() fastparse.P[func(*PAnnotationsPosition) *PAxiom] {
    if b.sourceParserMode{return sourceParserAxiom(b)}
	type parts = rt.Tuple3[*PReserved, rt.Option[*PIdnDef], *PBracedExp]
	return fastparse.Map(fastparse.Def("axiomDecl", func() fastparse.P[parts] {
		return fpSeq3(b.reservedKw(Axiom), fastparse.Opt(b.Idndef()), b.BracedExp())
	}), func(t parts) func(*PAnnotationsPosition) *PAxiom {
        return func(ap *PAnnotationsPosition) *PAxiom {
            x:=NewPAxiom(ap.Annotations(),t.F1,t.F2,t.F3,ap.Pos())
            if b.sourceParserMode{sourceBindParsedAnnotations(x,ap)}
            return x
        }
	})
}

func (b *FastParserBase) FieldDecl() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PFields] {
    if b.sourceParserMode{return sourceParserFieldDecl(b)}
	type parts = rt.Tuple2[*PDelimited[*PFieldDecl, *PReserved], rt.Option[*PReserved]]
	return fastparse.Def("fieldDecl", func() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PFields] {
		return fastparse.Map(fastparse.Seq2NW(b.NonEmptyIdnTypeList(PFieldDeclObj.Apply), fastparse.Opt(fpLw(b.reservedSym(Semi)))),
			fpMember(func(ap *PAnnotationsPosition, k *PReserved, t parts) *PFields {
				return NewPFields(ap.Annotations(), k, t.F1, t.F2, ap.Pos())
			}))
	})
}

func (b *FastParserBase) FunctionDecl() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PFunction] {
    if b.sourceParserMode{return sourceParserFunctionDecl(b)}
	type sig = rt.Tuple4[*PIdnDef, *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]], *PReserved, PType]
	type parts = rt.Tuple2[rt.Tuple2[rt.Tuple2[sig, *PSpecs], *PSpecs], rt.Option[*PBracedExp]]
	return fastparse.Def("functionDecl", func() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PFunction] {
		signature := fpSeq4(b.Idndef(), b.ArgList(b.FormalArg()), b.reservedSym(Colon), b.Typ())
		specs := fastparse.Seq2NW(fastparse.Seq2NW(signature, b.Specifications(b.Precondition())), b.Specifications(b.Postcondition()))
		return fastparse.Map(fastparse.Seq2NW(specs, fastparse.Opt(fpLw(b.BracedExp()))), fpMember(func(ap *PAnnotationsPosition, k *PReserved, t parts) *PFunction {
			s := t.F1.F1.F1
			return NewPFunction(ap.Annotations(), k, s.F1, s.F2, s.F3, s.F4, t.F1.F1.F2, t.F1.F2, t.F2, ap.Pos())
		}))
	})
}

func (b *FastParserBase) Specifications(kw fastparse.P[*PSpecification]) fastparse.P[*PSpecs] {
	return b.posRule("specifications", func() fastparse.P[PosFunc[*PSpecs]] {
		return fastparse.Map(b.SemiSeparated(kw), func(s *PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]]) PosFunc[*PSpecs] {
			return func(pos Pos) *PSpecs {
                if b.sourceParserMode{return newSourcePSpecs(s,pos)}
                return NewPSpecs(s,pos)
            }
		})
	})
}

func (b *FastParserBase) Precondition() fastparse.P[*PSpecification] {
	return b.specification("precondition", Requires, b.sourceOrNativePreSpecification)
}
func (b *FastParserBase) Postcondition() fastparse.P[*PSpecification] {
	return b.specification("postcondition", Ensures, b.sourceOrNativePostSpecification)
}

func (b *FastParserBase) PredicateDecl() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PPredicate] {
    if b.sourceParserMode{return sourceParserPredicateDecl(b)}
	type parts = rt.Tuple2[rt.Tuple2[*PIdnDef, *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]]], rt.Option[*PBracedExp]]
	return fastparse.Map(fastparse.Def("predicateDecl", func() fastparse.P[parts] {
		return fastparse.Seq2NW(fastparse.Seq2(b.Idndef(), b.ArgList(b.FormalArg())), fastparse.Opt(fpLw(b.BracedExp())))
	}), fpMember(func(ap *PAnnotationsPosition, k *PReserved, t parts) *PPredicate {
		return NewPPredicate(ap.Annotations(), k, t.F1.F1, t.F1.F2, t.F2, ap.Pos())
	}))
}

func (b *FastParserBase) MethodDecl() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PMethod] {
    if b.sourceParserMode{return sourceParserMethodDecl(b)}
	type sig = rt.Tuple2[rt.Tuple2[*PIdnDef, *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]]], rt.Option[*PMethodReturns]]
	type parts = rt.Tuple2[rt.Tuple2[rt.Tuple2[sig, *PSpecs], *PSpecs], rt.Option[*PSeqn]]
	return fastparse.Def("methodDecl", func() fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PMethod] {
		signature := fastparse.Seq2NW(fastparse.Seq2(b.Idndef(), b.ArgList(b.FormalArg())), fastparse.Opt(fpLw(b.MethodReturns())))
		specs := fastparse.Seq2NW(fastparse.Seq2NW(signature, b.Specifications(b.Precondition())), b.Specifications(b.Postcondition()))
		return fastparse.Map(fastparse.Seq2NW(specs, fastparse.Opt(fpLw(b.StmtBlock(true)))), fpMember(func(ap *PAnnotationsPosition, k *PReserved, t parts) *PMethod {
			s := t.F1.F1.F1
			return NewPMethod(ap.Annotations(), k, s.F1.F1, s.F1.F2, s.F2, t.F1.F1.F2, t.F1.F2, t.F2, ap.Pos())
		}))
	})
}

func (b *FastParserBase) MethodReturns() fastparse.P[*PMethodReturns] {
	return b.posRule("methodReturns", func() fastparse.P[PosFunc[*PMethodReturns]] {
		return fastparse.Map(fastparse.Seq2(b.reservedKw(Returns), b.ArgList(fastparse.Map(b.IdnTypeBinding(), PFormalReturnDeclObj.Apply))), func(t rt.Tuple2[*PReserved, *PGrouped[*PDelimited[*PFormalReturnDecl, *PReserved]]]) PosFunc[*PMethodReturns] {
			return func(pos Pos) *PMethodReturns { return NewPMethodReturns(t.F1, t.F2, pos) }
		})
	})
}

func (b *FastParserBase) EntireProgram() fastparse.P[*PProgram] {
	return fastparse.Def("entireProgram", func() fastparse.P[*PProgram] {
		return fpLeft(fastparse.Seq2(fpRight(fastparse.Seq2(fastparse.Start, b.ProgramDecl())), fastparse.End))
	})
}

func (b *FastParserBase) End() fastparse.P[fastparse.Unit] {
	return fpUnit(fastparse.Seq2(fastparse.Pass, fastparse.End))
}

func (b *FastParserBase) ParseFile(file *rt.Path, s string) *PProgram {
	////
	// Setup
	////

	b.file_ = file
	if b.sourceParserMode{
        offsets,known:=sourceNewParserLineOffsets(s)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser line offsets"})}
        b.sourceLineOffsets=offsets;b.line_offset_=offsets.native
    }else{
        lines := rt.LinesWithSeparators(s)
        b.line_offset_ = make([]int, len(lines))
        offset := 0
        for i, line := range lines {
            b.line_offset_[i] = offset
            offset += len([]rune(line))
        }
    }

	////
	// Parsing
	////

	// Assume entire file is correct and try parsing it quickly
	if quick := fastparse.Parse(s, b.EntireProgram(), b.whitespace_, false, 0); quick.IsSuccess() {
		value := quick.Value()
		if b.sourceParserMode{if !sourceSetParserProgramOffsets(b,value){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser immutable offset array"})}}else{value.SetOffsets(b.line_offset_)}
		value.SetRawProgram(s)
		return value
	}
	// There was a parsing error, parse member by member to get all errors
	startIndex := 0
	var members []PMember
	var errors []ParseReport
    var sourceMembers sourcewriterlist.List[PMember]
    var sourceErrors sourcewriterlist.List[ParseReport]
    if b.sourceParserMode{sourceMembers=sourcewriterlist.Nil[PMember]();sourceErrors=sourcewriterlist.Nil[ParseReport]()}
	logFailure := true

	filePos := func(index int) *FilePosition {
		line, col := b.lineCol_.GetPos(index)
		return NewFilePosition(b.file_, line, col)
	}
	res := fastparse.Parse(s, b.End(), b.whitespace_, false, 0)
	for !res.IsSuccess() {
		startIndex = res.Failure().Index
		member := fastparse.Parse(s, b.ProgramMember(), b.whitespace_, false, startIndex)
		if member.IsSuccess() {
			newIndex := member.Index()
            if b.sourceParserMode{sourceMembers=sourcewriterlist.AppendOne(sourceMembers,member.Value())}else{members=append(members,member.Value())}
			rt.Assert(startIndex < newIndex, nil)
			startIndex = newIndex
			logFailure = true
		} else {
			fail := member.Failure()
			// Advance index
			if startIndex < fail.Index {
				// We partially parsed a member, but then failed to parse the rest.
				// We should log the failure regardless of the previous iteration.
				startIndex = fail.Index
				logFailure = true
			} else {
				// We failed to parse anything, so simply advance by one character.
				// We may want to do this advancing using e.g. negative lookahead
				// for `programMember` with fastparse if this is too slow. Failure
				// will be logged only if previous iteration was a success.
				startIndex += 1
			}
			// Log failure
			if logFailure {
				trace := fail.Extra().Trace()
				fullStack := fastparse.FormatStack(trace.Input, trace.Stack)
				msg := fmt.Sprintf("%s. Occurred while parsing: %s", trace.AggregateMsg(), fullStack)
				fPos := filePos(trace.Index)
				if b.sourceParserMode{
                    pos,k:=newSourceDiagnosticPosition(fPos.File(),fPos,sourceoption.Some[HasLineColumn](fPos));if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser error position"})}
                    sourceErrors=sourcewriterlist.AppendOne(sourceErrors,ParseReport(sourceDiagnosticReportRequired[*ParseError](1,msg,pos)))
                }else{pos:=SourcePositionObj.Apply2(fPos.File(),fPos,fPos);errors=append(errors,NewParseError(msg,pos))}
				logFailure = false
			}
		}
		res = fastparse.Parse(s, b.End(), b.whitespace_, false, startIndex)
	}
    if b.sourceParserMode{
        warnings:=b.sourceWarnings
        b.sourceWarnings=sourcewriterlist.Nil[*ParseWarning]()
        pos:=rt.T2[Position,Position](filePos(0),filePos(res.Index()))
        reports,known:=sourcewriterlist.CovariantView[*ParseWarning,ParseReport](warnings)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser fallback warning covariance"})}
        return newSourcePProgram(sourcewriterlist.Nil[*PProgram](),sourceMembers,pos,sourcewriterlist.Concat(sourceErrors,reports),nil,"")
    }
	warnings := b.warnings_
	b.warnings_ = nil
	pos := rt.T2[Position, Position](filePos(0), filePos(res.Index()))
	return NewPProgram(nil, members, pos, rt.Concat(errors, rt.Up[ParseReport](warnings)), nil, "")
}

// ParserExtensionT is object ParserExtension extends ParserPluginTemplate, a member of FastParser (see FastParserBase.ParserExtension).
//
// These private variables are the storage variables for each of the extensions.
// As the parser are evaluated lazily, it is possible for us to stores extra parsing sequences in these variables
// and after the plugins are loaded, the parsers are added to these variables and when any parser is required,
// can be referenced back.
//
// For more details regarding the functionality of each of these initial parser extensions
// and other hooks for the parser extension, please refer to ParserPluginTemplate.scala
type ParserExtensionT struct {
	ParserPluginTemplateBase
	newDeclAtEnd_      rt.Option[Extension[func(*PAnnotationsPosition) PMember]]
	newDeclAtStart_    rt.Option[Extension[func(*PAnnotationsPosition) PMember]]
	newExpAtEnd_       rt.Option[Extension[PExp]]
	newExpAtStart_     rt.Option[Extension[PExp]]
	newStmtAtEnd_      rt.Option[Extension[PStmt]]
	newStmtAtStart_    rt.Option[Extension[PStmt]]
	preSpecification_  rt.Option[Extension[*PSpecification]]
	postSpecification_ rt.Option[Extension[*PSpecification]]
	invSpecification_  rt.Option[Extension[*PSpecification]]
	extendedKeywords_  rt.Set[PKeyword]
}

func newParserExtensionT() *ParserExtensionT {
	return &ParserExtensionT{extendedKeywords_: rt.SetOf[PKeyword]()}
}

func (*ParserExtensionT) Is_ParserPluginTemplate() {}

// NewDeclAtStart is _newDeclAtStart match { case None => super.newDeclAtStart; case Some(ext) => ext }.
func (x *ParserExtensionT) NewDeclAtStart() Extension[func(*PAnnotationsPosition) PMember] {
	if x.newDeclAtStart_.IsDefined() {
		return x.newDeclAtStart_.Get()
	}
	return x.ParserPluginTemplateBase.NewDeclAtStart()
}

// NewDeclAtEnd is _newDeclAtEnd match { case None => super.newDeclAtEnd; case Some(ext) => ext }.
func (x *ParserExtensionT) NewDeclAtEnd() Extension[func(*PAnnotationsPosition) PMember] {
	if x.newDeclAtEnd_.IsDefined() {
		return x.newDeclAtEnd_.Get()
	}
	return x.ParserPluginTemplateBase.NewDeclAtEnd()
}

// NewStmtAtEnd is _newStmtAtEnd match { case None => super.newStmtAtEnd; case Some(ext) => ext }.
func (x *ParserExtensionT) NewStmtAtEnd() Extension[PStmt] {
	if x.newStmtAtEnd_.IsDefined() {
		return x.newStmtAtEnd_.Get()
	}
	return x.ParserPluginTemplateBase.NewStmtAtEnd()
}

// NewStmtAtStart is _newStmtAtStart match { case None => super.newStmtAtStart; case Some(ext) => ext }.
func (x *ParserExtensionT) NewStmtAtStart() Extension[PStmt] {
	if x.newStmtAtStart_.IsDefined() {
		return x.newStmtAtStart_.Get()
	}
	return x.ParserPluginTemplateBase.NewStmtAtStart()
}

// NewExpAtEnd is _newExpAtEnd match { case None => super.newExpAtEnd; case Some(ext) => ext }.
func (x *ParserExtensionT) NewExpAtEnd() Extension[PExp] {
	if x.newExpAtEnd_.IsDefined() {
		return x.newExpAtEnd_.Get()
	}
	return x.ParserPluginTemplateBase.NewExpAtEnd()
}

// NewExpAtStart is _newExpAtStart match { case None => super.newExpAtStart; case Some(ext) => ext }.
func (x *ParserExtensionT) NewExpAtStart() Extension[PExp] {
	if x.newExpAtStart_.IsDefined() {
		return x.newExpAtStart_.Get()
	}
	return x.ParserPluginTemplateBase.NewExpAtStart()
}

// PreSpecification is _preSpecification match { case None => super.preSpecification; case Some(ext) => ext }.
func (x *ParserExtensionT) PreSpecification() Extension[*PSpecification] {
	if x.preSpecification_.IsDefined() {
		return x.preSpecification_.Get()
	}
	return x.ParserPluginTemplateBase.PreSpecification()
}

// PostSpecification is _postSpecification match { case None => super.postSpecification; case Some(ext) => ext }.
func (x *ParserExtensionT) PostSpecification() Extension[*PSpecification] {
	if x.postSpecification_.IsDefined() {
		return x.postSpecification_.Get()
	}
	return x.ParserPluginTemplateBase.PostSpecification()
}

// InvSpecification is _invSpecification match { case None => super.invSpecification; case Some(ext) => ext }.
func (x *ParserExtensionT) InvSpecification() Extension[*PSpecification] {
	if x.invSpecification_.IsDefined() {
		return x.invSpecification_.Get()
	}
	return x.ParserPluginTemplateBase.InvSpecification()
}

// ExtendedKeywords is _extendedKeywords.
func (x *ParserExtensionT) ExtendedKeywords() rt.Set[PKeyword] { return x.extendedKeywords_ }

// AddNewDeclAtEnd is _newDeclAtEnd match { case None => _newDeclAtEnd = Some(t); case Some(s) => _newDeclAtEnd = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewDeclAtEnd(t Extension[func(*PAnnotationsPosition) PMember]) {
	if x.newDeclAtEnd_.IsDefined() {
		x.newDeclAtEnd_ = rt.Some(ParserPluginTemplateObj.Combine(x.newDeclAtEnd_.Get(), t))
	} else {
		x.newDeclAtEnd_ = rt.Some(t)
	}
}

// AddNewDeclAtStart is _newDeclAtStart match { case None => _newDeclAtStart = Some(t); case Some(s) => _newDeclAtStart = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewDeclAtStart(t Extension[func(*PAnnotationsPosition) PMember]) {
	if x.newDeclAtStart_.IsDefined() {
		x.newDeclAtStart_ = rt.Some(ParserPluginTemplateObj.Combine(x.newDeclAtStart_.Get(), t))
	} else {
		x.newDeclAtStart_ = rt.Some(t)
	}
}

// AddNewExpAtEnd is _newExpAtEnd match { case None => _newExpAtEnd = Some(t); case Some(s) => _newExpAtEnd = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewExpAtEnd(t Extension[PExp]) {
	if x.newExpAtEnd_.IsDefined() {
		x.newExpAtEnd_ = rt.Some(ParserPluginTemplateObj.Combine(x.newExpAtEnd_.Get(), t))
	} else {
		x.newExpAtEnd_ = rt.Some(t)
	}
}

// AddNewExpAtStart is _newExpAtStart match { case None => _newExpAtStart = Some(t); case Some(s) => _newExpAtStart = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewExpAtStart(t Extension[PExp]) {
	if x.newExpAtStart_.IsDefined() {
		x.newExpAtStart_ = rt.Some(ParserPluginTemplateObj.Combine(x.newExpAtStart_.Get(), t))
	} else {
		x.newExpAtStart_ = rt.Some(t)
	}
}

// AddNewStmtAtEnd is _newStmtAtEnd match { case None => _newStmtAtEnd = Some(t); case Some(s) => _newStmtAtEnd = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewStmtAtEnd(t Extension[PStmt]) {
	if x.newStmtAtEnd_.IsDefined() {
		x.newStmtAtEnd_ = rt.Some(ParserPluginTemplateObj.Combine(x.newStmtAtEnd_.Get(), t))
	} else {
		x.newStmtAtEnd_ = rt.Some(t)
	}
}

// AddNewStmtAtStart is _newStmtAtStart match { case None => _newStmtAtStart = Some(t); case Some(s) => _newStmtAtStart = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewStmtAtStart(t Extension[PStmt]) {
	if x.newStmtAtStart_.IsDefined() {
		x.newStmtAtStart_ = rt.Some(ParserPluginTemplateObj.Combine(x.newStmtAtStart_.Get(), t))
	} else {
		x.newStmtAtStart_ = rt.Some(t)
	}
}

// AddNewPreCondition is _preSpecification match { case None => _preSpecification = Some(t); case Some(s) => _preSpecification = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewPreCondition(t Extension[*PSpecification]) {
	if x.preSpecification_.IsDefined() {
		x.preSpecification_ = rt.Some(ParserPluginTemplateObj.Combine(x.preSpecification_.Get(), t))
	} else {
		x.preSpecification_ = rt.Some(t)
	}
}

// AddNewPostCondition is _postSpecification match { case None => _postSpecification = Some(t); case Some(s) => _postSpecification = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewPostCondition(t Extension[*PSpecification]) {
	if x.postSpecification_.IsDefined() {
		x.postSpecification_ = rt.Some(ParserPluginTemplateObj.Combine(x.postSpecification_.Get(), t))
	} else {
		x.postSpecification_ = rt.Some(t)
	}
}

// AddNewInvariantCondition is _invSpecification match { case None => _invSpecification = Some(t); case Some(s) => _invSpecification = Some(combine(s, t)) }.
func (x *ParserExtensionT) AddNewInvariantCondition(t Extension[*PSpecification]) {
	if x.invSpecification_.IsDefined() {
		x.invSpecification_ = rt.Some(ParserPluginTemplateObj.Combine(x.invSpecification_.Get(), t))
	} else {
		x.invSpecification_ = rt.Some(t)
	}
}

// AddNewKeywords is _extendedKeywords ++= t.
func (x *ParserExtensionT) AddNewKeywords(t rt.Set[PKeyword]) {
	x.extendedKeywords_ = x.extendedKeywords_.Union(t)
}

///////////////////////////////////////////////////////////////////////////
// Package-level forms of the generic members of FastParser (call form `func` of the member table).

// FastParser_ReservedSymMany is FastParser.reservedSymMany.
func FastParser_ReservedSymMany(fp FastParserHost, clashes rt.Option[fastparse.P[fastparse.Unit]], s func() fastparse.P[fastparse.Unit], f func(string) PSymbol) fastparse.P[*PReserved] {
	return fp.Base().ReservedSymMany(clashes, s, f)
}

// FastParser_ReservedKwMany is FastParser.reservedKwMany.
func FastParser_ReservedKwMany[U any](fp FastParserHost, s func() fastparse.P[fastparse.Unit], f func(string) func(Pos) fastparse.P[U]) fastparse.P[U] {
	return fp.Base().ReservedKwMany(s, f)
}

// FastParser_ArgList is FastParser.argList.
func FastParser_ArgList[T any](fp FastParserHost, p fastparse.P[T]) fastparse.P[*PGrouped[*PDelimited[T, *PReserved]]] {
	return fp.Base().ArgList(p)
}

// FastParser_TypeList is FastParser.typeList.
func FastParser_TypeList[T any](fp FastParserHost, p fastparse.P[T]) fastparse.P[*PGrouped[*PDelimited[T, *PReserved]]] {
	return fp.Base().TypeList(p)
}

// FastParser_SemiSeparated is FastParser.semiSeparated.
func FastParser_SemiSeparated[T any](fp FastParserHost, p fastparse.P[T]) fastparse.P[*PDelimited[T, *ND[rt.Option[*PReserved]]]] {
	return fp.Base().SemiSeparated(p)
}

// FastParser_FoldPExp is FastParser.foldPExp.
func FastParser_FoldPExp[E PExp](fp FastParserHost, e PExp, es []*SuffixedExpressionGenerator[E]) PExp {
	return fp.Base().FoldPExp(e, es)
}

// FastParser_AtomReservedKw is FastParser.atomReservedKw.
func FastParser_AtomReservedKw(fp FastParserHost) fastparse.P[PExp] {
	return fp.Base().AtomReservedKw()
}

// FastParser_AtomParen is FastParser.atomParen.
func FastParser_AtomParen(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().AtomParen(bracketed)
}

// FastParser_StringLiteral is FastParser.stringLiteral.
func FastParser_StringLiteral(fp FastParserHost) fastparse.P[*PStringLiteral] {
	return fp.Base().StringLiteral()
}

// FastParser_Annotation is FastParser.annotation.
func FastParser_Annotation(fp FastParserHost) fastparse.P[*PAnnotation] {
	return fp.Base().Annotation()
}

// FastParser_Annotated is FastParser.annotated.
func FastParser_Annotated[T any](fp FastParserHost, inner fastparse.P[func(*PAnnotationsPosition) T]) fastparse.P[T] {
	return fp.Base().Annotated(inner)
}

// FastParser_AnnotatedAtom is FastParser.annotatedAtom.
func FastParser_AnnotatedAtom(fp FastParserHost) fastparse.P[PExp] {
	return fp.Base().AnnotatedAtom()
}

// FastParser_Result is FastParser.result.
func FastParser_Result(fp FastParserHost) fastparse.P[*PResultLit] {
	return fp.Base().Result()
}

// FastParser_UnExp is FastParser.unExp.
func FastParser_UnExp(fp FastParserHost) fastparse.P[*PUnExp] {
	return fp.Base().UnExp()
}

// FastParser_StrInteger is FastParser.strInteger.
func FastParser_StrInteger(fp FastParserHost) fastparse.P[string] {
	return fp.Base().StrInteger()
}

// FastParser_Integer is FastParser.integer.
func FastParser_Integer(fp FastParserHost) fastparse.P[*PIntLit] {
	return fp.Base().Integer()
}

// FastParser_Identifier is FastParser.identifier.
func FastParser_Identifier(fp FastParserHost) fastparse.P[fastparse.Unit] {
	return fp.Base().Identifier()
}

// FastParser_AnnotationIdentifier is FastParser.annotationIdentifier.
func FastParser_AnnotationIdentifier(fp FastParserHost) fastparse.P[*PRawString] {
	return fp.Base().AnnotationIdentifier()
}

// FastParser_Ident is FastParser.ident.
func FastParser_Ident(fp FastParserHost) fastparse.P[string] {
	return fp.Base().Ident()
}

// FastParser_Idnuse is FastParser.idnuse.
func FastParser_Idnuse(fp FastParserHost) fastparse.P[*PIdnUseExp] {
	return fp.Base().Idnuse()
}

// FastParser_Idnref is FastParser.idnref.
func FastParser_Idnref[T PDeclarationInner](fp FastParserHost) fastparse.P[*PIdnRef] {
	return fp.Base().Idnref[T]()
}

// FastParser_OldLabel is FastParser.oldLabel.
func FastParser_OldLabel(fp FastParserHost) fastparse.P[rt.Either[*PReserved, *PIdnRef]] {
	return fp.Base().OldLabel()
}

// FastParser_Old is FastParser.old.
func FastParser_Old(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*POldExp]] {
	return fp.Base().Old()
}

// FastParser_MagicWandExp is FastParser.magicWandExp.
func FastParser_MagicWandExp(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().MagicWandExp(bracketed)
}

// FastParser_RealMagicWandExp is FastParser.realMagicWandExp.
func FastParser_RealMagicWandExp(fp FastParserHost) fastparse.P[*PMagicWandExp] {
	return fp.Base().RealMagicWandExp()
}

// FastParser_ImplExp is FastParser.implExp.
func FastParser_ImplExp(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().ImplExp(bracketed)
}

// FastParser_IffExp is FastParser.iffExp.
func FastParser_IffExp(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().IffExp(bracketed)
}

// FastParser_IteExpr is FastParser.iteExpr.
func FastParser_IteExpr(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().IteExpr(bracketed)
}

// FastParser_ExpParen is FastParser.expParen.
func FastParser_ExpParen(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().ExpParen(bracketed)
}

// FastParser_Exp is FastParser.exp.
func FastParser_Exp(fp FastParserHost) fastparse.P[PExp] {
	return fp.Base().Exp()
}

// FastParser_ParenthesizedExp is FastParser.parenthesizedExp.
func FastParser_ParenthesizedExp(fp FastParserHost) fastparse.P[*PGrouped[PExp]] {
	return fp.Base().ParenthesizedExp()
}

// FastParser_IndexSuffix is FastParser.indexSuffix.
func FastParser_IndexSuffix(fp FastParserHost) fastparse.P[IndexSuffixFunc] {
	return fp.Base().IndexSuffix()
}

// FastParser_FieldAccess is FastParser.fieldAccess.
func FastParser_FieldAccess(fp FastParserHost) fastparse.P[*SuffixedExpressionGenerator[PExp]] {
	return fp.Base().FieldAccess()
}

// FastParser_SliceEnd is FastParser.sliceEnd.
func FastParser_SliceEnd(fp FastParserHost) fastparse.P[IndexFunc] {
	return fp.Base().SliceEnd()
}

// FastParser_IndexContinue is FastParser.indexContinue.
func FastParser_IndexContinue(fp FastParserHost) fastparse.P[IndexFunc] {
	return fp.Base().IndexContinue()
}

// FastParser_Index is FastParser.index.
func FastParser_Index(fp FastParserHost) fastparse.P[*SuffixedExpressionGenerator[PExp]] {
	return fp.Base().Index()
}

// FastParser_Suffix is FastParser.suffix.
func FastParser_Suffix(fp FastParserHost) fastparse.P[*SuffixedExpressionGenerator[PExp]] {
	return fp.Base().Suffix()
}

// FastParser_SuffixExpr is FastParser.suffixExpr.
func FastParser_SuffixExpr(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().SuffixExpr(bracketed)
}

// FastParser_TermOp is FastParser.termOp.
func FastParser_TermOp(fp FastParserHost) fastparse.P[*PReserved] {
	return fp.Base().TermOp()
}

// FastParser_Term is FastParser.term.
func FastParser_Term(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().Term(bracketed)
}

// FastParser_Termd is FastParser.termd.
func FastParser_Termd(fp FastParserHost) fastparse.P[*SuffixedExpressionGenerator[PBinExp]] {
	return fp.Base().Termd()
}

// FastParser_SumOp is FastParser.sumOp.
func FastParser_SumOp(fp FastParserHost) fastparse.P[*PReserved] {
	return fp.Base().SumOp()
}

// FastParser_Sum is FastParser.sum.
func FastParser_Sum(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().Sum(bracketed)
}

// FastParser_Sumd is FastParser.sumd.
func FastParser_Sumd(fp FastParserHost) fastparse.P[*SuffixedExpressionGenerator[PBinExp]] {
	return fp.Base().Sumd()
}

// FastParser_CmpOp is FastParser.cmpOp.
func FastParser_CmpOp(fp FastParserHost) fastparse.P[*PReserved] {
	return fp.Base().CmpOp()
}

// FastParser_Cmpd is FastParser.cmpd.
func FastParser_Cmpd(fp FastParserHost) fastparse.P[func(PExp) *SuffixedExpressionGenerator[PBinExp]] {
	return fp.Base().Cmpd()
}

// FastParser_CmpExp is FastParser.cmpExp.
func FastParser_CmpExp(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().CmpExp(bracketed)
}

// FastParser_EqOp is FastParser.eqOp.
func FastParser_EqOp(fp FastParserHost) fastparse.P[*PReserved] {
	return fp.Base().EqOp()
}

// FastParser_EqExpParen is FastParser.eqExpParen.
func FastParser_EqExpParen(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().EqExpParen(bracketed)
}

// FastParser_EqExp is FastParser.eqExp.
func FastParser_EqExp(fp FastParserHost) fastparse.P[PExp] {
	return fp.Base().EqExp()
}

// FastParser_AndExp is FastParser.andExp.
func FastParser_AndExp(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().AndExp(bracketed)
}

// FastParser_OrExp is FastParser.orExp.
func FastParser_OrExp(fp FastParserHost, bracketed bool) fastparse.P[PExp] {
	return fp.Base().OrExp(bracketed)
}

// FastParser_PairArgument is FastParser.pairArgument.
func FastParser_PairArgument[T, U any](fp FastParserHost, t fastparse.P[T], u fastparse.P[U]) fastparse.P[*PPairArgument[T, U]] {
	return fp.Base().PairArgument(t, u)
}

// FastParser_MaybePairArgument is FastParser.maybePairArgument.
func FastParser_MaybePairArgument[T, U any](fp FastParserHost, t fastparse.P[T], u fastparse.P[U]) fastparse.P[*PMaybePairArgument[T, U]] {
	return fp.Base().MaybePairArgument(t, u)
}

// FastParser_AccessPredImpl is FastParser.accessPredImpl.
func FastParser_AccessPredImpl(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PAccPred]] {
	return fp.Base().AccessPredImpl()
}

// FastParser_AccessPred is FastParser.accessPred.
func FastParser_AccessPred(fp FastParserHost) fastparse.P[*PAccPred] {
	return fp.Base().AccessPred()
}

// FastParser_ResAcc is FastParser.resAcc.
func FastParser_ResAcc(fp FastParserHost) fastparse.P[PResourceAccess] {
	return fp.Base().ResAcc()
}

// FastParser_LocAcc is FastParser.locAcc.
func FastParser_LocAcc(fp FastParserHost) fastparse.P[PLocationAccess] {
	return fp.Base().LocAcc()
}

// FastParser_FieldAcc is FastParser.fieldAcc.
func FastParser_FieldAcc(fp FastParserHost) fastparse.P[*PFieldAccess] {
	return fp.Base().FieldAcc()
}

// FastParser_PredAcc is FastParser.predAcc.
func FastParser_PredAcc(fp FastParserHost) fastparse.P[*PCall] {
	return fp.Base().PredAcc()
}

// FastParser_Perm is FastParser.perm.
func FastParser_Perm(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PCurPerm]] {
	return fp.Base().Perm()
}

// FastParser_Let is FastParser.let.
func FastParser_Let(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().Let()
}

// FastParser_Idndef is FastParser.idndef.
func FastParser_Idndef(fp FastParserHost) fastparse.P[*PIdnDef] {
	return fp.Base().Idndef()
}

// FastParser_Forall is FastParser.forall.
func FastParser_Forall(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().Forall()
}

// FastParser_Exists is FastParser.exists.
func FastParser_Exists(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().Exists()
}

// FastParser_NonEmptyIdnTypeList is FastParser.nonEmptyIdnTypeList.
func FastParser_NonEmptyIdnTypeList[T any](fp FastParserHost, f func(*PIdnTypeBinding) T) fastparse.P[*PDelimited[T, *PReserved]] {
	return fp.Base().NonEmptyIdnTypeList(f)
}

// FastParser_IdnTypeBinding is FastParser.idnTypeBinding.
func FastParser_IdnTypeBinding(fp FastParserHost) fastparse.P[*PIdnTypeBinding] {
	return fp.Base().IdnTypeBinding()
}

// FastParser_TypReservedKw is FastParser.typReservedKw.
func FastParser_TypReservedKw(fp FastParserHost) fastparse.P[PType] {
	return fp.Base().TypReservedKw()
}

// FastParser_Typ is FastParser.typ.
func FastParser_Typ(fp FastParserHost) fastparse.P[PType] {
	return fp.Base().Typ()
}

// FastParser_DomainTyp is FastParser.domainTyp.
func FastParser_DomainTyp(fp FastParserHost) fastparse.P[*PDomainType] {
	return fp.Base().DomainTyp()
}

// FastParser_SeqType is FastParser.seqType.
func FastParser_SeqType(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PSeqType]] {
	return fp.Base().SeqType()
}

// FastParser_SetType is FastParser.setType.
func FastParser_SetType(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PSetType]] {
	return fp.Base().SetType()
}

// FastParser_MultisetType is FastParser.multisetType.
func FastParser_MultisetType(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PMultisetType]] {
	return fp.Base().MultisetType()
}

// FastParser_MapType is FastParser.mapType.
func FastParser_MapType(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PMapType]] {
	return fp.Base().MapType()
}

// FastParser_MacroType is FastParser.macroType.
func FastParser_MacroType(fp FastParserHost) fastparse.P[*PMacroType] {
	return fp.Base().MacroType()
}

// FastParser_Trigger is FastParser.trigger.
func FastParser_Trigger(fp FastParserHost) fastparse.P[*PTrigger] {
	return fp.Base().Trigger()
}

// FastParser_Forperm is FastParser.forperm.
func FastParser_Forperm(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().Forperm()
}

// FastParser_Unfolding is FastParser.unfolding.
func FastParser_Unfolding(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().Unfolding()
}

// FastParser_Applying is FastParser.applying.
func FastParser_Applying(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().Applying()
}

// FastParser_Asserting is FastParser.asserting.
func FastParser_Asserting(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().Asserting()
}

// FastParser_PredicateAccessAssertion is FastParser.predicateAccessAssertion.
func FastParser_PredicateAccessAssertion(fp FastParserHost) fastparse.P[PAccAssertion] {
	return fp.Base().PredicateAccessAssertion()
}

// FastParser_SetConstructor is FastParser.setConstructor.
func FastParser_SetConstructor(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().SetConstructor()
}

// FastParser_SeqConstructor is FastParser.seqConstructor.
func FastParser_SeqConstructor(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().SeqConstructor()
}

// FastParser_MultisetConstructor is FastParser.multisetConstructor.
func FastParser_MultisetConstructor(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().MultisetConstructor()
}

// FastParser_MapConstructor is FastParser.mapConstructor.
func FastParser_MapConstructor(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[PExp]] {
	return fp.Base().MapConstructor()
}

// FastParser_BuiltinConstructor is FastParser.builtinConstructor.
func FastParser_BuiltinConstructor[T, U, E any](fp FastParserHost, types fastparse.P[T], element fastparse.P[E], empty func(rt.Option[*PGrouped[T]], *PGrouped[*PDelimited[E, *PReserved]]) U, nonEmpty func(*PGrouped[*PDelimited[E, *PReserved]]) U) fastparse.P[U] {
	return fp.Base().BuiltinConstructor(types, element, empty, nonEmpty)
}

// FastParser_LbracketExp is FastParser.lbracketExp.
func FastParser_LbracketExp(fp FastParserHost) fastparse.P[PExp] {
	return fp.Base().LbracketExp()
}

// FastParser_InhaleExhale is FastParser.inhaleExhale.
func FastParser_InhaleExhale(fp FastParserHost) fastparse.P[func(lb *PReserved, lhs PExp) PosFunc[*PInhaleExhaleExp]] {
	return fp.Base().InhaleExhale()
}

// FastParser_SeqRange is FastParser.seqRange.
func FastParser_SeqRange(fp FastParserHost) fastparse.P[func(lb *PReserved, lhs PExp) PosFunc[*PRangeSeq]] {
	return fp.Base().SeqRange()
}

// FastParser_Size is FastParser.size.
func FastParser_Size(fp FastParserHost) fastparse.P[PExp] {
	return fp.Base().Size()
}

// FastParser_Maplet is FastParser.maplet.
func FastParser_Maplet(fp FastParserHost) fastparse.P[*PMaplet] {
	return fp.Base().Maplet()
}

// FastParser_MapDomain is FastParser.mapDomain.
func FastParser_MapDomain(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PMapDomain]] {
	return fp.Base().MapDomain()
}

// FastParser_MapRange is FastParser.mapRange.
func FastParser_MapRange(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PMapRange]] {
	return fp.Base().MapRange()
}

// FastParser_NewExp is FastParser.newExp.
func FastParser_NewExp(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PNewExp]] {
	return fp.Base().NewExp()
}

// FastParser_NewExpFields is FastParser.newExpFields.
func FastParser_NewExpFields(fp FastParserHost) fastparse.P[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]] {
	return fp.Base().NewExpFields()
}

// FastParser_FuncApp is FastParser.funcApp.
func FastParser_FuncApp(fp FastParserHost) fastparse.P[*PCall] {
	return fp.Base().FuncApp()
}

// FastParser_MaybeTypedFuncApp is FastParser.maybeTypedFuncApp.
func FastParser_MaybeTypedFuncApp(fp FastParserHost, bracketed bool) fastparse.P[*PCall] {
	return fp.Base().MaybeTypedFuncApp(bracketed)
}

// FastParser_StmtReservedKw is FastParser.stmtReservedKw.
func FastParser_StmtReservedKw(fp FastParserHost, allowDefine bool) fastparse.P[PStmt] {
	return fp.Base().StmtReservedKw(allowDefine)
}

// FastParser_AssignTarget is FastParser.assignTarget.
func FastParser_AssignTarget(fp FastParserHost) fastparse.P[PAssignTarget] {
	return fp.Base().AssignTarget()
}

// FastParser_Assign is FastParser.assign.
func FastParser_Assign(fp FastParserHost) fastparse.P[*PAssign] {
	return fp.Base().Assign()
}

// FastParser_Fold is FastParser.fold.
func FastParser_Fold(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PFold]] {
	return fp.Base().Fold()
}

// FastParser_Unfold is FastParser.unfold.
func FastParser_Unfold(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PUnfold]] {
	return fp.Base().Unfold()
}

// FastParser_Exhale is FastParser.exhale.
func FastParser_Exhale(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PExhale]] {
	return fp.Base().Exhale()
}

// FastParser_AssertStmt is FastParser.assertStmt.
func FastParser_AssertStmt(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PAssert]] {
	return fp.Base().AssertStmt()
}

// FastParser_Inhale is FastParser.inhale.
func FastParser_Inhale(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PInhale]] {
	return fp.Base().Inhale()
}

// FastParser_Assume is FastParser.assume.
func FastParser_Assume(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PAssume]] {
	return fp.Base().Assume()
}

// FastParser_Quasihavoc is FastParser.quasihavoc.
func FastParser_Quasihavoc(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PQuasihavoc]] {
	return fp.Base().Quasihavoc()
}

// FastParser_Quasihavocall is FastParser.quasihavocall.
func FastParser_Quasihavocall(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PQuasihavocall]] {
	return fp.Base().Quasihavocall()
}

// FastParser_IfThenElse is FastParser.ifThenElse.
func FastParser_IfThenElse(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PIf]] {
	return fp.Base().IfThenElse()
}

// FastParser_StmtBlock is FastParser.stmtBlock.
func FastParser_StmtBlock(fp FastParserHost, allowDefine bool) fastparse.P[*PSeqn] {
	return fp.Base().StmtBlock(allowDefine)
}

// FastParser_ElseIfOrElse is FastParser.elseIfOrElse.
func FastParser_ElseIfOrElse(fp FastParserHost) fastparse.P[PIfContinuation] {
	return fp.Base().ElseIfOrElse()
}

// FastParser_ElseIf is FastParser.elseIf.
func FastParser_ElseIf(fp FastParserHost) fastparse.P[*PIf] {
	return fp.Base().ElseIf()
}

// FastParser_ElseBlock is FastParser.elseBlock.
func FastParser_ElseBlock(fp FastParserHost) fastparse.P[*PElse] {
	return fp.Base().ElseBlock()
}

// FastParser_WhileStmt is FastParser.whileStmt.
func FastParser_WhileStmt(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PWhile]] {
	return fp.Base().WhileStmt()
}

// FastParser_LocalVars is FastParser.localVars.
func FastParser_LocalVars(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PVars]] {
	return fp.Base().LocalVars()
}

// FastParser_DefineDecl is FastParser.defineDecl.
func FastParser_DefineDecl(fp FastParserHost) fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PDefine] {
	return fp.Base().DefineDecl()
}

// FastParser_DefineDeclStmt is FastParser.defineDeclStmt.
func FastParser_DefineDeclStmt(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PDefine]] {
	return fp.Base().DefineDeclStmt()
}

// FastParser_Goto is FastParser.goto.
func FastParser_Goto(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PGoto]] {
	return fp.Base().Goto()
}

// FastParser_Label is FastParser.label.
func FastParser_Label(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PLabel]] {
	return fp.Base().Label()
}

// FastParser_PackageWand is FastParser.packageWand.
func FastParser_PackageWand(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PPackageWand]] {
	return fp.Base().PackageWand()
}

// FastParser_ApplyWand is FastParser.applyWand.
func FastParser_ApplyWand(fp FastParserHost) fastparse.P[func(*PReserved) PosFunc[*PApplyWand]] {
	return fp.Base().ApplyWand()
}

// FastParser_MemberReservedKw is FastParser.memberReservedKw.
func FastParser_MemberReservedKw(fp FastParserHost) fastparse.P[func(*PAnnotationsPosition) PMember] {
	return fp.Base().MemberReservedKw()
}

// FastParser_ProgramDecl is FastParser.programDecl.
func FastParser_ProgramDecl(fp FastParserHost) fastparse.P[*PProgram] {
	return fp.Base().ProgramDecl()
}

// FastParser_PreambleImport is FastParser.preambleImport.
func FastParser_PreambleImport(fp FastParserHost) fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PImport] {
	return fp.Base().PreambleImport()
}

// FastParser_RelativeFilePath is FastParser.relativeFilePath.
func FastParser_RelativeFilePath(fp FastParserHost) fastparse.P[*PRawString] {
	return fp.Base().RelativeFilePath()
}

// FastParser_DomainInterp is FastParser.domainInterp.
func FastParser_DomainInterp(fp FastParserHost) fastparse.P[*PDomainInterpretation] {
	return fp.Base().DomainInterp()
}

// FastParser_DomainInterps is FastParser.domainInterps.
func FastParser_DomainInterps(fp FastParserHost) fastparse.P[*PDomainInterpretations] {
	return fp.Base().DomainInterps()
}

// FastParser_DomainDecl is FastParser.domainDecl.
func FastParser_DomainDecl(fp FastParserHost) fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PDomain] {
	return fp.Base().DomainDecl()
}

// FastParser_DomainTypeVarDecl is FastParser.domainTypeVarDecl.
func FastParser_DomainTypeVarDecl(fp FastParserHost) fastparse.P[*PTypeVarDecl] {
	return fp.Base().DomainTypeVarDecl()
}

// FastParser_DomainFunctionInterpretation is FastParser.domainFunctionInterpretation.
func FastParser_DomainFunctionInterpretation(fp FastParserHost) fastparse.P[*PDomainFunctionInterpretation] {
	return fp.Base().DomainFunctionInterpretation()
}

// FastParser_DomainFunctionDecl is FastParser.domainFunctionDecl.
func FastParser_DomainFunctionDecl(fp FastParserHost) fastparse.P[func(*PAnnotationsPosition) *PDomainFunction] {
	return fp.Base().DomainFunctionDecl()
}

// FastParser_DomainFunctionSignature is FastParser.domainFunctionSignature.
func FastParser_DomainFunctionSignature(fp FastParserHost) fastparse.P[DomainFunctionSignatureParts] {
	return fp.Base().DomainFunctionSignature()
}

// FastParser_DomainFunctionArg is FastParser.domainFunctionArg.
func FastParser_DomainFunctionArg(fp FastParserHost) fastparse.P[*PDomainFunctionArg] {
	return fp.Base().DomainFunctionArg()
}

// FastParser_FormalArg is FastParser.formalArg.
func FastParser_FormalArg(fp FastParserHost) fastparse.P[*PFormalArgDecl] {
	return fp.Base().FormalArg()
}

// FastParser_BracedExp is FastParser.bracedExp.
func FastParser_BracedExp(fp FastParserHost) fastparse.P[*PBracedExp] {
	return fp.Base().BracedExp()
}

// FastParser_AxiomDecl is FastParser.axiomDecl.
func FastParser_AxiomDecl(fp FastParserHost) fastparse.P[func(*PAnnotationsPosition) *PAxiom] {
	return fp.Base().AxiomDecl()
}

// FastParser_FieldDecl is FastParser.fieldDecl.
func FastParser_FieldDecl(fp FastParserHost) fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PFields] {
	return fp.Base().FieldDecl()
}

// FastParser_FunctionDecl is FastParser.functionDecl.
func FastParser_FunctionDecl(fp FastParserHost) fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PFunction] {
	return fp.Base().FunctionDecl()
}

// FastParser_Specifications is FastParser.specifications.
func FastParser_Specifications(fp FastParserHost, kw fastparse.P[*PSpecification]) fastparse.P[*PSpecs] {
	return fp.Base().Specifications(kw)
}

// FastParser_PredicateDecl is FastParser.predicateDecl.
func FastParser_PredicateDecl(fp FastParserHost) fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PPredicate] {
	return fp.Base().PredicateDecl()
}

// FastParser_MethodDecl is FastParser.methodDecl.
func FastParser_MethodDecl(fp FastParserHost) fastparse.P[func(*PReserved) func(*PAnnotationsPosition) *PMethod] {
	return fp.Base().MethodDecl()
}

// FastParser_MethodReturns is FastParser.methodReturns.
func FastParser_MethodReturns(fp FastParserHost) fastparse.P[*PMethodReturns] {
	return fp.Base().MethodReturns()
}

// FastParser_EntireProgram is FastParser.entireProgram.
func FastParser_EntireProgram(fp FastParserHost) fastparse.P[*PProgram] {
	return fp.Base().EntireProgram()
}

// FastParser_End is FastParser.end.
func FastParser_End(fp FastParserHost) fastparse.P[fastparse.Unit] {
	return fp.Base().End()
}

func(b *FastParserBase)parserProgramError(err ParseReport)*PProgram{
 if b.sourceParserMode{return sourcePProgramError(err)}
 return PProgramObj.Error(err)
}

func(x *RecParser)sourceImported(program *PProgram)*PProgram{
 data,known:=sourceParserDataFields(x.data);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ParserData import owner"})}
 owner,known:=sourcePProgramFields(program)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Program imports"})}
 imported,known:=sourcewriterlist.FlatMapOption(owner.imports,func(ip *PImport)sourceoption.Option[*PProgram]{
    if _,known:=sourcePImportFields(ip);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PImport state"})}
    var importPath *rt.Path
    if ip.Local(){importPath=x.file.ResolveSibling(ip.File().Str()).Normalize()}else{importPath=rt.NewPath(ip.File().Str()).Normalize()}
    if ip.Local()&&!x.isStd{
        added,known:=data.local.Add(importPath);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ParserData local add"})}
        if added{
            if !sourceSetPImportResolved(ip,sourceoption.Some(importPath)){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PImport resolved local"})}
            return sourceoption.Some(x.fp.ImportLocal(importPath,ip,x.data))
        }
        return sourceoption.None[*PProgram]()
    }
    added,known:=data.std.Add(importPath);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ParserData std add"})}
    if added{
        if !sourceSetPImportResolved(ip,sourceoption.Some(importPath)){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PImport resolved standard"})};ip.SetLocal(false)
        return sourceoption.Some(x.fp.ImportStandard(importPath,ip,x.data))
    }
    return sourceoption.None[*PProgram]()
 })
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source imported Program List"})}
 return sourcePProgramNewImported(program,imported)
}
