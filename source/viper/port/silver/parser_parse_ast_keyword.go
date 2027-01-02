// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2023 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/parser/ParseAstKeyword.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

type PReservedString interface {
	RReformatPad
	Is_PReservedString()
	Token() string
}

// PReserved is the case class PReserved[+T <: PReservedString](rs: T)(pos). The type parameter
// is erased: the Go type holds the PReservedString interface (Scala's covariance makes this safe).
type PReserved struct {
	PNodeBase
	rs PReservedString
}

func NewPReserved(rs PReservedString, pos rt.Tuple2[Position, Position]) *PReserved {
	x := &PReserved{rs: rs}
	x.InitPNode(x, pos)
	return x
}
func (*PReserved) Is_PNode()        {}
func (*PReserved) Is_PLeaf()        {}
func (*PReserved) Is_PReserved()    {}
func (*PReserved) Is_RReformatPad() {}
func (x *PReserved) Rs() PReservedString {
	return x.rs
}
func (x *PReserved) Display() string { return x.rs.Token() }
func (x *PReserved) LeftPad() rt.Option[RNode] {
	return x.rs.LeftPad()
}
func (x *PReserved) RightNest() bool  { return x.rs.RightNest() }
func (x *PReserved) RightGroup() bool { return x.rs.RightGroup() }
func (x *PReserved) RightPad() rt.Option[RNode] {
	return x.rs.RightPad()
}
func (x *PReserved) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (*PReserved) ProductPrefix() string    { return "PReserved" }
func (x *PReserved) ProductElements() []any { return []any{x.rs} }
func (*PReserved) ConstructFrom(args []any) any {
	return NewPReserved(rt.As[PReservedString](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}

type PReservedObjT struct{ _ byte }

var PReservedObj = &PReservedObjT{}

func (*PReservedObjT) Implied(rs PReservedString) *PReserved {
	return NewPReserved(rs, rt.T2[Position, Position](NoPosition, NoPosition))
}

// PGrouped is the case class PGrouped[G <: PSym.Group, +T](l: PReserved[G#L], inner: T, r: PReserved[G#R])(pos).
// The group type G is phantom in Go, so only T is a type parameter.
type PGrouped[T any] struct {
	PNodeBase
	l     *PReserved
	inner T
	r     *PReserved
}

func NewPGrouped[T any](l *PReserved, inner T, r *PReserved, pos rt.Tuple2[Position, Position]) *PGrouped[T] {
	x := &PGrouped[T]{l: l, inner: inner, r: r}
	x.InitPNode(x, pos)
	return x
}
func (*PGrouped[T]) Is_PNode()        {}
func (*PGrouped[T]) Is_PGrouped()     {}
func (*PGrouped[T]) Is_RReformatPad() {}
func (x *PGrouped[T]) L() *PReserved  { return x.l }
func (x *PGrouped[T]) Inner() T       { return x.inner }
func (x *PGrouped[T]) R() *PReserved  { return x.r }
func (x *PGrouped[T]) Update[U any](replacement U) *PGrouped[U] {
	return NewPGrouped[U](x.l, replacement, x.r, x.Pos())
}
func (x *PGrouped[T]) Update2[U, D any](replacement []U) *PGrouped[*PDelimited[U, D]] {
	// inner.update(replacement), where the evidence T <:< PDelimited[_, D] leaves the element type of inner unknown
	d := any(x.inner).(interface {
		parser_parse_ast_keyword_delimView
		Pos() rt.Tuple2[Position, Position]
	})
	ds, _ := d.parser_parse_ast_keyword_innerAny()
	elems := rt.Map1(ds, func(e any) rt.Tuple2[D, any] { return rt.T2[D, any](rt.As[D](e), nil) })
	view := NewPDelimited[any, D](rt.CastOption[any](d.parser_parse_ast_keyword_firstAny()), elems, rt.CastOption[D](d.parser_parse_ast_keyword_endAny()), d.Pos())
	return NewPGrouped[*PDelimited[U, D]](x.l, view.Update(replacement), x.r, x.Pos())
}

// PGrouped_Update is PGrouped.update, callable as a function.
func PGrouped_Update[T, U any](x *PGrouped[T], replacement U) *PGrouped[U] {
	return x.Update(replacement)
}

func (x *PGrouped[T]) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	left := x.l.ReformatSuper(ctx, f)
	inner_ := ReformatPrettyPrinter.ReformatAny(x, []any{x.inner}, ctx, f)
	right := x.r.ReformatSuper(ctx, f)
	if len(inner_) == 0 {
		return rt.Concat(left, right)
	}
	if _, ok := x.l.Rs().(interface{ Is_Brace() }); ok {
		return rt.Concat(left, RNodeObj.Rne(rt.Concat(RNodeObj.Rl(), inner_)), RNodeObj.Rl(), right)
	}
	return rt.Concat(left, RNodeObj.Rne(inner_), right)
}
func (x *PGrouped[T]) LeftPad() rt.Option[RNode] {
	if _, ok := x.l.Rs().(interface{ Is_Brace() }); ok {
		return rt.Some[RNode](NewRSpace())
	}
	return rt.None[RNode]()
}
func (*PGrouped[T]) RightNest() bool            { return false }
func (*PGrouped[T]) RightGroup() bool           { return false }
func (*PGrouped[T]) RightPad() rt.Option[RNode] { return rt.None[RNode]() }
func (*PGrouped[T]) ProductPrefix() string      { return "PGrouped" }
func (x *PGrouped[T]) ProductElements() []any   { return []any{x.l, x.inner, x.r} }
func (*PGrouped[T]) ConstructFrom(args []any) any {
	return NewPGrouped[T](
		rt.As[*PReserved](args[0]),
		rt.As[T](args[1]),
		rt.As[*PReserved](args[2]),
		rt.As[rt.Tuple2[Position, Position]](args[3]))
}

type PGroupedObjT struct{ _ byte }

var PGroupedObj = &PGroupedObjT{}

// Implied is PGrouped.implied[G, T](l, inner, r): grouped and delimited.
func (*PGroupedObjT) Implied[T any](l *PReserved, inner T, r *PReserved) *PGrouped[T] {
	return NewPGrouped[T](l, inner, r, rt.T2[Position, Position](NoPosition, NoPosition))
}
func (o *PGroupedObjT) ImpliedBracket[T any](inner T) *PGrouped[T] {
	return o.Implied[T](parser_parse_ast_keyword_impliedReserved(LBracket), inner, parser_parse_ast_keyword_impliedReserved(RBracket))
}
func (o *PGroupedObjT) ImpliedParen[T any](inner T) *PGrouped[T] {
	return o.Implied[T](parser_parse_ast_keyword_impliedReserved(LParen), inner, parser_parse_ast_keyword_impliedReserved(RParen))
}

func parser_parse_ast_keyword_impliedReserved(rs PReservedString) *PReserved {
	return NewPReserved(rs, rt.T2[Position, Position](NoPosition, NoPosition))
}

type PDelimited[T, D any] struct {
	PNodeBase
	first rt.Option[T]
	inner []rt.Tuple2[D, T]
	end   rt.Option[D]
	toSeq rt.Lazy[[]T]
    sourceDelimited *sourcePDelimitedOwner[T,D]
}

func NewPDelimited[T, D any](first rt.Option[T], inner []rt.Tuple2[D, T], end rt.Option[D], pos rt.Tuple2[Position, Position]) *PDelimited[T, D] {
	x := &PDelimited[T, D]{first: first, inner: inner, end: end}
	x.InitPNode(x, pos)
	return x
}
func (*PDelimited[T, D]) Is_PNode()      {}
func (*PDelimited[T, D]) Is_PDelimited() {}
func (x *PDelimited[T, D]) First() rt.Option[T] {
	return x.first
}
func (x *PDelimited[T, D]) Inner() []rt.Tuple2[D, T] { return x.inner }
func (x *PDelimited[T, D]) End() rt.Option[D]        { return x.end }
func (x *PDelimited[T, D]) HeadOption() rt.Option[T] { return x.first }
func (x *PDelimited[T, D]) Head() T                  { return x.first.Get() }
func (x *PDelimited[T, D]) Tail() []T {
	return rt.Map1(x.inner, func(t rt.Tuple2[D, T]) T { return t.F2 })
}
func (x *PDelimited[T, D]) ToSeq() []T {
    if x.sourceDelimited!=nil{v,known:=sourcePDelimitedToSeq(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PDelimited toSeq"})};return v.Values()}
	return x.toSeq.Get(func() []T {
		if x.first.IsDefined() {
			return rt.Prepend(x.first.Get(), rt.Map1(x.inner, func(t rt.Tuple2[D, T]) T { return t.F2 }))
		}
		return rt.None[T]().ToSeq()
	})
}
func (x *PDelimited[T, D]) Delimiters() []D {
	return rt.Concat(rt.Map1(x.inner, func(t rt.Tuple2[D, T]) D { return t.F1 }), x.end.ToSeq())
}
func (x *PDelimited[T, D]) Length() int {
	if x.first.IsDefined() {
		return 1 + len(x.inner)
	}
	return 0
}
func (x *PDelimited[T, D]) IsEmpty() bool { return x.Length() == 0 }
func (x *PDelimited[T, D]) Update[U any](replacement []U) *PDelimited[U, D] {
	rt.Assert((x.first.IsEmpty() && len(replacement) == 0) || (x.first.IsDefined() && len(x.inner) == len(replacement)-1),
		func() string { return "assertion failed" })
	if len(replacement) == 0 {
		return NewPDelimited[U, D](rt.None[U](), nil, x.end, x.Pos())
	}
	inner := make([]rt.Tuple2[D, U], len(x.inner))
	for i, t := range x.inner {
		inner[i] = rt.T2[D, U](t.F1, replacement[i+1])
	}
	return NewPDelimited[U, D](rt.Some(replacement[0]), inner, x.end, x.Pos())
}

// PDelimited_Update is PDelimited.update, callable as a function.
func PDelimited_Update[T, D, U any](x *PDelimited[T, D], replacement []U) *PDelimited[U, D] {
	return x.Update(replacement)
}

func (*PDelimited[T, D]) CanEqual(that any) bool {
	_, ok := that.(interface{ Is_PDelimited() })
	return ok
}
func (*PDelimited[T, D]) ProductArity() int { return 3 }
func (x *PDelimited[T, D]) ProductElement(n int) any {
	switch n {
	case 0:
		return x.first
	case 1:
		return x.inner
	case 2:
		return x.end
	default:
		panic(rt.NewMatchError(n))
	}
}

// parser_parse_ast_keyword_delimView is the erased view of a PDelimited used by Equals.
type parser_parse_ast_keyword_delimView interface {
	Is_PDelimited()
	parser_parse_ast_keyword_firstAny() rt.AnyOption
	parser_parse_ast_keyword_innerAny() ([]any, []any)
	parser_parse_ast_keyword_endAny() rt.AnyOption
}

func (x *PDelimited[T, D]) parser_parse_ast_keyword_firstAny() rt.AnyOption {
	return x.first
}
func (x *PDelimited[T, D]) parser_parse_ast_keyword_innerAny() ([]any, []any) {
	ds := make([]any, len(x.inner))
	ts := make([]any, len(x.inner))
	for i, t := range x.inner {
		ds[i] = t.F1
		ts[i] = t.F2
	}
	return ds, ts
}
func (x *PDelimited[T, D]) parser_parse_ast_keyword_endAny() rt.AnyOption {
	return x.end
}

func parser_parse_ast_keyword_optionEqualsAny(a, b rt.AnyOption) bool {
	va, oka := a.AnyGet()
	vb, okb := b.AnyGet()
	if oka != okb {
		return false
	}
	if !oka {
		return true
	}
	return rt.Equal(va, vb)
}

func (x *PDelimited[T, D]) Equals(that any) bool {
	if !x.CanEqual(that) {
		return false
	}
	other := that.(parser_parse_ast_keyword_delimView)
	if !parser_parse_ast_keyword_optionEqualsAny(x.parser_parse_ast_keyword_firstAny(), other.parser_parse_ast_keyword_firstAny()) {
		return false
	}
	ds, ts := x.parser_parse_ast_keyword_innerAny()
	ods, ots := other.parser_parse_ast_keyword_innerAny()
	if len(ds) != len(ods) || len(ts) != len(ots) {
		return false
	}
	for i := range ds {
		if !rt.Equal(ds[i], ods[i]) || !rt.Equal(ts[i], ots[i]) {
			return false
		}
	}
	return parser_parse_ast_keyword_optionEqualsAny(x.parser_parse_ast_keyword_endAny(), other.parser_parse_ast_keyword_endAny())
}
func (x *PDelimited[T, D]) HashCode() int32 {
	return Common.GenerateHashCode(x.first, x.inner, x.end)
}
func (x *PDelimited[T, D]) String() string {
	return fmt.Sprintf("PDelimited(%s,%s,%s)", rt.Str(x.first), rt.Str(x.inner), rt.Str(x.end))
}
func (x *PDelimited[T, D]) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	delimiters := x.Delimiters()
	if len(delimiters) == 0 {
		return x.PNodeBase.Reformat(ctx, f)
	}
	if _, ok := any(delimiters[0]).(interface{ Is_ND() }); ok {
		reformat := func(a any) []RNode {
			return ReformatPrettyPrinter.ReformatAny(x, []any{a}, ctx, f)
		}
		parts := [][]RNode{reformat(x.first)}
		for _, t := range x.inner {
			parts = append(parts, reformat(t.F1), RNodeObj.Rlb(), reformat(t.F2))
		}
		parts = append(parts, reformat(x.end))
		return rt.Concat(parts...)
	}
	return x.PNodeBase.Reformat(ctx, f)
}
func (*PDelimited[T, D]) ProductPrefix() string { return "PDelimited" }
func (x *PDelimited[T, D]) ProductElements() []any {
	return []any{x.first, x.inner, x.end}
}
func (*PDelimited[T, D]) ConstructFrom(args []any) any {
	return NewPDelimited[T, D](
		rt.CastOption[T](args[0]),
		rt.CastSeq[rt.Tuple2[D, T]](args[1]),
		rt.CastOption[D](args[2]),
		rt.As[rt.Tuple2[Position, Position]](args[3]))
}

type PDelimitedObjT struct{ _ byte }

var PDelimitedObj = &PDelimitedObjT{}

// Apply is PDelimited.apply[T, D](first, inner, end)(pos).
func (*PDelimitedObjT) Apply[T, D any](first rt.Option[T], inner []rt.Tuple2[D, T], end rt.Option[D], pos rt.Tuple2[Position, Position]) *PDelimited[T, D] {
	return NewPDelimited[T, D](first, inner, end, pos)
}

// Apply2 is PDelimited.apply[T, D](all)(pos).
func (*PDelimitedObjT) Apply2[T, D any](all []rt.Tuple2[T, D], pos rt.Tuple2[Position, Position]) *PDelimited[T, D] {
	ts := rt.Map1(all, func(t rt.Tuple2[T, D]) T { return t.F1 })
	ds := rt.Map1(all, func(t rt.Tuple2[T, D]) D { return t.F2 })
	var first rt.Option[T]
	if len(ts) > 0 {
		first = rt.Some(ts[0])
	}
	inner := make([]rt.Tuple2[D, T], 0)
	for i := 0; i+1 < len(ts); i++ {
		inner = append(inner, rt.T2[D, T](ds[i], ts[i+1]))
	}
	var last rt.Option[D]
	if len(ds) > 0 {
		last = rt.Some(ds[len(ds)-1])
	}
	return NewPDelimited[T, D](first, inner, last, pos)
}
func (*PDelimitedObjT) UnapplySeq[T, D any](pd *PDelimited[T, D]) rt.Option[[]T] {
	return rt.Some(pd.ToSeq())
}
func (*PDelimitedObjT) Empty[T, D any]() *PDelimited[T, D] {
	return NewPDelimited[T, D](rt.None[T](), nil, rt.None[D](), rt.T2[Position, Position](NoPosition, NoPosition))
}
func (o *PDelimitedObjT) Implied[T, D any](inner []T, d D) *PDelimited[T, D] {
	all := rt.Map1(inner, func(t T) rt.Tuple2[T, D] { return rt.T2[T, D](t, d) })
	return o.Apply2(all, rt.T2[Position, Position](NoPosition, NoPosition))
}
func (o *PDelimitedObjT) ImpliedBlock[T PNode](inner []T) *PGrouped[*PDelimited[T, *ND[rt.Option[*PReserved]]]] {
	return PGroupedObj.Implied[*PDelimited[T, *ND[rt.Option[*PReserved]]]](
		parser_parse_ast_keyword_impliedReserved(LBrace),
		PDelimitedObj.Implied(inner, NewND(rt.None[*PReserved]())),
		parser_parse_ast_keyword_impliedReserved(RBrace))
}
func (o *PDelimitedObjT) ImpliedParenComma[T PNode](inner []T) *PGrouped[*PDelimited[T, *PReserved]] {
	return PGroupedObj.ImpliedParen[*PDelimited[T, *PReserved]](
		PDelimitedObj.Implied(inner, parser_parse_ast_keyword_impliedReserved(Comma)))
}

// ND is a wrapper which indicates that the enclosed value is a nesting/linebreak delimiter.
type ND[T any] struct {
	t T
    sourceDelimiter *sourceParserND
}

func NewND[T any](t T) *ND[T] { return &ND[T]{t:t} }
func (*ND[T]) Is_ND()         {}
func (x *ND[T]) T() T         { return x.t }
func (*ND[T]) ProductPrefix() string {
	return "ND"
}
func (x *ND[T]) ProductElements() []any { return []any{x.t} }
func (*ND[T]) ConstructFrom(args []any) any {
	return NewND(rt.As[T](args[0]))
}

////
// Keywords
////

// PKeyword is anything that is composed of /[a-zA-Z]/ characters.
type PKeyword interface {
	PReservedString
	Is_PKeyword()
	Keyword() string
	Token() string
}

type PKeywordLang interface {
	PKeyword
	RRightSpace
	Is_PKeywordLang()
}
type PKeywordStmt interface {
	PKeyword
	RRightSpace
	Is_PKeywordStmt()
}
type PKeywordType interface {
	PKeyword
	Is_PKeywordType()
}
type PKeywordConstant interface {
	PKeyword
	Is_PKeywordConstant()
}
type PKeywordAtom interface {
	Is_PKeywordAtom()
}
type PKeywordIf interface {
	PKeywordStmt
	Is_PKeywordIf()
}

// PKw is the base class of the language keywords.
type PKw interface {
	PKeyword
	Is_PKw()
	Keyword() string
}

type PKwObjT struct{ _ byte }

var PKwObj = &PKwObjT{}

// Spec is the keyword of a specification clause.
type Spec interface {
	PReservedString
	Is_Spec()
}
type PreSpec interface {
	Spec
	Is_PreSpec()
}
type PostSpec interface {
	Spec
	Is_PostSpec()
}
type InvSpec interface {
	Spec
	Is_InvSpec()
}
type AnySpec interface {
	PreSpec
	PostSpec
	InvSpec
	Is_AnySpec()
}

// PSymbol is anything that is composed of /![a-zA-Z]/ characters.
type PSymbol interface {
	PReservedString
	Is_PSymbol()
	Symbol() string
	Token() string
}

type PSymbolLang interface {
	PSymbol
	Is_PSymbolLang()
}

// PSym is the base class of the language symbols.
type PSym interface {
	PSymbol
	Is_PSym()
	Symbol() string
}

type PSymObjT struct{ _ byte }

var PSymObj = &PSymObjT{}

// Group describes a pair of grouping symbols.
type Group interface {
	PSymbol
	Is_Group()
}
type Paren interface {
	Group
	Is_Paren()
}
type Angle interface {
	Group
	Is_Angle()
}
type Brace interface {
	Group
	Is_Brace()
}
type Bracket interface {
	Group
	Is_Bracket()
}

// POperator is anything that can act as an operator.
type POperator interface {
	PReservedString
	Is_POperator()
	Operator() string
	RequirePureArgs() bool
	Token() string
}

type PSymbolOp interface {
	PSymbol
	POperator
	Is_PSymbolOp()
	Operator() string
}
type PSignaturesOp interface {
	POperator
	Is_PSignaturesOp()
	Signatures() []PTypeSubstitution
}
type PUnaryOp interface {
	POperator
	PSignaturesOp
	Is_PUnaryOp()
}
type PBinaryOp interface {
	POperator
	PSignaturesOp
	Is_PBinaryOp()
	LeftPad() rt.Option[RNode]
	RightPad() rt.Option[RNode]
}
type PArithOp interface {
	PBinaryOp
	Is_PArithOp()
}
type PIntOp interface {
	PBinaryOp
	Is_PIntOp()
}
type PCmpOp interface {
	PBinaryOp
	Is_PCmpOp()
}
type PLogicalOp interface {
	PBinaryOp
	Is_PLogicalOp()
}
type PEqOp interface {
	PBinaryOp
	Is_PEqOp()
	RequirePureArgs() bool
}
type PCollectionOp interface {
	PBinaryOp
	Is_PCollectionOp()
}

// PCollectionOpObjT is the companion object of PCollectionOp.
type PCollectionOpObjT struct{ _ byte }

var PCollectionOpObj = &PCollectionOpObjT{}

var parser_parse_ast_keyword_infVar = PTypeVar.Apply("#E")

func (*PCollectionOpObjT) InfVar() PType { return parser_parse_ast_keyword_infVar }

// PStickLeftOp describes binary ops such as `==`, `==>` or `<==>` which look better if they stick to the left expression.
type PStickLeftOp interface {
	PBinaryOp
	Is_PStickLeftOp()
	LeftPad() rt.Option[RNode]
	RightNest() bool
	RightPad() rt.Option[RNode]
}

type PSymOpT struct{ _ byte }

var PSymOp = &PSymOpT{}

// POperatorKeyword is the operator type of PKwOp.
type POperatorKeyword interface {
	PKeyword
	POperator
	Is_POperatorKeyword()
}
type PSetToSetOp interface {
	PBinaryOp
	PCollectionOp
	Is_PSetToSetOp()
}
type PInOp interface {
	PBinaryOp
	PCollectionOp
	Is_PInOp()
}
type PSubsetOp interface {
	PBinaryOp
	PCollectionOp
	Is_PSubsetOp()
}

// PKwOp is the base class of the operator keywords.
type PKwOp interface {
	POperatorKeyword
	Is_PKwOp()
	Keyword() string
	Operator() string
}

type PKwOpObjT struct{ _ byte }

var PKwOpObj = &PKwOpObjT{}

////
// Shared state and behaviour of the keyword/symbol/operator singletons
////

// parser_parse_ast_keyword_tokBase holds the token text, the formatting pads and the operator signatures.
type parser_parse_ast_keyword_tokBase struct {
	token       string
	sigs        []PTypeSubstitution
	leftPad     rt.Option[RNode]
	rightNest   bool
	rightGroup  bool
	rightPad    rt.Option[RNode]
	requirePure bool
}

func (b *parser_parse_ast_keyword_tokBase) Symbol() string   { return b.token }
func (b *parser_parse_ast_keyword_tokBase) Keyword() string  { return b.token }
func (b *parser_parse_ast_keyword_tokBase) Operator() string { return b.token }
func (b *parser_parse_ast_keyword_tokBase) Token() string    { return b.token }
func (b *parser_parse_ast_keyword_tokBase) RequirePureArgs() bool {
	return b.requirePure
}
func (b *parser_parse_ast_keyword_tokBase) Signatures() []PTypeSubstitution {
	return b.sigs
}
func (b *parser_parse_ast_keyword_tokBase) LeftPad() rt.Option[RNode]  { return b.leftPad }
func (b *parser_parse_ast_keyword_tokBase) RightNest() bool            { return b.rightNest }
func (b *parser_parse_ast_keyword_tokBase) RightGroup() bool           { return b.rightGroup }
func (b *parser_parse_ast_keyword_tokBase) RightPad() rt.Option[RNode] { return b.rightPad }

// Operator signature helpers (trait default implementations).

func parser_parse_ast_keyword_sub(entries ...rt.Tuple2[string, PType]) PTypeSubstitution {
	return PTypeSubstitutionObj.Apply(rt.MapOf(entries...))
}
func parser_parse_ast_keyword_entry(k string, v PType) rt.Tuple2[string, PType] {
	return rt.T2[string, PType](k, v)
}
func parser_parse_ast_keyword_sigs(entries ...PTypeSubstitution) []PTypeSubstitution {
	return entries
}
func parser_parse_ast_keyword_arithOpSignatures() []PTypeSubstitution {
	return parser_parse_ast_keyword_sigs(
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Perm()),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Perm()),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Perm())),
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Int()),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Int()),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Int())),
	)
}
func parser_parse_ast_keyword_intOpSignatures() []PTypeSubstitution {
	return parser_parse_ast_keyword_sigs(
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Int()),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Int()),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Int())),
	)
}
func parser_parse_ast_keyword_cmpOpSignatures() []PTypeSubstitution {
	return parser_parse_ast_keyword_sigs(
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Perm()),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Perm()),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Int()),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Int()),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
	)
}
func parser_parse_ast_keyword_logicalOpSignatures() []PTypeSubstitution {
	return parser_parse_ast_keyword_sigs(
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Bool()),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Bool()),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
	)
}
func parser_parse_ast_keyword_eqOpSignatures() []PTypeSubstitution {
	return parser_parse_ast_keyword_sigs(
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), POpAppObj.PArg(0)),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
	)
}
func parser_parse_ast_keyword_setToSetOpSignatures() []PTypeSubstitution {
	return parser_parse_ast_keyword_sigs(
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.MakeSet(PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeSet(PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.MakeSet(PCollectionOpObj.InfVar()))),
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.MakeMultiset(PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeMultiset(PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.MakeMultiset(PCollectionOpObj.InfVar()))),
	)
}
func parser_parse_ast_keyword_inOpSignatures() []PTypeSubstitution {
	return parser_parse_ast_keyword_sigs(
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeSet(POpAppObj.PArg(0))),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeSeq(POpAppObj.PArg(0))),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeMultiset(POpAppObj.PArg(0))),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Int())),
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeMap(POpAppObj.PArg(0), PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
	)
}
func parser_parse_ast_keyword_subsetOpSignatures() []PTypeSubstitution {
	return parser_parse_ast_keyword_sigs(
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.MakeSet(PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeSet(PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
		parser_parse_ast_keyword_sub(
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.MakeMultiset(PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeMultiset(PCollectionOpObj.InfVar())),
			parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())),
	)
}

////
// Keyword, symbol and operator case objects
////

type ImportObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ImportObj = newImportObjT()

func newImportObjT() *ImportObjT {
	return &ImportObjT{parser_parse_ast_keyword_tokBase{
		token:       "import",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ImportObjT) Is_PKeyword()           {}
func (*ImportObjT) Is_PKeywordLang()       {}
func (*ImportObjT) Is_PKw()                {}
func (*ImportObjT) Is_PReservedString()    {}
func (*ImportObjT) Is_RReformatPad()       {}
func (*ImportObjT) Is_RRightSpace()        {}
func (*ImportObjT) ProductPrefix() string  { return "Import" }
func (*ImportObjT) ProductElements() []any { return nil }

type DefineT struct {
	parser_parse_ast_keyword_tokBase
}

var Define = newDefineT()

func newDefineT() *DefineT {
	return &DefineT{parser_parse_ast_keyword_tokBase{
		token:       "define",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*DefineT) Is_PKeyword()           {}
func (*DefineT) Is_PKeywordLang()       {}
func (*DefineT) Is_PKw()                {}
func (*DefineT) Is_PReservedString()    {}
func (*DefineT) Is_RReformatPad()       {}
func (*DefineT) Is_RRightSpace()        {}
func (*DefineT) ProductPrefix() string  { return "Define" }
func (*DefineT) ProductElements() []any { return nil }

type FieldObjT struct {
	parser_parse_ast_keyword_tokBase
}

var FieldObj = newFieldObjT()

func newFieldObjT() *FieldObjT {
	return &FieldObjT{parser_parse_ast_keyword_tokBase{
		token:       "field",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*FieldObjT) Is_PKeyword()           {}
func (*FieldObjT) Is_PKeywordLang()       {}
func (*FieldObjT) Is_PKw()                {}
func (*FieldObjT) Is_PReservedString()    {}
func (*FieldObjT) Is_RReformatPad()       {}
func (*FieldObjT) Is_RRightSpace()        {}
func (*FieldObjT) ProductPrefix() string  { return "Field" }
func (*FieldObjT) ProductElements() []any { return nil }

type PKw_MethodObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PKw_MethodObj = newPKw_MethodObjT()

func newPKw_MethodObjT() *PKw_MethodObjT {
	return &PKw_MethodObjT{parser_parse_ast_keyword_tokBase{
		token:       "method",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PKw_MethodObjT) Is_PKeyword()           {}
func (*PKw_MethodObjT) Is_PKeywordLang()       {}
func (*PKw_MethodObjT) Is_PKw()                {}
func (*PKw_MethodObjT) Is_PReservedString()    {}
func (*PKw_MethodObjT) Is_RReformatPad()       {}
func (*PKw_MethodObjT) Is_RRightSpace()        {}
func (*PKw_MethodObjT) ProductPrefix() string  { return "Method" }
func (*PKw_MethodObjT) ProductElements() []any { return nil }

type PKw_FunctionObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PKw_FunctionObj = newPKw_FunctionObjT()

func newPKw_FunctionObjT() *PKw_FunctionObjT {
	return &PKw_FunctionObjT{parser_parse_ast_keyword_tokBase{
		token:       "function",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PKw_FunctionObjT) Is_PKeyword()           {}
func (*PKw_FunctionObjT) Is_PKeywordLang()       {}
func (*PKw_FunctionObjT) Is_PKw()                {}
func (*PKw_FunctionObjT) Is_PReservedString()    {}
func (*PKw_FunctionObjT) Is_RReformatPad()       {}
func (*PKw_FunctionObjT) Is_RRightSpace()        {}
func (*PKw_FunctionObjT) ProductPrefix() string  { return "Function" }
func (*PKw_FunctionObjT) ProductElements() []any { return nil }

type FunctionDT struct {
	parser_parse_ast_keyword_tokBase
}

var FunctionD = newFunctionDT()

func newFunctionDT() *FunctionDT {
	return &FunctionDT{parser_parse_ast_keyword_tokBase{
		token:       "function",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*FunctionDT) Is_PKeyword()           {}
func (*FunctionDT) Is_PKeywordLang()       {}
func (*FunctionDT) Is_PKw()                {}
func (*FunctionDT) Is_PReservedString()    {}
func (*FunctionDT) Is_RReformatPad()       {}
func (*FunctionDT) Is_RRightSpace()        {}
func (*FunctionDT) ProductPrefix() string  { return "FunctionD" }
func (*FunctionDT) ProductElements() []any { return nil }

type PredicateObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PredicateObj = newPredicateObjT()

func newPredicateObjT() *PredicateObjT {
	return &PredicateObjT{parser_parse_ast_keyword_tokBase{
		token:       "predicate",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PredicateObjT) Is_PKeyword()           {}
func (*PredicateObjT) Is_PKeywordLang()       {}
func (*PredicateObjT) Is_PKw()                {}
func (*PredicateObjT) Is_PReservedString()    {}
func (*PredicateObjT) Is_RReformatPad()       {}
func (*PredicateObjT) Is_RRightSpace()        {}
func (*PredicateObjT) ProductPrefix() string  { return "Predicate" }
func (*PredicateObjT) ProductElements() []any { return nil }

type PKw_DomainObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PKw_DomainObj = newPKw_DomainObjT()

func newPKw_DomainObjT() *PKw_DomainObjT {
	return &PKw_DomainObjT{parser_parse_ast_keyword_tokBase{
		token:       "domain",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PKw_DomainObjT) Is_PKeyword()           {}
func (*PKw_DomainObjT) Is_PKeywordLang()       {}
func (*PKw_DomainObjT) Is_PKw()                {}
func (*PKw_DomainObjT) Is_PReservedString()    {}
func (*PKw_DomainObjT) Is_RReformatPad()       {}
func (*PKw_DomainObjT) Is_RRightSpace()        {}
func (*PKw_DomainObjT) ProductPrefix() string  { return "Domain" }
func (*PKw_DomainObjT) ProductElements() []any { return nil }

type InterpretationT struct {
	parser_parse_ast_keyword_tokBase
}

var Interpretation = newInterpretationT()

func newInterpretationT() *InterpretationT {
	return &InterpretationT{parser_parse_ast_keyword_tokBase{
		token:       "interpretation",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*InterpretationT) Is_PKeyword()           {}
func (*InterpretationT) Is_PKeywordLang()       {}
func (*InterpretationT) Is_PKw()                {}
func (*InterpretationT) Is_PReservedString()    {}
func (*InterpretationT) Is_RLeftSpace()         {}
func (*InterpretationT) Is_RReformatPad()       {}
func (*InterpretationT) Is_RRightSpace()        {}
func (*InterpretationT) ProductPrefix() string  { return "Interpretation" }
func (*InterpretationT) ProductElements() []any { return nil }

type AxiomT struct {
	parser_parse_ast_keyword_tokBase
}

var Axiom = newAxiomT()

func newAxiomT() *AxiomT {
	return &AxiomT{parser_parse_ast_keyword_tokBase{
		token:       "axiom",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*AxiomT) Is_PKeyword()           {}
func (*AxiomT) Is_PKeywordLang()       {}
func (*AxiomT) Is_PKw()                {}
func (*AxiomT) Is_PReservedString()    {}
func (*AxiomT) Is_RReformatPad()       {}
func (*AxiomT) Is_RRightSpace()        {}
func (*AxiomT) ProductPrefix() string  { return "Axiom" }
func (*AxiomT) ProductElements() []any { return nil }

type ReturnsT struct {
	parser_parse_ast_keyword_tokBase
}

var Returns = newReturnsT()

func newReturnsT() *ReturnsT {
	return &ReturnsT{parser_parse_ast_keyword_tokBase{
		token:       "returns",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ReturnsT) Is_PKeyword()           {}
func (*ReturnsT) Is_PKeywordLang()       {}
func (*ReturnsT) Is_PKw()                {}
func (*ReturnsT) Is_PReservedString()    {}
func (*ReturnsT) Is_RLeftSpace()         {}
func (*ReturnsT) Is_RReformatPad()       {}
func (*ReturnsT) Is_RRightSpace()        {}
func (*ReturnsT) ProductPrefix() string  { return "Returns" }
func (*ReturnsT) ProductElements() []any { return nil }

type UniqueT struct {
	parser_parse_ast_keyword_tokBase
}

var Unique = newUniqueT()

func newUniqueT() *UniqueT {
	return &UniqueT{parser_parse_ast_keyword_tokBase{
		token:       "unique",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*UniqueT) Is_PKeyword()           {}
func (*UniqueT) Is_PKeywordLang()       {}
func (*UniqueT) Is_PKw()                {}
func (*UniqueT) Is_PReservedString()    {}
func (*UniqueT) Is_RReformatPad()       {}
func (*UniqueT) Is_RRightSpace()        {}
func (*UniqueT) ProductPrefix() string  { return "Unique" }
func (*UniqueT) ProductElements() []any { return nil }

type RequiresT struct {
	parser_parse_ast_keyword_tokBase
}

var Requires = newRequiresT()

func newRequiresT() *RequiresT {
	return &RequiresT{parser_parse_ast_keyword_tokBase{
		token:       "requires",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*RequiresT) Is_PKeyword()           {}
func (*RequiresT) Is_PKeywordLang()       {}
func (*RequiresT) Is_PKw()                {}
func (*RequiresT) Is_PReservedString()    {}
func (*RequiresT) Is_PreSpec()            {}
func (*RequiresT) Is_RReformatPad()       {}
func (*RequiresT) Is_RRightSpace()        {}
func (*RequiresT) Is_Spec() {}
func (*RequiresT) ProductPrefix() string  { return "Requires" }
func (*RequiresT) ProductElements() []any { return nil }

type EnsuresT struct {
	parser_parse_ast_keyword_tokBase
}

var Ensures = newEnsuresT()

func newEnsuresT() *EnsuresT {
	return &EnsuresT{parser_parse_ast_keyword_tokBase{
		token:       "ensures",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*EnsuresT) Is_PKeyword()           {}
func (*EnsuresT) Is_PKeywordLang()       {}
func (*EnsuresT) Is_PKw()                {}
func (*EnsuresT) Is_PReservedString()    {}
func (*EnsuresT) Is_PostSpec()           {}
func (*EnsuresT) Is_RReformatPad()       {}
func (*EnsuresT) Is_RRightSpace()        {}
func (*EnsuresT) Is_Spec() {}
func (*EnsuresT) ProductPrefix() string  { return "Ensures" }
func (*EnsuresT) ProductElements() []any { return nil }

type InvariantT struct {
	parser_parse_ast_keyword_tokBase
}

var Invariant = newInvariantT()

func newInvariantT() *InvariantT {
	return &InvariantT{parser_parse_ast_keyword_tokBase{
		token:       "invariant",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*InvariantT) Is_InvSpec()            {}
func (*InvariantT) Is_PKeyword()           {}
func (*InvariantT) Is_PKeywordLang()       {}
func (*InvariantT) Is_PKw()                {}
func (*InvariantT) Is_PReservedString()    {}
func (*InvariantT) Is_RReformatPad()       {}
func (*InvariantT) Is_RRightSpace()        {}
func (*InvariantT) Is_Spec() {}
func (*InvariantT) ProductPrefix() string  { return "Invariant" }
func (*InvariantT) ProductElements() []any { return nil }

type ResultObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ResultObj = newResultObjT()

func newResultObjT() *ResultObjT {
	return &ResultObjT{parser_parse_ast_keyword_tokBase{
		token:       "result",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*ResultObjT) Is_PKeyword()           {}
func (*ResultObjT) Is_PKeywordAtom()       {}
func (*ResultObjT) Is_PKeywordLang()       {}
func (*ResultObjT) Is_PKw()                {}
func (*ResultObjT) Is_PReservedString()    {}
func (*ResultObjT) Is_RReformatPad()       {}
func (*ResultObjT) Is_RRightSpace()        {}
func (*ResultObjT) ProductPrefix() string  { return "Result" }
func (*ResultObjT) ProductElements() []any { return nil }

type ExistsObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ExistsObj = newExistsObjT()

func newExistsObjT() *ExistsObjT {
	return &ExistsObjT{parser_parse_ast_keyword_tokBase{
		token:       "exists",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ExistsObjT) Is_PKeyword()           {}
func (*ExistsObjT) Is_PKeywordAtom()       {}
func (*ExistsObjT) Is_PKeywordLang()       {}
func (*ExistsObjT) Is_PKw()                {}
func (*ExistsObjT) Is_PReservedString()    {}
func (*ExistsObjT) Is_RReformatPad()       {}
func (*ExistsObjT) Is_RRightSpace()        {}
func (*ExistsObjT) ProductPrefix() string  { return "Exists" }
func (*ExistsObjT) ProductElements() []any { return nil }

type ForallObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ForallObj = newForallObjT()

func newForallObjT() *ForallObjT {
	return &ForallObjT{parser_parse_ast_keyword_tokBase{
		token:       "forall",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ForallObjT) Is_PKeyword()           {}
func (*ForallObjT) Is_PKeywordAtom()       {}
func (*ForallObjT) Is_PKeywordLang()       {}
func (*ForallObjT) Is_PKw()                {}
func (*ForallObjT) Is_PReservedString()    {}
func (*ForallObjT) Is_RReformatPad()       {}
func (*ForallObjT) Is_RRightSpace()        {}
func (*ForallObjT) ProductPrefix() string  { return "Forall" }
func (*ForallObjT) ProductElements() []any { return nil }

type ForpermT struct {
	parser_parse_ast_keyword_tokBase
}

var Forperm = newForpermT()

func newForpermT() *ForpermT {
	return &ForpermT{parser_parse_ast_keyword_tokBase{
		token:       "forperm",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ForpermT) Is_PKeyword()           {}
func (*ForpermT) Is_PKeywordAtom()       {}
func (*ForpermT) Is_PKeywordLang()       {}
func (*ForpermT) Is_PKw()                {}
func (*ForpermT) Is_PReservedString()    {}
func (*ForpermT) Is_RReformatPad()       {}
func (*ForpermT) Is_RRightSpace()        {}
func (*ForpermT) ProductPrefix() string  { return "Forperm" }
func (*ForpermT) ProductElements() []any { return nil }

type NewT struct {
	parser_parse_ast_keyword_tokBase
}

var New = newNewT()

func newNewT() *NewT {
	return &NewT{parser_parse_ast_keyword_tokBase{
		token:       "new",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*NewT) Is_PKeyword()           {}
func (*NewT) Is_PKeywordAtom()       {}
func (*NewT) Is_PKeywordLang()       {}
func (*NewT) Is_PKw()                {}
func (*NewT) Is_PReservedString()    {}
func (*NewT) Is_RReformatPad()       {}
func (*NewT) Is_RRightSpace()        {}
func (*NewT) ProductPrefix() string  { return "New" }
func (*NewT) ProductElements() []any { return nil }

type LhsObjT struct {
	parser_parse_ast_keyword_tokBase
}

var LhsObj = newLhsObjT()

func newLhsObjT() *LhsObjT {
	return &LhsObjT{parser_parse_ast_keyword_tokBase{
		token:       "lhs",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*LhsObjT) Is_PKeyword()           {}
func (*LhsObjT) Is_PKeywordLang()       {}
func (*LhsObjT) Is_PKw()                {}
func (*LhsObjT) Is_PReservedString()    {}
func (*LhsObjT) Is_RReformatPad()       {}
func (*LhsObjT) Is_RRightSpace()        {}
func (*LhsObjT) ProductPrefix() string  { return "Lhs" }
func (*LhsObjT) ProductElements() []any { return nil }

type IfObjT struct {
	parser_parse_ast_keyword_tokBase
}

var IfObj = newIfObjT()

func newIfObjT() *IfObjT {
	return &IfObjT{parser_parse_ast_keyword_tokBase{
		token:       "if",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*IfObjT) Is_PKeyword()           {}
func (*IfObjT) Is_PKeywordIf()         {}
func (*IfObjT) Is_PKeywordStmt()       {}
func (*IfObjT) Is_PKw()                {}
func (*IfObjT) Is_PReservedString()    {}
func (*IfObjT) Is_RReformatPad()       {}
func (*IfObjT) Is_RRightSpace()        {}
func (*IfObjT) ProductPrefix() string  { return "If" }
func (*IfObjT) ProductElements() []any { return nil }

type ElseifT struct {
	parser_parse_ast_keyword_tokBase
}

var Elseif = newElseifT()

func newElseifT() *ElseifT {
	return &ElseifT{parser_parse_ast_keyword_tokBase{
		token:       "elseif",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ElseifT) Is_PKeyword()           {}
func (*ElseifT) Is_PKeywordIf()         {}
func (*ElseifT) Is_PKeywordStmt()       {}
func (*ElseifT) Is_PKw()                {}
func (*ElseifT) Is_PReservedString()    {}
func (*ElseifT) Is_RLeftSpace()         {}
func (*ElseifT) Is_RReformatPad()       {}
func (*ElseifT) Is_RRightSpace()        {}
func (*ElseifT) ProductPrefix() string  { return "Elseif" }
func (*ElseifT) ProductElements() []any { return nil }

type ElseT struct {
	parser_parse_ast_keyword_tokBase
}

var Else = newElseT()

func newElseT() *ElseT {
	return &ElseT{parser_parse_ast_keyword_tokBase{
		token:       "else",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ElseT) Is_PKeyword()           {}
func (*ElseT) Is_PKeywordStmt()       {}
func (*ElseT) Is_PKw()                {}
func (*ElseT) Is_PReservedString()    {}
func (*ElseT) Is_RLeftSpace()         {}
func (*ElseT) Is_RReformatPad()       {}
func (*ElseT) Is_RRightSpace()        {}
func (*ElseT) ProductPrefix() string  { return "Else" }
func (*ElseT) ProductElements() []any { return nil }

type WhileObjT struct {
	parser_parse_ast_keyword_tokBase
}

var WhileObj = newWhileObjT()

func newWhileObjT() *WhileObjT {
	return &WhileObjT{parser_parse_ast_keyword_tokBase{
		token:       "while",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*WhileObjT) Is_PKeyword()           {}
func (*WhileObjT) Is_PKeywordStmt()       {}
func (*WhileObjT) Is_PKw()                {}
func (*WhileObjT) Is_PReservedString()    {}
func (*WhileObjT) Is_RReformatPad()       {}
func (*WhileObjT) Is_RRightSpace()        {}
func (*WhileObjT) ProductPrefix() string  { return "While" }
func (*WhileObjT) ProductElements() []any { return nil }

type FoldObjT struct {
	parser_parse_ast_keyword_tokBase
}

var FoldObj = newFoldObjT()

func newFoldObjT() *FoldObjT {
	return &FoldObjT{parser_parse_ast_keyword_tokBase{
		token:       "fold",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*FoldObjT) Is_PKeyword()           {}
func (*FoldObjT) Is_PKeywordStmt()       {}
func (*FoldObjT) Is_PKw()                {}
func (*FoldObjT) Is_PReservedString()    {}
func (*FoldObjT) Is_RReformatPad()       {}
func (*FoldObjT) Is_RRightSpace()        {}
func (*FoldObjT) ProductPrefix() string  { return "Fold" }
func (*FoldObjT) ProductElements() []any { return nil }

type UnfoldObjT struct {
	parser_parse_ast_keyword_tokBase
}

var UnfoldObj = newUnfoldObjT()

func newUnfoldObjT() *UnfoldObjT {
	return &UnfoldObjT{parser_parse_ast_keyword_tokBase{
		token:       "unfold",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*UnfoldObjT) Is_PKeyword()           {}
func (*UnfoldObjT) Is_PKeywordStmt()       {}
func (*UnfoldObjT) Is_PKw()                {}
func (*UnfoldObjT) Is_PReservedString()    {}
func (*UnfoldObjT) Is_RReformatPad()       {}
func (*UnfoldObjT) Is_RRightSpace()        {}
func (*UnfoldObjT) ProductPrefix() string  { return "Unfold" }
func (*UnfoldObjT) ProductElements() []any { return nil }

type InhaleObjT struct {
	parser_parse_ast_keyword_tokBase
}

var InhaleObj = newInhaleObjT()

func newInhaleObjT() *InhaleObjT {
	return &InhaleObjT{parser_parse_ast_keyword_tokBase{
		token:       "inhale",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*InhaleObjT) Is_PKeyword()           {}
func (*InhaleObjT) Is_PKeywordStmt()       {}
func (*InhaleObjT) Is_PKw()                {}
func (*InhaleObjT) Is_PReservedString()    {}
func (*InhaleObjT) Is_RReformatPad()       {}
func (*InhaleObjT) Is_RRightSpace()        {}
func (*InhaleObjT) ProductPrefix() string  { return "Inhale" }
func (*InhaleObjT) ProductElements() []any { return nil }

type ExhaleObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ExhaleObj = newExhaleObjT()

func newExhaleObjT() *ExhaleObjT {
	return &ExhaleObjT{parser_parse_ast_keyword_tokBase{
		token:       "exhale",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ExhaleObjT) Is_PKeyword()           {}
func (*ExhaleObjT) Is_PKeywordStmt()       {}
func (*ExhaleObjT) Is_PKw()                {}
func (*ExhaleObjT) Is_PReservedString()    {}
func (*ExhaleObjT) Is_RReformatPad()       {}
func (*ExhaleObjT) Is_RRightSpace()        {}
func (*ExhaleObjT) ProductPrefix() string  { return "Exhale" }
func (*ExhaleObjT) ProductElements() []any { return nil }

type PackageObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PackageObj = newPackageObjT()

func newPackageObjT() *PackageObjT {
	return &PackageObjT{parser_parse_ast_keyword_tokBase{
		token:       "package",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PackageObjT) Is_PKeyword()           {}
func (*PackageObjT) Is_PKeywordStmt()       {}
func (*PackageObjT) Is_PKw()                {}
func (*PackageObjT) Is_PReservedString()    {}
func (*PackageObjT) Is_RReformatPad()       {}
func (*PackageObjT) Is_RRightSpace()        {}
func (*PackageObjT) ProductPrefix() string  { return "Package" }
func (*PackageObjT) ProductElements() []any { return nil }

type ApplyObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ApplyObj = newApplyObjT()

func newApplyObjT() *ApplyObjT {
	return &ApplyObjT{parser_parse_ast_keyword_tokBase{
		token:       "apply",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ApplyObjT) Is_PKeyword()           {}
func (*ApplyObjT) Is_PKeywordStmt()       {}
func (*ApplyObjT) Is_PKw()                {}
func (*ApplyObjT) Is_PReservedString()    {}
func (*ApplyObjT) Is_RReformatPad()       {}
func (*ApplyObjT) Is_RRightSpace()        {}
func (*ApplyObjT) ProductPrefix() string  { return "Apply" }
func (*ApplyObjT) ProductElements() []any { return nil }

type AssertObjT struct {
	parser_parse_ast_keyword_tokBase
}

var AssertObj = newAssertObjT()

func newAssertObjT() *AssertObjT {
	return &AssertObjT{parser_parse_ast_keyword_tokBase{
		token:       "assert",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*AssertObjT) Is_PKeyword()           {}
func (*AssertObjT) Is_PKeywordStmt()       {}
func (*AssertObjT) Is_PKw()                {}
func (*AssertObjT) Is_PReservedString()    {}
func (*AssertObjT) Is_RReformatPad()       {}
func (*AssertObjT) Is_RRightSpace()        {}
func (*AssertObjT) ProductPrefix() string  { return "Assert" }
func (*AssertObjT) ProductElements() []any { return nil }

type AssumeObjT struct {
	parser_parse_ast_keyword_tokBase
}

var AssumeObj = newAssumeObjT()

func newAssumeObjT() *AssumeObjT {
	return &AssumeObjT{parser_parse_ast_keyword_tokBase{
		token:       "assume",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*AssumeObjT) Is_PKeyword()           {}
func (*AssumeObjT) Is_PKeywordStmt()       {}
func (*AssumeObjT) Is_PKw()                {}
func (*AssumeObjT) Is_PReservedString()    {}
func (*AssumeObjT) Is_RReformatPad()       {}
func (*AssumeObjT) Is_RRightSpace()        {}
func (*AssumeObjT) ProductPrefix() string  { return "Assume" }
func (*AssumeObjT) ProductElements() []any { return nil }

type VarT struct {
	parser_parse_ast_keyword_tokBase
}

var Var = newVarT()

func newVarT() *VarT {
	return &VarT{parser_parse_ast_keyword_tokBase{
		token:       "var",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*VarT) Is_PKeyword()           {}
func (*VarT) Is_PKeywordStmt()       {}
func (*VarT) Is_PKw()                {}
func (*VarT) Is_PReservedString()    {}
func (*VarT) Is_RReformatPad()       {}
func (*VarT) Is_RRightSpace()        {}
func (*VarT) ProductPrefix() string  { return "Var" }
func (*VarT) ProductElements() []any { return nil }

type LabelObjT struct {
	parser_parse_ast_keyword_tokBase
}

var LabelObj = newLabelObjT()

func newLabelObjT() *LabelObjT {
	return &LabelObjT{parser_parse_ast_keyword_tokBase{
		token:       "label",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*LabelObjT) Is_PKeyword()           {}
func (*LabelObjT) Is_PKeywordStmt()       {}
func (*LabelObjT) Is_PKw()                {}
func (*LabelObjT) Is_PReservedString()    {}
func (*LabelObjT) Is_RReformatPad()       {}
func (*LabelObjT) Is_RRightSpace()        {}
func (*LabelObjT) ProductPrefix() string  { return "Label" }
func (*LabelObjT) ProductElements() []any { return nil }

type GotoObjT struct {
	parser_parse_ast_keyword_tokBase
}

var GotoObj = newGotoObjT()

func newGotoObjT() *GotoObjT {
	return &GotoObjT{parser_parse_ast_keyword_tokBase{
		token:       "goto",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*GotoObjT) Is_PKeyword()           {}
func (*GotoObjT) Is_PKeywordStmt()       {}
func (*GotoObjT) Is_PKw()                {}
func (*GotoObjT) Is_PReservedString()    {}
func (*GotoObjT) Is_RReformatPad()       {}
func (*GotoObjT) Is_RRightSpace()        {}
func (*GotoObjT) ProductPrefix() string  { return "Goto" }
func (*GotoObjT) ProductElements() []any { return nil }

type QuasihavocObjT struct {
	parser_parse_ast_keyword_tokBase
}

var QuasihavocObj = newQuasihavocObjT()

func newQuasihavocObjT() *QuasihavocObjT {
	return &QuasihavocObjT{parser_parse_ast_keyword_tokBase{
		token:       "quasihavoc",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*QuasihavocObjT) Is_PKeyword()           {}
func (*QuasihavocObjT) Is_PKeywordStmt()       {}
func (*QuasihavocObjT) Is_PKw()                {}
func (*QuasihavocObjT) Is_PReservedString()    {}
func (*QuasihavocObjT) Is_RReformatPad()       {}
func (*QuasihavocObjT) Is_RRightSpace()        {}
func (*QuasihavocObjT) ProductPrefix() string  { return "Quasihavoc" }
func (*QuasihavocObjT) ProductElements() []any { return nil }

type QuasihavocallObjT struct {
	parser_parse_ast_keyword_tokBase
}

var QuasihavocallObj = newQuasihavocallObjT()

func newQuasihavocallObjT() *QuasihavocallObjT {
	return &QuasihavocallObjT{parser_parse_ast_keyword_tokBase{
		token:       "quasihavocall",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*QuasihavocallObjT) Is_PKeyword()           {}
func (*QuasihavocallObjT) Is_PKeywordStmt()       {}
func (*QuasihavocallObjT) Is_PKw()                {}
func (*QuasihavocallObjT) Is_PReservedString()    {}
func (*QuasihavocallObjT) Is_RReformatPad()       {}
func (*QuasihavocallObjT) Is_RRightSpace()        {}
func (*QuasihavocallObjT) ProductPrefix() string  { return "Quasihavocall" }
func (*QuasihavocallObjT) ProductElements() []any { return nil }

type TrueT struct {
	parser_parse_ast_keyword_tokBase
}

var True = newTrueT()

func newTrueT() *TrueT {
	return &TrueT{parser_parse_ast_keyword_tokBase{
		token:       "true",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*TrueT) Is_PKeyword()           {}
func (*TrueT) Is_PKeywordAtom()       {}
func (*TrueT) Is_PKeywordConstant()   {}
func (*TrueT) Is_PKw()                {}
func (*TrueT) Is_PReservedString()    {}
func (*TrueT) Is_RReformatPad()       {}
func (*TrueT) ProductPrefix() string  { return "True" }
func (*TrueT) ProductElements() []any { return nil }

type FalseT struct {
	parser_parse_ast_keyword_tokBase
}

var False = newFalseT()

func newFalseT() *FalseT {
	return &FalseT{parser_parse_ast_keyword_tokBase{
		token:       "false",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*FalseT) Is_PKeyword()           {}
func (*FalseT) Is_PKeywordAtom()       {}
func (*FalseT) Is_PKeywordConstant()   {}
func (*FalseT) Is_PKw()                {}
func (*FalseT) Is_PReservedString()    {}
func (*FalseT) Is_RReformatPad()       {}
func (*FalseT) ProductPrefix() string  { return "False" }
func (*FalseT) ProductElements() []any { return nil }

type NullT struct {
	parser_parse_ast_keyword_tokBase
}

var Null = newNullT()

func newNullT() *NullT {
	return &NullT{parser_parse_ast_keyword_tokBase{
		token:       "null",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*NullT) Is_PKeyword()           {}
func (*NullT) Is_PKeywordAtom()       {}
func (*NullT) Is_PKeywordConstant()   {}
func (*NullT) Is_PKw()                {}
func (*NullT) Is_PReservedString()    {}
func (*NullT) Is_RReformatPad()       {}
func (*NullT) ProductPrefix() string  { return "Null" }
func (*NullT) ProductElements() []any { return nil }

type NoneT struct {
	parser_parse_ast_keyword_tokBase
}

var None = newNoneT()

func newNoneT() *NoneT {
	return &NoneT{parser_parse_ast_keyword_tokBase{
		token:       "none",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*NoneT) Is_PKeyword()           {}
func (*NoneT) Is_PKeywordConstant()   {}
func (*NoneT) Is_PKw()                {}
func (*NoneT) Is_PReservedString()    {}
func (*NoneT) Is_RReformatPad()       {}
func (*NoneT) ProductPrefix() string  { return "None" }
func (*NoneT) ProductElements() []any { return nil }

type WildcardT struct {
	parser_parse_ast_keyword_tokBase
}

var Wildcard = newWildcardT()

func newWildcardT() *WildcardT {
	return &WildcardT{parser_parse_ast_keyword_tokBase{
		token:       "wildcard",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*WildcardT) Is_PKeyword()           {}
func (*WildcardT) Is_PKeywordConstant()   {}
func (*WildcardT) Is_PKw()                {}
func (*WildcardT) Is_PReservedString()    {}
func (*WildcardT) Is_RReformatPad()       {}
func (*WildcardT) ProductPrefix() string  { return "Wildcard" }
func (*WildcardT) ProductElements() []any { return nil }

type WriteT struct {
	parser_parse_ast_keyword_tokBase
}

var Write = newWriteT()

func newWriteT() *WriteT {
	return &WriteT{parser_parse_ast_keyword_tokBase{
		token:       "write",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*WriteT) Is_PKeyword()           {}
func (*WriteT) Is_PKeywordConstant()   {}
func (*WriteT) Is_PKw()                {}
func (*WriteT) Is_PReservedString()    {}
func (*WriteT) Is_RReformatPad()       {}
func (*WriteT) ProductPrefix() string  { return "Write" }
func (*WriteT) ProductElements() []any { return nil }

type EpsilonT struct {
	parser_parse_ast_keyword_tokBase
}

var Epsilon = newEpsilonT()

func newEpsilonT() *EpsilonT {
	return &EpsilonT{parser_parse_ast_keyword_tokBase{
		token:       "epsilon",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*EpsilonT) Is_PKeyword()           {}
func (*EpsilonT) Is_PKeywordConstant()   {}
func (*EpsilonT) Is_PKw()                {}
func (*EpsilonT) Is_PReservedString()    {}
func (*EpsilonT) Is_RReformatPad()       {}
func (*EpsilonT) ProductPrefix() string  { return "Epsilon" }
func (*EpsilonT) ProductElements() []any { return nil }

type IntObjT struct {
	parser_parse_ast_keyword_tokBase
}

var IntObj = newIntObjT()

func newIntObjT() *IntObjT {
	return &IntObjT{parser_parse_ast_keyword_tokBase{
		token:       "Int",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*IntObjT) Is_PKeyword()           {}
func (*IntObjT) Is_PKeywordType()       {}
func (*IntObjT) Is_PKw()                {}
func (*IntObjT) Is_PReservedString()    {}
func (*IntObjT) Is_RReformatPad()       {}
func (*IntObjT) ProductPrefix() string  { return "Int" }
func (*IntObjT) ProductElements() []any { return nil }

type BoolObjT struct {
	parser_parse_ast_keyword_tokBase
}

var BoolObj = newBoolObjT()

func newBoolObjT() *BoolObjT {
	return &BoolObjT{parser_parse_ast_keyword_tokBase{
		token:       "Bool",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*BoolObjT) Is_PKeyword()           {}
func (*BoolObjT) Is_PKeywordType()       {}
func (*BoolObjT) Is_PKw()                {}
func (*BoolObjT) Is_PReservedString()    {}
func (*BoolObjT) Is_RReformatPad()       {}
func (*BoolObjT) ProductPrefix() string  { return "Bool" }
func (*BoolObjT) ProductElements() []any { return nil }

type PermObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PermObj = newPermObjT()

func newPermObjT() *PermObjT {
	return &PermObjT{parser_parse_ast_keyword_tokBase{
		token:       "Perm",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PermObjT) Is_PKeyword()           {}
func (*PermObjT) Is_PKeywordType()       {}
func (*PermObjT) Is_PKw()                {}
func (*PermObjT) Is_PReservedString()    {}
func (*PermObjT) Is_RReformatPad()       {}
func (*PermObjT) ProductPrefix() string  { return "Perm" }
func (*PermObjT) ProductElements() []any { return nil }

type RefObjT struct {
	parser_parse_ast_keyword_tokBase
}

var RefObj = newRefObjT()

func newRefObjT() *RefObjT {
	return &RefObjT{parser_parse_ast_keyword_tokBase{
		token:       "Ref",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RefObjT) Is_PKeyword()           {}
func (*RefObjT) Is_PKeywordType()       {}
func (*RefObjT) Is_PKw()                {}
func (*RefObjT) Is_PReservedString()    {}
func (*RefObjT) Is_RReformatPad()       {}
func (*RefObjT) ProductPrefix() string  { return "Ref" }
func (*RefObjT) ProductElements() []any { return nil }

type RationalObjT struct {
	parser_parse_ast_keyword_tokBase
}

var RationalObj = newRationalObjT()

func newRationalObjT() *RationalObjT {
	return &RationalObjT{parser_parse_ast_keyword_tokBase{
		token:       "Rational",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RationalObjT) Is_PKeyword()           {}
func (*RationalObjT) Is_PKeywordType()       {}
func (*RationalObjT) Is_PKw()                {}
func (*RationalObjT) Is_PReservedString()    {}
func (*RationalObjT) Is_RReformatPad()       {}
func (*RationalObjT) ProductPrefix() string  { return "Rational" }
func (*RationalObjT) ProductElements() []any { return nil }

type SetT struct {
	parser_parse_ast_keyword_tokBase
}

var Set = newSetT()

func newSetT() *SetT {
	return &SetT{parser_parse_ast_keyword_tokBase{
		token:       "Set",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*SetT) Is_PKeyword()           {}
func (*SetT) Is_PKeywordType()       {}
func (*SetT) Is_PKw()                {}
func (*SetT) Is_PReservedString()    {}
func (*SetT) Is_RReformatPad()       {}
func (*SetT) ProductPrefix() string  { return "Set" }
func (*SetT) ProductElements() []any { return nil }

type SeqT struct {
	parser_parse_ast_keyword_tokBase
}

var Seq = newSeqT()

func newSeqT() *SeqT {
	return &SeqT{parser_parse_ast_keyword_tokBase{
		token:       "Seq",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*SeqT) Is_PKeyword()           {}
func (*SeqT) Is_PKeywordType()       {}
func (*SeqT) Is_PKw()                {}
func (*SeqT) Is_PReservedString()    {}
func (*SeqT) Is_RReformatPad()       {}
func (*SeqT) ProductPrefix() string  { return "Seq" }
func (*SeqT) ProductElements() []any { return nil }

type MapT struct {
	parser_parse_ast_keyword_tokBase
}

var Map = newMapT()

func newMapT() *MapT {
	return &MapT{parser_parse_ast_keyword_tokBase{
		token:       "Map",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*MapT) Is_PKeyword()           {}
func (*MapT) Is_PKeywordType()       {}
func (*MapT) Is_PKw()                {}
func (*MapT) Is_PReservedString()    {}
func (*MapT) Is_RReformatPad()       {}
func (*MapT) ProductPrefix() string  { return "Map" }
func (*MapT) ProductElements() []any { return nil }

type MultisetT struct {
	parser_parse_ast_keyword_tokBase
}

var Multiset = newMultisetT()

func newMultisetT() *MultisetT {
	return &MultisetT{parser_parse_ast_keyword_tokBase{
		token:       "Multiset",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*MultisetT) Is_PKeyword()           {}
func (*MultisetT) Is_PKeywordType()       {}
func (*MultisetT) Is_PKw()                {}
func (*MultisetT) Is_PReservedString()    {}
func (*MultisetT) Is_RReformatPad()       {}
func (*MultisetT) ProductPrefix() string  { return "Multiset" }
func (*MultisetT) ProductElements() []any { return nil }

type LParenT struct {
	parser_parse_ast_keyword_tokBase
}

var LParen = newLParenT()

func newLParenT() *LParenT {
	return &LParenT{parser_parse_ast_keyword_tokBase{
		token:       "(",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*LParenT) Is_PReservedString()    {}
func (*LParenT) Is_PSym()               {}
func (*LParenT) Is_PSymbol()            {}
func (*LParenT) Is_PSymbolLang()        {}
func (*LParenT) Is_Paren()              {}
func (*LParenT) Is_RReformatPad()       {}
func (*LParenT) Is_Group() {}
func (*LParenT) ProductPrefix() string  { return "LParen" }
func (*LParenT) ProductElements() []any { return nil }

type RParenT struct {
	parser_parse_ast_keyword_tokBase
}

var RParen = newRParenT()

func newRParenT() *RParenT {
	return &RParenT{parser_parse_ast_keyword_tokBase{
		token:       ")",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RParenT) Is_PReservedString()    {}
func (*RParenT) Is_PSym()               {}
func (*RParenT) Is_PSymbol()            {}
func (*RParenT) Is_PSymbolLang()        {}
func (*RParenT) Is_Paren()              {}
func (*RParenT) Is_RReformatPad()       {}
func (*RParenT) Is_Group() {}
func (*RParenT) ProductPrefix() string  { return "RParen" }
func (*RParenT) ProductElements() []any { return nil }

type LAngleT struct {
	parser_parse_ast_keyword_tokBase
}

var LAngle = newLAngleT()

func newLAngleT() *LAngleT {
	return &LAngleT{parser_parse_ast_keyword_tokBase{
		token:       "<",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*LAngleT) Is_Angle()              {}
func (*LAngleT) Is_PReservedString()    {}
func (*LAngleT) Is_PSym()               {}
func (*LAngleT) Is_PSymbol()            {}
func (*LAngleT) Is_PSymbolLang()        {}
func (*LAngleT) Is_RReformatPad()       {}
func (*LAngleT) Is_Group() {}
func (*LAngleT) ProductPrefix() string  { return "LAngle" }
func (*LAngleT) ProductElements() []any { return nil }

type RAngleT struct {
	parser_parse_ast_keyword_tokBase
}

var RAngle = newRAngleT()

func newRAngleT() *RAngleT {
	return &RAngleT{parser_parse_ast_keyword_tokBase{
		token:       ">",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RAngleT) Is_Angle()              {}
func (*RAngleT) Is_PReservedString()    {}
func (*RAngleT) Is_PSym()               {}
func (*RAngleT) Is_PSymbol()            {}
func (*RAngleT) Is_PSymbolLang()        {}
func (*RAngleT) Is_RReformatPad()       {}
func (*RAngleT) Is_Group() {}
func (*RAngleT) ProductPrefix() string  { return "RAngle" }
func (*RAngleT) ProductElements() []any { return nil }

type LBraceT struct {
	parser_parse_ast_keyword_tokBase
}

var LBrace = newLBraceT()

func newLBraceT() *LBraceT {
	return &LBraceT{parser_parse_ast_keyword_tokBase{
		token:       "{",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*LBraceT) Is_Brace()              {}
func (*LBraceT) Is_PReservedString()    {}
func (*LBraceT) Is_PSym()               {}
func (*LBraceT) Is_PSymbol()            {}
func (*LBraceT) Is_PSymbolLang()        {}
func (*LBraceT) Is_RReformatPad()       {}
func (*LBraceT) Is_Group() {}
func (*LBraceT) ProductPrefix() string  { return "LBrace" }
func (*LBraceT) ProductElements() []any { return nil }

type RBraceT struct {
	parser_parse_ast_keyword_tokBase
}

var RBrace = newRBraceT()

func newRBraceT() *RBraceT {
	return &RBraceT{parser_parse_ast_keyword_tokBase{
		token:       "}",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RBraceT) Is_Brace()              {}
func (*RBraceT) Is_PReservedString()    {}
func (*RBraceT) Is_PSym()               {}
func (*RBraceT) Is_PSymbol()            {}
func (*RBraceT) Is_PSymbolLang()        {}
func (*RBraceT) Is_RReformatPad()       {}
func (*RBraceT) Is_Group() {}
func (*RBraceT) ProductPrefix() string  { return "RBrace" }
func (*RBraceT) ProductElements() []any { return nil }

type LBracketT struct {
	parser_parse_ast_keyword_tokBase
}

var LBracket = newLBracketT()

func newLBracketT() *LBracketT {
	return &LBracketT{parser_parse_ast_keyword_tokBase{
		token:       "[",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*LBracketT) Is_Bracket()            {}
func (*LBracketT) Is_PReservedString()    {}
func (*LBracketT) Is_PSym()               {}
func (*LBracketT) Is_PSymbol()            {}
func (*LBracketT) Is_PSymbolLang()        {}
func (*LBracketT) Is_RReformatPad()       {}
func (*LBracketT) Is_Group() {}
func (*LBracketT) ProductPrefix() string  { return "LBracket" }
func (*LBracketT) ProductElements() []any { return nil }

type RBracketT struct {
	parser_parse_ast_keyword_tokBase
}

var RBracket = newRBracketT()

func newRBracketT() *RBracketT {
	return &RBracketT{parser_parse_ast_keyword_tokBase{
		token:       "]",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RBracketT) Is_Bracket()            {}
func (*RBracketT) Is_PReservedString()    {}
func (*RBracketT) Is_PSym()               {}
func (*RBracketT) Is_PSymbol()            {}
func (*RBracketT) Is_PSymbolLang()        {}
func (*RBracketT) Is_RReformatPad()       {}
func (*RBracketT) Is_Group() {}
func (*RBracketT) ProductPrefix() string  { return "RBracket" }
func (*RBracketT) ProductElements() []any { return nil }

type QuoteT struct {
	parser_parse_ast_keyword_tokBase
}

var Quote = newQuoteT()

func newQuoteT() *QuoteT {
	return &QuoteT{parser_parse_ast_keyword_tokBase{
		token:       "\"",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*QuoteT) Is_Group()              {}
func (*QuoteT) Is_PReservedString()    {}
func (*QuoteT) Is_PSym()               {}
func (*QuoteT) Is_PSymbol()            {}
func (*QuoteT) Is_PSymbolLang()        {}
func (*QuoteT) Is_RReformatPad()       {}
func (*QuoteT) ProductPrefix() string  { return "Quote" }
func (*QuoteT) ProductElements() []any { return nil }

type CommaT struct {
	parser_parse_ast_keyword_tokBase
}

var Comma = newCommaT()

func newCommaT() *CommaT {
	return &CommaT{parser_parse_ast_keyword_tokBase{
		token:       ",",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*CommaT) Is_PReservedString()    {}
func (*CommaT) Is_PSym()               {}
func (*CommaT) Is_PSymbol()            {}
func (*CommaT) Is_PSymbolLang()        {}
func (*CommaT) Is_RReformatPad()       {}
func (*CommaT) Is_RRightSpace()        {}
func (*CommaT) ProductPrefix() string  { return "Comma" }
func (*CommaT) ProductElements() []any { return nil }

type SemiT struct {
	parser_parse_ast_keyword_tokBase
}

var Semi = newSemiT()

func newSemiT() *SemiT {
	return &SemiT{parser_parse_ast_keyword_tokBase{
		token:       ";",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*SemiT) Is_PReservedString()    {}
func (*SemiT) Is_PSym()               {}
func (*SemiT) Is_PSymbol()            {}
func (*SemiT) Is_PSymbolLang()        {}
func (*SemiT) Is_RReformatPad()       {}
func (*SemiT) ProductPrefix() string  { return "Semi" }
func (*SemiT) ProductElements() []any { return nil }

// Used for domain interpretations or type annotations
type ColonT struct {
	parser_parse_ast_keyword_tokBase
}

var Colon = newColonT()

func newColonT() *ColonT {
	return &ColonT{parser_parse_ast_keyword_tokBase{
		token:       ":",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ColonT) Is_PReservedString()    {}
func (*ColonT) Is_PSym()               {}
func (*ColonT) Is_PSymbol()            {}
func (*ColonT) Is_PSymbolLang()        {}
func (*ColonT) Is_RReformatPad()       {}
func (*ColonT) Is_RRightSpace()        {}
func (*ColonT) ProductPrefix() string  { return "Colon" }
func (*ColonT) ProductElements() []any { return nil }

// Used for quantifiers
type ColonColonT struct {
	parser_parse_ast_keyword_tokBase
}

var ColonColon = newColonColonT()

func newColonColonT() *ColonColonT {
	return &ColonColonT{parser_parse_ast_keyword_tokBase{
		token:       "::",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   true,
		rightGroup:  true,
		rightPad:    rt.Some[RNode](NewRLine()),
		requirePure: false,
	}}
}
func (*ColonColonT) Is_PReservedString()     {}
func (*ColonColonT) Is_PSym()                {}
func (*ColonColonT) Is_PSymbol()             {}
func (*ColonColonT) Is_PSymbolLang()         {}
func (*ColonColonT) Is_RLeftSpace()          {}
func (*ColonColonT) Is_RReformatPad()        {}
func (*ColonColonT) Is_RRightNestGroupLine() {}
func (*ColonColonT) Is_RRightGroupLine() {}
func (*ColonColonT) ProductPrefix() string   { return "ColonColon" }
func (*ColonColonT) ProductElements() []any  { return nil }

// Used for annotations
type AtT struct {
	parser_parse_ast_keyword_tokBase
}

var At = newAtT()

func newAtT() *AtT {
	return &AtT{parser_parse_ast_keyword_tokBase{
		token:       "@",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*AtT) Is_PReservedString()    {}
func (*AtT) Is_PSym()               {}
func (*AtT) Is_PSymbol()            {}
func (*AtT) Is_PSymbolLang()        {}
func (*AtT) Is_RReformatPad()       {}
func (*AtT) ProductPrefix() string  { return "At" }
func (*AtT) ProductElements() []any { return nil }

// Used for `new(*)`
type StarObjT struct {
	parser_parse_ast_keyword_tokBase
}

var StarObj = newStarObjT()

func newStarObjT() *StarObjT {
	return &StarObjT{parser_parse_ast_keyword_tokBase{
		token:       "*",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*StarObjT) Is_PReservedString()    {}
func (*StarObjT) Is_PSym()               {}
func (*StarObjT) Is_PSymbol()            {}
func (*StarObjT) Is_PSymbolLang()        {}
func (*StarObjT) Is_RReformatPad()       {}
func (*StarObjT) ProductPrefix() string  { return "Star" }
func (*StarObjT) ProductElements() []any { return nil }

// Currently unused
type NewlineT struct {
	parser_parse_ast_keyword_tokBase
}

var Newline = newNewlineT()

func newNewlineT() *NewlineT {
	return &NewlineT{parser_parse_ast_keyword_tokBase{
		token:       "\n",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*NewlineT) Is_PReservedString()    {}
func (*NewlineT) Is_PSym()               {}
func (*NewlineT) Is_PSymbol()            {}
func (*NewlineT) Is_PSymbolLang()        {}
func (*NewlineT) Is_RReformatPad()       {}
func (*NewlineT) ProductPrefix() string  { return "Newline" }
func (*NewlineT) ProductElements() []any { return nil }

type WandObjT struct {
	parser_parse_ast_keyword_tokBase
}

var WandObj = newWandObjT()

func newWandObjT() *WandObjT {
	return &WandObjT{parser_parse_ast_keyword_tokBase{
		token:       "--*",
		sigs:        parser_parse_ast_keyword_sigs(parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Impure()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Impure()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Wand()))),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*WandObjT) Is_PBinaryOp()          {}
func (*WandObjT) Is_POperator()          {}
func (*WandObjT) Is_PReservedString()    {}
func (*WandObjT) Is_PSignaturesOp()      {}
func (*WandObjT) Is_PSym()               {}
func (*WandObjT) Is_PSymbol()            {}
func (*WandObjT) Is_PSymbolOp()          {}
func (*WandObjT) Is_RReformatPad()       {}
func (*WandObjT) ProductPrefix() string  { return "Wand" }
func (*WandObjT) ProductElements() []any { return nil }

type EqEqT struct {
	parser_parse_ast_keyword_tokBase
}

var EqEq = newEqEqT()

func newEqEqT() *EqEqT {
	return &EqEqT{parser_parse_ast_keyword_tokBase{
		token:       "==",
		sigs:        parser_parse_ast_keyword_eqOpSignatures(),
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   true,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRLine()),
		requirePure: true,
	}}
}
func (*EqEqT) Is_PBinaryOp()          {}
func (*EqEqT) Is_PEqOp()              {}
func (*EqEqT) Is_POperator()          {}
func (*EqEqT) Is_PReservedString()    {}
func (*EqEqT) Is_PSignaturesOp()      {}
func (*EqEqT) Is_PStickLeftOp()       {}
func (*EqEqT) Is_PSym()               {}
func (*EqEqT) Is_PSymbol()            {}
func (*EqEqT) Is_PSymbolOp()          {}
func (*EqEqT) Is_RReformatPad()       {}
func (*EqEqT) ProductPrefix() string  { return "EqEq" }
func (*EqEqT) ProductElements() []any { return nil }

type NeT struct {
	parser_parse_ast_keyword_tokBase
}

var Ne = newNeT()

func newNeT() *NeT {
	return &NeT{parser_parse_ast_keyword_tokBase{
		token:       "!=",
		sigs:        parser_parse_ast_keyword_eqOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: true,
	}}
}
func (*NeT) Is_PBinaryOp()          {}
func (*NeT) Is_PEqOp()              {}
func (*NeT) Is_POperator()          {}
func (*NeT) Is_PReservedString()    {}
func (*NeT) Is_PSignaturesOp()      {}
func (*NeT) Is_PSym()               {}
func (*NeT) Is_PSymbol()            {}
func (*NeT) Is_PSymbolOp()          {}
func (*NeT) Is_RReformatPad()       {}
func (*NeT) ProductPrefix() string  { return "Ne" }
func (*NeT) ProductElements() []any { return nil }

type LeT struct {
	parser_parse_ast_keyword_tokBase
}

var Le = newLeT()

func newLeT() *LeT {
	return &LeT{parser_parse_ast_keyword_tokBase{
		token:       "<=",
		sigs:        parser_parse_ast_keyword_cmpOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*LeT) Is_PBinaryOp()          {}
func (*LeT) Is_PCmpOp()             {}
func (*LeT) Is_POperator()          {}
func (*LeT) Is_PReservedString()    {}
func (*LeT) Is_PSignaturesOp()      {}
func (*LeT) Is_PSym()               {}
func (*LeT) Is_PSymbol()            {}
func (*LeT) Is_PSymbolOp()          {}
func (*LeT) Is_RReformatPad()       {}
func (*LeT) ProductPrefix() string  { return "Le" }
func (*LeT) ProductElements() []any { return nil }

type GeT struct {
	parser_parse_ast_keyword_tokBase
}

var Ge = newGeT()

func newGeT() *GeT {
	return &GeT{parser_parse_ast_keyword_tokBase{
		token:       ">=",
		sigs:        parser_parse_ast_keyword_cmpOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*GeT) Is_PBinaryOp()          {}
func (*GeT) Is_PCmpOp()             {}
func (*GeT) Is_POperator()          {}
func (*GeT) Is_PReservedString()    {}
func (*GeT) Is_PSignaturesOp()      {}
func (*GeT) Is_PSym()               {}
func (*GeT) Is_PSymbol()            {}
func (*GeT) Is_PSymbolOp()          {}
func (*GeT) Is_RReformatPad()       {}
func (*GeT) ProductPrefix() string  { return "Ge" }
func (*GeT) ProductElements() []any { return nil }

type LtT struct {
	parser_parse_ast_keyword_tokBase
}

var Lt = newLtT()

func newLtT() *LtT {
	return &LtT{parser_parse_ast_keyword_tokBase{
		token:       "<",
		sigs:        parser_parse_ast_keyword_cmpOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*LtT) Is_PBinaryOp()          {}
func (*LtT) Is_PCmpOp()             {}
func (*LtT) Is_POperator()          {}
func (*LtT) Is_PReservedString()    {}
func (*LtT) Is_PSignaturesOp()      {}
func (*LtT) Is_PSym()               {}
func (*LtT) Is_PSymbol()            {}
func (*LtT) Is_PSymbolOp()          {}
func (*LtT) Is_RReformatPad()       {}
func (*LtT) ProductPrefix() string  { return "Lt" }
func (*LtT) ProductElements() []any { return nil }

type GtT struct {
	parser_parse_ast_keyword_tokBase
}

var Gt = newGtT()

func newGtT() *GtT {
	return &GtT{parser_parse_ast_keyword_tokBase{
		token:       ">",
		sigs:        parser_parse_ast_keyword_cmpOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*GtT) Is_PBinaryOp()          {}
func (*GtT) Is_PCmpOp()             {}
func (*GtT) Is_POperator()          {}
func (*GtT) Is_PReservedString()    {}
func (*GtT) Is_PSignaturesOp()      {}
func (*GtT) Is_PSym()               {}
func (*GtT) Is_PSymbol()            {}
func (*GtT) Is_PSymbolOp()          {}
func (*GtT) Is_RReformatPad()       {}
func (*GtT) ProductPrefix() string  { return "Gt" }
func (*GtT) ProductElements() []any { return nil }

type AndAndT struct {
	parser_parse_ast_keyword_tokBase
}

var AndAnd = newAndAndT()

func newAndAndT() *AndAndT {
	return &AndAndT{parser_parse_ast_keyword_tokBase{
		token:       "&&",
		sigs:        parser_parse_ast_keyword_sigs(parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Bool()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Bool()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Impure()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Impure()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Impure()))),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*AndAndT) Is_PBinaryOp()          {}
func (*AndAndT) Is_POperator()          {}
func (*AndAndT) Is_PReservedString()    {}
func (*AndAndT) Is_PSignaturesOp()      {}
func (*AndAndT) Is_PSym()               {}
func (*AndAndT) Is_PSymbol()            {}
func (*AndAndT) Is_PSymbolOp()          {}
func (*AndAndT) Is_RReformatPad()       {}
func (*AndAndT) ProductPrefix() string  { return "AndAnd" }
func (*AndAndT) ProductElements() []any { return nil }

type OrOrT struct {
	parser_parse_ast_keyword_tokBase
}

var OrOr = newOrOrT()

func newOrOrT() *OrOrT {
	return &OrOrT{parser_parse_ast_keyword_tokBase{
		token:       "||",
		sigs:        parser_parse_ast_keyword_logicalOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*OrOrT) Is_PBinaryOp()          {}
func (*OrOrT) Is_PLogicalOp()         {}
func (*OrOrT) Is_POperator()          {}
func (*OrOrT) Is_PReservedString()    {}
func (*OrOrT) Is_PSignaturesOp()      {}
func (*OrOrT) Is_PSym()               {}
func (*OrOrT) Is_PSymbol()            {}
func (*OrOrT) Is_PSymbolOp()          {}
func (*OrOrT) Is_RReformatPad()       {}
func (*OrOrT) ProductPrefix() string  { return "OrOr" }
func (*OrOrT) ProductElements() []any { return nil }

type ImpliesObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ImpliesObj = newImpliesObjT()

func newImpliesObjT() *ImpliesObjT {
	return &ImpliesObjT{parser_parse_ast_keyword_tokBase{
		token:       "==>",
		sigs:        parser_parse_ast_keyword_sigs(parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Bool()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Bool()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Bool()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Impure()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Impure()))),
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   true,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRLine()),
		requirePure: false,
	}}
}
func (*ImpliesObjT) Is_PBinaryOp()          {}
func (*ImpliesObjT) Is_POperator()          {}
func (*ImpliesObjT) Is_PReservedString()    {}
func (*ImpliesObjT) Is_PSignaturesOp()      {}
func (*ImpliesObjT) Is_PStickLeftOp()       {}
func (*ImpliesObjT) Is_PSym()               {}
func (*ImpliesObjT) Is_PSymbol()            {}
func (*ImpliesObjT) Is_PSymbolOp()          {}
func (*ImpliesObjT) Is_RReformatPad()       {}
func (*ImpliesObjT) ProductPrefix() string  { return "Implies" }
func (*ImpliesObjT) ProductElements() []any { return nil }

type IffT struct {
	parser_parse_ast_keyword_tokBase
}

var Iff = newIffT()

func newIffT() *IffT {
	return &IffT{parser_parse_ast_keyword_tokBase{
		token:       "<==>",
		sigs:        parser_parse_ast_keyword_logicalOpSignatures(),
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   true,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRLine()),
		requirePure: false,
	}}
}
func (*IffT) Is_PBinaryOp()          {}
func (*IffT) Is_PLogicalOp()         {}
func (*IffT) Is_POperator()          {}
func (*IffT) Is_PReservedString()    {}
func (*IffT) Is_PSignaturesOp()      {}
func (*IffT) Is_PStickLeftOp()       {}
func (*IffT) Is_PSym()               {}
func (*IffT) Is_PSymbol()            {}
func (*IffT) Is_PSymbolOp()          {}
func (*IffT) Is_RReformatPad()       {}
func (*IffT) ProductPrefix() string  { return "Iff" }
func (*IffT) ProductElements() []any { return nil }

type MulObjT struct {
	parser_parse_ast_keyword_tokBase
}

var MulObj = newMulObjT()

func newMulObjT() *MulObjT {
	return &MulObjT{parser_parse_ast_keyword_tokBase{
		token:       "*",
		// The following two are not necessary if `Int` is a subtype of `Perm`
		sigs:        parser_parse_ast_keyword_sigs(parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Perm()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Perm()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Perm())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Perm()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Perm())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Perm()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Perm())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Int()))),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*MulObjT) Is_PBinaryOp()          {}
func (*MulObjT) Is_POperator()          {}
func (*MulObjT) Is_PReservedString()    {}
func (*MulObjT) Is_PSignaturesOp()      {}
func (*MulObjT) Is_PSym()               {}
func (*MulObjT) Is_PSymbol()            {}
func (*MulObjT) Is_PSymbolOp()          {}
func (*MulObjT) Is_RReformatPad()       {}
func (*MulObjT) ProductPrefix() string  { return "Mul" }
func (*MulObjT) ProductElements() []any { return nil }

type DivObjT struct {
	parser_parse_ast_keyword_tokBase
}

var DivObj = newDivObjT()

func newDivObjT() *DivObjT {
	return &DivObjT{parser_parse_ast_keyword_tokBase{
		token:       "/",
		sigs:        parser_parse_ast_keyword_sigs(parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Perm()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Perm()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Perm())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Perm()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Perm())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Perm())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Int()))),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*DivObjT) Is_PBinaryOp()          {}
func (*DivObjT) Is_POperator()          {}
func (*DivObjT) Is_PReservedString()    {}
func (*DivObjT) Is_PSignaturesOp()      {}
func (*DivObjT) Is_PSym()               {}
func (*DivObjT) Is_PSymbol()            {}
func (*DivObjT) Is_PSymbolOp()          {}
func (*DivObjT) Is_RReformatPad()       {}
func (*DivObjT) ProductPrefix() string  { return "Div" }
func (*DivObjT) ProductElements() []any { return nil }

type ArithDivT struct {
	parser_parse_ast_keyword_tokBase
}

var ArithDiv = newArithDivT()

func newArithDivT() *ArithDivT {
	return &ArithDivT{parser_parse_ast_keyword_tokBase{
		token:       "\\",
		sigs:        parser_parse_ast_keyword_intOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ArithDivT) Is_PBinaryOp()          {}
func (*ArithDivT) Is_PIntOp()             {}
func (*ArithDivT) Is_POperator()          {}
func (*ArithDivT) Is_PReservedString()    {}
func (*ArithDivT) Is_PSignaturesOp()      {}
func (*ArithDivT) Is_PSym()               {}
func (*ArithDivT) Is_PSymbol()            {}
func (*ArithDivT) Is_PSymbolOp()          {}
func (*ArithDivT) Is_RReformatPad()       {}
func (*ArithDivT) ProductPrefix() string  { return "ArithDiv" }
func (*ArithDivT) ProductElements() []any { return nil }

type ModObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ModObj = newModObjT()

func newModObjT() *ModObjT {
	return &ModObjT{parser_parse_ast_keyword_tokBase{
		token:       "%",
		sigs:        parser_parse_ast_keyword_intOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ModObjT) Is_PBinaryOp()          {}
func (*ModObjT) Is_PIntOp()             {}
func (*ModObjT) Is_POperator()          {}
func (*ModObjT) Is_PReservedString()    {}
func (*ModObjT) Is_PSignaturesOp()      {}
func (*ModObjT) Is_PSym()               {}
func (*ModObjT) Is_PSymbol()            {}
func (*ModObjT) Is_PSymbolOp()          {}
func (*ModObjT) Is_RReformatPad()       {}
func (*ModObjT) ProductPrefix() string  { return "Mod" }
func (*ModObjT) ProductElements() []any { return nil }

type PlusObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PlusObj = newPlusObjT()

func newPlusObjT() *PlusObjT {
	return &PlusObjT{parser_parse_ast_keyword_tokBase{
		token:       "+",
		sigs:        parser_parse_ast_keyword_arithOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PlusObjT) Is_PArithOp()           {}
func (*PlusObjT) Is_PBinaryOp()          {}
func (*PlusObjT) Is_POperator()          {}
func (*PlusObjT) Is_PReservedString()    {}
func (*PlusObjT) Is_PSignaturesOp()      {}
func (*PlusObjT) Is_PSym()               {}
func (*PlusObjT) Is_PSymbol()            {}
func (*PlusObjT) Is_PSymbolOp()          {}
func (*PlusObjT) Is_RReformatPad()       {}
func (*PlusObjT) ProductPrefix() string  { return "Plus" }
func (*PlusObjT) ProductElements() []any { return nil }

type PSymOp_MinusObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PSymOp_MinusObj = newPSymOp_MinusObjT()

func newPSymOp_MinusObjT() *PSymOp_MinusObjT {
	return &PSymOp_MinusObjT{parser_parse_ast_keyword_tokBase{
		token:       "-",
		sigs:        parser_parse_ast_keyword_arithOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PSymOp_MinusObjT) Is_PArithOp()           {}
func (*PSymOp_MinusObjT) Is_PBinaryOp()          {}
func (*PSymOp_MinusObjT) Is_POperator()          {}
func (*PSymOp_MinusObjT) Is_PReservedString()    {}
func (*PSymOp_MinusObjT) Is_PSignaturesOp()      {}
func (*PSymOp_MinusObjT) Is_PSym()               {}
func (*PSymOp_MinusObjT) Is_PSymbol()            {}
func (*PSymOp_MinusObjT) Is_PSymbolOp()          {}
func (*PSymOp_MinusObjT) Is_RReformatPad()       {}
func (*PSymOp_MinusObjT) ProductPrefix() string  { return "Minus" }
func (*PSymOp_MinusObjT) ProductElements() []any { return nil }

type AppendObjT struct {
	parser_parse_ast_keyword_tokBase
}

var AppendObj = newAppendObjT()

func newAppendObjT() *AppendObjT {
	return &AppendObjT{parser_parse_ast_keyword_tokBase{
		token:       "++",
		sigs:        parser_parse_ast_keyword_sigs(parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.MakeSeq(PCollectionOpObj.InfVar())), parser_parse_ast_keyword_entry(POpAppObj.PArgS(1), TypeHelper.MakeSeq(PCollectionOpObj.InfVar())), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.MakeSeq(PCollectionOpObj.InfVar())))),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*AppendObjT) Is_PBinaryOp()          {}
func (*AppendObjT) Is_PCollectionOp()      {}
func (*AppendObjT) Is_POperator()          {}
func (*AppendObjT) Is_PReservedString()    {}
func (*AppendObjT) Is_PSignaturesOp()      {}
func (*AppendObjT) Is_PSym()               {}
func (*AppendObjT) Is_PSymbol()            {}
func (*AppendObjT) Is_PSymbolOp()          {}
func (*AppendObjT) Is_RReformatPad()       {}
func (*AppendObjT) ProductPrefix() string  { return "Append" }
func (*AppendObjT) ProductElements() []any { return nil }

type NegT struct {
	parser_parse_ast_keyword_tokBase
}

var Neg = newNegT()

func newNegT() *NegT {
	return &NegT{parser_parse_ast_keyword_tokBase{
		token:       "-",
		sigs:        parser_parse_ast_keyword_sigs(parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Perm()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Perm())), parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Int()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Int()))),
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*NegT) Is_POperator()          {}
func (*NegT) Is_PReservedString()    {}
func (*NegT) Is_PSignaturesOp()      {}
func (*NegT) Is_PSym()               {}
func (*NegT) Is_PSymbol()            {}
func (*NegT) Is_PSymbolOp()          {}
func (*NegT) Is_PUnaryOp()           {}
func (*NegT) Is_RReformatPad()       {}
func (*NegT) ProductPrefix() string  { return "Neg" }
func (*NegT) ProductElements() []any { return nil }

type NotObjT struct {
	parser_parse_ast_keyword_tokBase
}

var NotObj = newNotObjT()

func newNotObjT() *NotObjT {
	return &NotObjT{parser_parse_ast_keyword_tokBase{
		token:       "!",
		sigs:        parser_parse_ast_keyword_sigs(parser_parse_ast_keyword_sub(parser_parse_ast_keyword_entry(POpAppObj.PArgS(0), TypeHelper.Bool()), parser_parse_ast_keyword_entry(POpAppObj.PResS(), TypeHelper.Bool()))),
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*NotObjT) Is_POperator()          {}
func (*NotObjT) Is_PReservedString()    {}
func (*NotObjT) Is_PSignaturesOp()      {}
func (*NotObjT) Is_PSym()               {}
func (*NotObjT) Is_PSymbol()            {}
func (*NotObjT) Is_PSymbolOp()          {}
func (*NotObjT) Is_PUnaryOp()           {}
func (*NotObjT) Is_RReformatPad()       {}
func (*NotObjT) ProductPrefix() string  { return "Not" }
func (*NotObjT) ProductElements() []any { return nil }

type AssignT struct {
	parser_parse_ast_keyword_tokBase
}

var Assign = newAssignT()

func newAssignT() *AssignT {
	return &AssignT{parser_parse_ast_keyword_tokBase{
		token:       ":=",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   true,
		rightGroup:  true,
		rightPad:    rt.Some[RNode](NewRLine()),
		requirePure: false,
	}}
}
func (*AssignT) Is_POperator()           {}
func (*AssignT) Is_PReservedString()     {}
func (*AssignT) Is_PSym()                {}
func (*AssignT) Is_PSymbol()             {}
func (*AssignT) Is_PSymbolOp()           {}
func (*AssignT) Is_RLeftSpace()          {}
func (*AssignT) Is_RReformatPad()        {}
func (*AssignT) Is_RRightNestGroupLine() {}
func (*AssignT) Is_RRightGroupLine() {}
func (*AssignT) ProductPrefix() string   { return "Assign" }
func (*AssignT) ProductElements() []any  { return nil }

type DotT struct {
	parser_parse_ast_keyword_tokBase
}

var Dot = newDotT()

func newDotT() *DotT {
	return &DotT{parser_parse_ast_keyword_tokBase{
		token:       ".",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*DotT) Is_POperator()          {}
func (*DotT) Is_PReservedString()    {}
func (*DotT) Is_PSym()               {}
func (*DotT) Is_PSymbol()            {}
func (*DotT) Is_PSymbolOp()          {}
func (*DotT) Is_RReformatPad()       {}
func (*DotT) ProductPrefix() string  { return "Dot" }
func (*DotT) ProductElements() []any { return nil }

type DotDotT struct {
	parser_parse_ast_keyword_tokBase
}

var DotDot = newDotDotT()

func newDotDotT() *DotDotT {
	return &DotDotT{parser_parse_ast_keyword_tokBase{
		token:       "..",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*DotDotT) Is_POperator()          {}
func (*DotDotT) Is_PReservedString()    {}
func (*DotDotT) Is_PSym()               {}
func (*DotDotT) Is_PSymbol()            {}
func (*DotDotT) Is_PSymbolOp()          {}
func (*DotDotT) Is_RReformatPad()       {}
func (*DotDotT) ProductPrefix() string  { return "DotDot" }
func (*DotDotT) ProductElements() []any { return nil }

type CommaObjT struct {
	parser_parse_ast_keyword_tokBase
}

var CommaObj = newCommaObjT()

func newCommaObjT() *CommaObjT {
	return &CommaObjT{parser_parse_ast_keyword_tokBase{
		token:       ",",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*CommaObjT) Is_POperator()          {}
func (*CommaObjT) Is_PReservedString()    {}
func (*CommaObjT) Is_PSym()               {}
func (*CommaObjT) Is_PSymbol()            {}
func (*CommaObjT) Is_PSymbolOp()          {}
func (*CommaObjT) Is_RReformatPad()       {}
func (*CommaObjT) Is_RRightSpace()        {}
func (*CommaObjT) ProductPrefix() string  { return "Comma" }
func (*CommaObjT) ProductElements() []any { return nil }

type RParenObjT struct {
	parser_parse_ast_keyword_tokBase
}

var RParenObj = newRParenObjT()

func newRParenObjT() *RParenObjT {
	return &RParenObjT{parser_parse_ast_keyword_tokBase{
		token:       ")",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RParenObjT) Is_POperator()          {}
func (*RParenObjT) Is_PReservedString()    {}
func (*RParenObjT) Is_PSym()               {}
func (*RParenObjT) Is_PSymbol()            {}
func (*RParenObjT) Is_PSymbolOp()          {}
func (*RParenObjT) Is_RReformatPad()       {}
func (*RParenObjT) ProductPrefix() string  { return "RParen" }
func (*RParenObjT) ProductElements() []any { return nil }

type LBracketObjT struct {
	parser_parse_ast_keyword_tokBase
}

var LBracketObj = newLBracketObjT()

func newLBracketObjT() *LBracketObjT {
	return &LBracketObjT{parser_parse_ast_keyword_tokBase{
		token:       "[",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*LBracketObjT) Is_POperator()          {}
func (*LBracketObjT) Is_PReservedString()    {}
func (*LBracketObjT) Is_PSym()               {}
func (*LBracketObjT) Is_PSymbol()            {}
func (*LBracketObjT) Is_PSymbolOp()          {}
func (*LBracketObjT) Is_RReformatPad()       {}
func (*LBracketObjT) ProductPrefix() string  { return "LBracket" }
func (*LBracketObjT) ProductElements() []any { return nil }

type RBracketObjT struct {
	parser_parse_ast_keyword_tokBase
}

var RBracketObj = newRBracketObjT()

func newRBracketObjT() *RBracketObjT {
	return &RBracketObjT{parser_parse_ast_keyword_tokBase{
		token:       "]",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RBracketObjT) Is_POperator()          {}
func (*RBracketObjT) Is_PReservedString()    {}
func (*RBracketObjT) Is_PSym()               {}
func (*RBracketObjT) Is_PSymbol()            {}
func (*RBracketObjT) Is_PSymbolOp()          {}
func (*RBracketObjT) Is_RReformatPad()       {}
func (*RBracketObjT) ProductPrefix() string  { return "RBracket" }
func (*RBracketObjT) ProductElements() []any { return nil }

type QuestionT struct {
	parser_parse_ast_keyword_tokBase
}

var Question = newQuestionT()

func newQuestionT() *QuestionT {
	return &QuestionT{parser_parse_ast_keyword_tokBase{
		token:       "?",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   true,
		rightGroup:  true,
		rightPad:    rt.Some[RNode](NewRLine()),
		requirePure: false,
	}}
}
func (*QuestionT) Is_POperator()           {}
func (*QuestionT) Is_PReservedString()     {}
func (*QuestionT) Is_PSym()                {}
func (*QuestionT) Is_PSymbol()             {}
func (*QuestionT) Is_PSymbolOp()           {}
func (*QuestionT) Is_RLeftSpace()          {}
func (*QuestionT) Is_RReformatPad()        {}
func (*QuestionT) Is_RRightNestGroupLine() {}
func (*QuestionT) Is_RRightGroupLine() {}
func (*QuestionT) ProductPrefix() string   { return "Question" }
func (*QuestionT) ProductElements() []any  { return nil }

type ColonObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ColonObj = newColonObjT()

func newColonObjT() *ColonObjT {
	return &ColonObjT{parser_parse_ast_keyword_tokBase{
		token:       ":",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   false,
		rightGroup:  true,
		rightPad:    rt.Some[RNode](NewRLine()),
		requirePure: false,
	}}
}
func (*ColonObjT) Is_POperator()          {}
func (*ColonObjT) Is_PReservedString()    {}
func (*ColonObjT) Is_PSym()               {}
func (*ColonObjT) Is_PSymbol()            {}
func (*ColonObjT) Is_PSymbolOp()          {}
func (*ColonObjT) Is_RLeftSpace()         {}
func (*ColonObjT) Is_RReformatPad()       {}
func (*ColonObjT) Is_RRightGroupLine()    {}
func (*ColonObjT) ProductPrefix() string  { return "Colon" }
func (*ColonObjT) ProductElements() []any { return nil }

type OrObjT struct {
	parser_parse_ast_keyword_tokBase
}

var OrObj = newOrObjT()

func newOrObjT() *OrObjT {
	return &OrObjT{parser_parse_ast_keyword_tokBase{
		token:       "|",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*OrObjT) Is_POperator()          {}
func (*OrObjT) Is_PReservedString()    {}
func (*OrObjT) Is_PSym()               {}
func (*OrObjT) Is_PSymbol()            {}
func (*OrObjT) Is_PSymbolOp()          {}
func (*OrObjT) Is_RReformatPad()       {}
func (*OrObjT) ProductPrefix() string  { return "Or" }
func (*OrObjT) ProductElements() []any { return nil }

type InT struct {
	parser_parse_ast_keyword_tokBase
}

var In = newInT()

func newInT() *InT {
	return &InT{parser_parse_ast_keyword_tokBase{
		token:       "in",
		sigs:        parser_parse_ast_keyword_inOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   true,
		rightGroup:  true,
		rightPad:    rt.Some[RNode](NewRLine()),
		requirePure: false,
	}}
}
func (*InT) Is_PBinaryOp()           {}
func (*InT) Is_PCollectionOp()       {}
func (*InT) Is_PInOp()               {}
func (*InT) Is_PKwOp()               {}
func (*InT) Is_POperator()           {}
func (*InT) Is_PReservedString()     {}
func (*InT) Is_PSignaturesOp()       {}
func (*InT) Is_RReformatPad()        {}
func (*InT) Is_RRightNestGroupLine() {}
func (*InT) Is_PKeyword() {}
func (*InT) Is_POperatorKeyword() {}
func (*InT) Is_RRightGroupLine() {}
func (*InT) ProductPrefix() string   { return "In" }
func (*InT) ProductElements() []any  { return nil }

type UnionT struct {
	parser_parse_ast_keyword_tokBase
}

var Union = newUnionT()

func newUnionT() *UnionT {
	return &UnionT{parser_parse_ast_keyword_tokBase{
		token:       "union",
		sigs:        parser_parse_ast_keyword_setToSetOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*UnionT) Is_PBinaryOp()          {}
func (*UnionT) Is_PCollectionOp()      {}
func (*UnionT) Is_PKwOp()              {}
func (*UnionT) Is_POperator()          {}
func (*UnionT) Is_PReservedString()    {}
func (*UnionT) Is_PSetToSetOp()        {}
func (*UnionT) Is_PSignaturesOp()      {}
func (*UnionT) Is_RReformatPad()       {}
func (*UnionT) Is_PKeyword() {}
func (*UnionT) Is_POperatorKeyword() {}
func (*UnionT) ProductPrefix() string  { return "Union" }
func (*UnionT) ProductElements() []any { return nil }

type IntersectionT struct {
	parser_parse_ast_keyword_tokBase
}

var Intersection = newIntersectionT()

func newIntersectionT() *IntersectionT {
	return &IntersectionT{parser_parse_ast_keyword_tokBase{
		token:       "intersection",
		sigs:        parser_parse_ast_keyword_setToSetOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*IntersectionT) Is_PBinaryOp()          {}
func (*IntersectionT) Is_PCollectionOp()      {}
func (*IntersectionT) Is_PKwOp()              {}
func (*IntersectionT) Is_POperator()          {}
func (*IntersectionT) Is_PReservedString()    {}
func (*IntersectionT) Is_PSetToSetOp()        {}
func (*IntersectionT) Is_PSignaturesOp()      {}
func (*IntersectionT) Is_RReformatPad()       {}
func (*IntersectionT) Is_PKeyword() {}
func (*IntersectionT) Is_POperatorKeyword() {}
func (*IntersectionT) ProductPrefix() string  { return "Intersection" }
func (*IntersectionT) ProductElements() []any { return nil }

type SetminusT struct {
	parser_parse_ast_keyword_tokBase
}

var Setminus = newSetminusT()

func newSetminusT() *SetminusT {
	return &SetminusT{parser_parse_ast_keyword_tokBase{
		token:       "setminus",
		sigs:        parser_parse_ast_keyword_setToSetOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*SetminusT) Is_PBinaryOp()          {}
func (*SetminusT) Is_PCollectionOp()      {}
func (*SetminusT) Is_PKwOp()              {}
func (*SetminusT) Is_POperator()          {}
func (*SetminusT) Is_PReservedString()    {}
func (*SetminusT) Is_PSetToSetOp()        {}
func (*SetminusT) Is_PSignaturesOp()      {}
func (*SetminusT) Is_RReformatPad()       {}
func (*SetminusT) Is_PKeyword() {}
func (*SetminusT) Is_POperatorKeyword() {}
func (*SetminusT) ProductPrefix() string  { return "Setminus" }
func (*SetminusT) ProductElements() []any { return nil }

type SubsetT struct {
	parser_parse_ast_keyword_tokBase
}

var Subset = newSubsetT()

func newSubsetT() *SubsetT {
	return &SubsetT{parser_parse_ast_keyword_tokBase{
		token:       "subset",
		sigs:        parser_parse_ast_keyword_subsetOpSignatures(),
		leftPad:     rt.Some[RNode](NewRLine()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*SubsetT) Is_PBinaryOp()          {}
func (*SubsetT) Is_PCollectionOp()      {}
func (*SubsetT) Is_PKwOp()              {}
func (*SubsetT) Is_POperator()          {}
func (*SubsetT) Is_PReservedString()    {}
func (*SubsetT) Is_PSignaturesOp()      {}
func (*SubsetT) Is_PSubsetOp()          {}
func (*SubsetT) Is_RReformatPad()       {}
func (*SubsetT) Is_PKeyword() {}
func (*SubsetT) Is_POperatorKeyword() {}
func (*SubsetT) ProductPrefix() string  { return "Subset" }
func (*SubsetT) ProductElements() []any { return nil }

type UnfoldingObjT struct {
	parser_parse_ast_keyword_tokBase
}

var UnfoldingObj = newUnfoldingObjT()

func newUnfoldingObjT() *UnfoldingObjT {
	return &UnfoldingObjT{parser_parse_ast_keyword_tokBase{
		token:       "unfolding",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*UnfoldingObjT) Is_PKeywordAtom()       {}
func (*UnfoldingObjT) Is_PKwOp()              {}
func (*UnfoldingObjT) Is_RRightSpace()        {}
func (*UnfoldingObjT) Is_PKeyword() {}
func (*UnfoldingObjT) Is_POperator() {}
func (*UnfoldingObjT) Is_POperatorKeyword() {}
func (*UnfoldingObjT) Is_PReservedString() {}
func (*UnfoldingObjT) ProductPrefix() string  { return "Unfolding" }
func (*UnfoldingObjT) ProductElements() []any { return nil }

type ApplyingObjT struct {
	parser_parse_ast_keyword_tokBase
}

var ApplyingObj = newApplyingObjT()

func newApplyingObjT() *ApplyingObjT {
	return &ApplyingObjT{parser_parse_ast_keyword_tokBase{
		token:       "applying",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*ApplyingObjT) Is_PKeywordAtom()       {}
func (*ApplyingObjT) Is_PKwOp()              {}
func (*ApplyingObjT) Is_RRightSpace()        {}
func (*ApplyingObjT) Is_PKeyword() {}
func (*ApplyingObjT) Is_POperator() {}
func (*ApplyingObjT) Is_POperatorKeyword() {}
func (*ApplyingObjT) Is_PReservedString() {}
func (*ApplyingObjT) ProductPrefix() string  { return "Applying" }
func (*ApplyingObjT) ProductElements() []any { return nil }

type AssertingObjT struct {
	parser_parse_ast_keyword_tokBase
}

var AssertingObj = newAssertingObjT()

func newAssertingObjT() *AssertingObjT {
	return &AssertingObjT{parser_parse_ast_keyword_tokBase{
		token:       "asserting",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*AssertingObjT) Is_PKeywordAtom()       {}
func (*AssertingObjT) Is_PKwOp()              {}
func (*AssertingObjT) Is_RRightSpace()        {}
func (*AssertingObjT) Is_PKeyword() {}
func (*AssertingObjT) Is_POperator() {}
func (*AssertingObjT) Is_POperatorKeyword() {}
func (*AssertingObjT) Is_PReservedString() {}
func (*AssertingObjT) ProductPrefix() string  { return "Asserting" }
func (*AssertingObjT) ProductElements() []any { return nil }

type LetObjT struct {
	parser_parse_ast_keyword_tokBase
}

var LetObj = newLetObjT()

func newLetObjT() *LetObjT {
	return &LetObjT{parser_parse_ast_keyword_tokBase{
		token:       "let",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*LetObjT) Is_PKeywordAtom()       {}
func (*LetObjT) Is_PKwOp()              {}
func (*LetObjT) Is_RRightSpace()        {}
func (*LetObjT) Is_PKeyword() {}
func (*LetObjT) Is_POperator() {}
func (*LetObjT) Is_POperatorKeyword() {}
func (*LetObjT) Is_PReservedString() {}
func (*LetObjT) ProductPrefix() string  { return "Let" }
func (*LetObjT) ProductElements() []any { return nil }

type PKwOp_PermObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PKwOp_PermObj = newPKwOp_PermObjT()

func newPKwOp_PermObjT() *PKwOp_PermObjT {
	return &PKwOp_PermObjT{parser_parse_ast_keyword_tokBase{
		token:       "perm",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PKwOp_PermObjT) Is_PKeywordAtom()       {}
func (*PKwOp_PermObjT) Is_PKwOp()              {}
func (*PKwOp_PermObjT) Is_PKeyword() {}
func (*PKwOp_PermObjT) Is_POperator() {}
func (*PKwOp_PermObjT) Is_POperatorKeyword() {}
func (*PKwOp_PermObjT) Is_PReservedString() {}
func (*PKwOp_PermObjT) ProductPrefix() string  { return "Perm" }
func (*PKwOp_PermObjT) ProductElements() []any { return nil }

type AccT struct {
	parser_parse_ast_keyword_tokBase
}

var Acc = newAccT()

func newAccT() *AccT {
	return &AccT{parser_parse_ast_keyword_tokBase{
		token:       "acc",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*AccT) Is_PKeywordAtom()       {}
func (*AccT) Is_PKwOp()              {}
func (*AccT) Is_PKeyword() {}
func (*AccT) Is_POperator() {}
func (*AccT) Is_POperatorKeyword() {}
func (*AccT) Is_PReservedString() {}
func (*AccT) ProductPrefix() string  { return "Acc" }
func (*AccT) ProductElements() []any { return nil }

type OldObjT struct {
	parser_parse_ast_keyword_tokBase
}

var OldObj = newOldObjT()

func newOldObjT() *OldObjT {
	return &OldObjT{parser_parse_ast_keyword_tokBase{
		token:       "old",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*OldObjT) Is_PKeywordAtom()       {}
func (*OldObjT) Is_PKwOp()              {}
func (*OldObjT) Is_PKeyword() {}
func (*OldObjT) Is_POperator() {}
func (*OldObjT) Is_POperatorKeyword() {}
func (*OldObjT) Is_PReservedString() {}
func (*OldObjT) ProductPrefix() string  { return "Old" }
func (*OldObjT) ProductElements() []any { return nil }

type PKwOp_DomainObjT struct {
	parser_parse_ast_keyword_tokBase
}

var PKwOp_DomainObj = newPKwOp_DomainObjT()

func newPKwOp_DomainObjT() *PKwOp_DomainObjT {
	return &PKwOp_DomainObjT{parser_parse_ast_keyword_tokBase{
		token:       "domain",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PKwOp_DomainObjT) Is_PKeywordAtom()       {}
func (*PKwOp_DomainObjT) Is_PKwOp()              {}
func (*PKwOp_DomainObjT) Is_PKeyword() {}
func (*PKwOp_DomainObjT) Is_POperator() {}
func (*PKwOp_DomainObjT) Is_POperatorKeyword() {}
func (*PKwOp_DomainObjT) Is_PReservedString() {}
func (*PKwOp_DomainObjT) ProductPrefix() string  { return "Domain" }
func (*PKwOp_DomainObjT) ProductElements() []any { return nil }

type RangeT struct {
	parser_parse_ast_keyword_tokBase
}

var Range = newRangeT()

func newRangeT() *RangeT {
	return &RangeT{parser_parse_ast_keyword_tokBase{
		token:       "range",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*RangeT) Is_PKeywordAtom()       {}
func (*RangeT) Is_PKwOp()              {}
func (*RangeT) Is_PKeyword() {}
func (*RangeT) Is_POperator() {}
func (*RangeT) Is_POperatorKeyword() {}
func (*RangeT) Is_PReservedString() {}
func (*RangeT) ProductPrefix() string  { return "Range" }
func (*RangeT) ProductElements() []any { return nil }

type SeqObjT struct {
	parser_parse_ast_keyword_tokBase
}

var SeqObj = newSeqObjT()

func newSeqObjT() *SeqObjT {
	return &SeqObjT{parser_parse_ast_keyword_tokBase{
		token:       "Seq",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*SeqObjT) Is_PKeywordAtom()       {}
func (*SeqObjT) Is_PKwOp()              {}
func (*SeqObjT) Is_PKeyword() {}
func (*SeqObjT) Is_POperator() {}
func (*SeqObjT) Is_POperatorKeyword() {}
func (*SeqObjT) Is_PReservedString() {}
func (*SeqObjT) ProductPrefix() string  { return "Seq" }
func (*SeqObjT) ProductElements() []any { return nil }

type SetObjT struct {
	parser_parse_ast_keyword_tokBase
}

var SetObj = newSetObjT()

func newSetObjT() *SetObjT {
	return &SetObjT{parser_parse_ast_keyword_tokBase{
		token:       "Set",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*SetObjT) Is_PKeywordAtom()       {}
func (*SetObjT) Is_PKwOp()              {}
func (*SetObjT) Is_PKeyword() {}
func (*SetObjT) Is_POperator() {}
func (*SetObjT) Is_POperatorKeyword() {}
func (*SetObjT) Is_PReservedString() {}
func (*SetObjT) ProductPrefix() string  { return "Set" }
func (*SetObjT) ProductElements() []any { return nil }

type MultisetObjT struct {
	parser_parse_ast_keyword_tokBase
}

var MultisetObj = newMultisetObjT()

func newMultisetObjT() *MultisetObjT {
	return &MultisetObjT{parser_parse_ast_keyword_tokBase{
		token:       "Multiset",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*MultisetObjT) Is_PKeywordAtom()       {}
func (*MultisetObjT) Is_PKwOp()              {}
func (*MultisetObjT) Is_PKeyword() {}
func (*MultisetObjT) Is_POperator() {}
func (*MultisetObjT) Is_POperatorKeyword() {}
func (*MultisetObjT) Is_PReservedString() {}
func (*MultisetObjT) ProductPrefix() string  { return "Multiset" }
func (*MultisetObjT) ProductElements() []any { return nil }

type MapObjT struct {
	parser_parse_ast_keyword_tokBase
}

var MapObj = newMapObjT()

func newMapObjT() *MapObjT {
	return &MapObjT{parser_parse_ast_keyword_tokBase{
		token:       "Map",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*MapObjT) Is_PKeywordAtom()       {}
func (*MapObjT) Is_PKwOp()              {}
func (*MapObjT) Is_PKeyword() {}
func (*MapObjT) Is_POperator() {}
func (*MapObjT) Is_POperatorKeyword() {}
func (*MapObjT) Is_PReservedString() {}
func (*MapObjT) ProductPrefix() string  { return "Map" }
func (*MapObjT) ProductElements() []any { return nil }
