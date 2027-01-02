// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/parser/ReformatPrettyPrinter.scala

/**
 * The idea behind how the reformatter works is as follows:
 *
 * Firstly, it's based on the parse AST (PProgram) and not the Viper AST (Program), which actually already has
 * a pretty printing functionality. But it's not suitable for actual reformatting for a couple of reasons:
 * At the point where we generate the AST, it's already processed in a way that makes it unsuitable for formatting.
 * For examples, macros will be expanded, imports will be inlined, and most importantly, information about whitespaces
 * and comments is completely discarded, and so on. Because of this, using the parse AST as a basis for the formatter
 * is just more sensible.
 *
 * The steps are as follows:
 * - We first build the parse AST for a specific Viper file.
 * - Then, we iterate over each node in the tree and turn it into a list of RNodes. A RNode is very similar
 *   to the primitives provided by `PrettyPrintPrimitives`, the reason we don't convert directly into a pretty
 *   print tree is that we need to perform some preprocessing on whitespaces, which is just much easier to do
 *   if we store everything in an intermediate representation.
 * - Whenever we hit a leaf node, we get all comments and whitespaces that appear from the last position
 *   we stored up to that leaf node, and print them. This is necessary to preserve comments and certain kinds of
 *   newlines, which is important when reformatting a file.
 * - Once we have our finalized list of RNodes, we convert them into a pretty print tree and print that tree,
 *   similarly to how it's done for the pretty printer for the Viper AST.
 */

package silver

import (
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/rt"
)

// RNode is a reformattable node (trait RNode).
type RNode interface {
	IsNil() bool
}

// RCommentFragment is the trait RCommentFragment.
type RCommentFragment interface {
	Is_RCommentFragment()
}

// RWhitespace is the trait RWhitespace extends RNode with RCommentFragment.
type RWhitespace interface {
	RNode
	RCommentFragment
	Is_RWhitespace()
}

// RNodeObjT is the object RNode.
type RNodeObjT struct{ _ byte }

var RNodeObj = &RNodeObjT{}

// Rn is def rn(): Seq[RNode] = Seq().
func (*RNodeObjT) Rn() []RNode { return []RNode{} }

// Rne is def rne(l: Seq[RNode]): Seq[RNode] = Seq(RNest(l)).
func (*RNodeObjT) Rne(l []RNode) []RNode { return []RNode{NewRNest(l)} }

// Rg is def rg(l: Seq[RNode]): Seq[RNode] = Seq(RGroup(l)).
func (*RNodeObjT) Rg(l []RNode) []RNode { return []RNode{NewRGroup(l)} }

// Rt is def rt(text: String): Seq[RNode] = Seq(RText(text)).
func (*RNodeObjT) Rt(text string) []RNode { return []RNode{NewRText(text)} }

// Rs is def rs(): Seq[RNode] = Seq(RSpace()).
func (*RNodeObjT) Rs() []RNode { return []RNode{NewRSpace()} }

// Rl is def rl(): Seq[RNode] = Seq(RLine()).
func (*RNodeObjT) Rl() []RNode { return []RNode{NewRLine()} }

// Rlb is def rlb(): Seq[RNode] = Seq(RLineBreak()).
func (*RNodeObjT) Rlb() []RNode { return []RNode{NewRLineBreak()} }

// RText is the case class RText(text: String) extends RNode.
type RText struct {
	text string
}

func NewRText(text string) *RText { return &RText{text: text} }

func (*RText) ProductPrefix() string    { return "RText" }
func (x *RText) ProductElements() []any { return []any{x.text} }

// IsNil is override def isNil: Boolean = text.isEmpty.
func (x *RText) IsNil() bool { return len(x.text) == 0 }

func (x *RText) Text() string { return x.text }

// RTrivia is the case class RTrivia(l: Seq[RCommentFragment]) extends RNode.
type RTrivia struct {
	l []RCommentFragment
}

func NewRTrivia(l []RCommentFragment) *RTrivia { return &RTrivia{l: l} }

func (*RTrivia) ProductPrefix() string    { return "RTrivia" }
func (x *RTrivia) ProductElements() []any { return []any{x.l} }

// IsNil is override def isNil: Boolean = l.isEmpty.
func (x *RTrivia) IsNil() bool           { return len(x.l) == 0 }
func (x *RTrivia) L() []RCommentFragment { return x.l }

// HasComment is def hasComment(): Boolean = l.exists(_ match { case RComment(_) => true; case _ => false }).
func (x *RTrivia) HasComment() bool {
	for _, t := range x.l {
		if _, ok := t.(*RComment); ok {
			return true
		}
	}
	return false
}

// TrimmedLw is def trimmedLw(): RTrivia = l.headOption match
// { case Some(_: RWhitespace) => RTrivia(l.tail); case _ => this }.
func (x *RTrivia) TrimmedLw() *RTrivia {
	if len(x.l) > 0 {
		if _, ok := x.l[0].(RWhitespace); ok {
			return NewRTrivia(x.l[1:])
		}
	}
	return x
}

// ReplacedLw is def replacedLw(r: RWhitespace): RTrivia = l.headOption match
// { case Some(_: RWhitespace) => RTrivia(r +: l.tail); case _ => this }.
func (x *RTrivia) ReplacedLw(r RWhitespace) *RTrivia {
	if len(x.l) > 0 {
		if _, ok := x.l[0].(RWhitespace); ok {
			return NewRTrivia(rt.Prepend[RCommentFragment](r, x.l[1:]))
		}
	}
	return x
}

// RComment is the case class RComment(comment: PComment) extends RCommentFragment.
type RComment struct {
	comment *PComment
}

func NewRComment(comment *PComment) *RComment { return &RComment{comment: comment} }

func (*RComment) Is_RCommentFragment()     {}
func (*RComment) ProductPrefix() string    { return "RComment" }
func (x *RComment) ProductElements() []any { return []any{x.comment} }
func (x *RComment) Comment() *PComment     { return x.comment }

// RNest is the case class RNest(l: Seq[RNode]) extends RNode.
type RNest struct {
	l []RNode
}

func NewRNest(l []RNode) *RNest { return &RNest{l: l} }

func (*RNest) ProductPrefix() string    { return "RNest" }
func (x *RNest) ProductElements() []any { return []any{x.l} }

// IsNil is override def isNil: Boolean = l.forall(_.isNil).
func (x *RNest) IsNil() bool {
	for _, n := range x.l {
		if !n.IsNil() {
			return false
		}
	}
	return true
}

func (x *RNest) L() []RNode { return x.l }

// RGroup is the case class RGroup(l: Seq[RNode]) extends RNode.
type RGroup struct {
	l []RNode
}

func NewRGroup(l []RNode) *RGroup { return &RGroup{l: l} }

func (*RGroup) ProductPrefix() string    { return "RGroup" }
func (x *RGroup) ProductElements() []any { return []any{x.l} }

// IsNil is override def isNil: Boolean = l.forall(_.isNil).
func (x *RGroup) IsNil() bool {
	for _, n := range x.l {
		if !n.IsNil() {
			return false
		}
	}
	return true
}

func (x *RGroup) L() []RNode { return x.l }

// RSpace is the case class RSpace() extends RWhitespace with RCommentFragment.
type RSpace struct{ _ byte }

var rSpaceValue = &RSpace{}

func NewRSpace() *RSpace { return rSpaceValue }

func (*RSpace) ProductPrefix() string  { return "RSpace" }
func (*RSpace) ProductElements() []any { return nil }
func (*RSpace) IsNil() bool            { return false }
func (*RSpace) Is_RWhitespace()        {}
func (*RSpace) Is_RCommentFragment()   {}

// RLine is the case class RLine() extends RWhitespace.
type RLine struct{ _ byte }

var rLineValue = &RLine{}

func NewRLine() *RLine { return rLineValue }

func (*RLine) ProductPrefix() string  { return "RLine" }
func (*RLine) ProductElements() []any { return nil }
func (*RLine) IsNil() bool            { return false }
func (*RLine) Is_RWhitespace()        {}
func (*RLine) Is_RCommentFragment()   {} // RWhitespace extends RCommentFragment upstream

// RLineBreak is the case class RLineBreak() extends RWhitespace with RCommentFragment.
type RLineBreak struct{ _ byte }

var rLineBreakValue = &RLineBreak{}

func NewRLineBreak() *RLineBreak { return rLineBreakValue }

func (*RLineBreak) ProductPrefix() string  { return "RLineBreak" }
func (*RLineBreak) ProductElements() []any { return nil }
func (*RLineBreak) IsNil() bool            { return false }
func (*RLineBreak) Is_RWhitespace()        {}
func (*RLineBreak) Is_RCommentFragment()   {}

// RDLineBreak is the case class RDLineBreak() extends RWhitespace with RCommentFragment.
type RDLineBreak struct{ _ byte }

var rDLineBreakValue = &RDLineBreak{}

func NewRDLineBreak() *RDLineBreak { return rDLineBreakValue }

func (*RDLineBreak) ProductPrefix() string  { return "RDLineBreak" }
func (*RDLineBreak) ProductElements() []any { return nil }
func (*RDLineBreak) IsNil() bool            { return false }
func (*RDLineBreak) Is_RWhitespace()        {}
func (*RDLineBreak) Is_RCommentFragment()   {}

// RReformatPad is the trait RReformatPad.
type RReformatPad interface {
	LeftPad() rt.Option[RNode]
	RightNest() bool
	RightGroup() bool
	RightPad() rt.Option[RNode]
}

// RReformatPad_LeftPad is the default `def leftPad: Option[RNode] = None` of the trait RReformatPad.
func RReformatPad_LeftPad() rt.Option[RNode] { return rt.None[RNode]() }

// RReformatPad_RightNest is the default `def rightNest: Boolean = false` of the trait RReformatPad.
func RReformatPad_RightNest() bool { return false }

// RReformatPad_RightGroup is the default `def rightGroup: Boolean = false` of the trait RReformatPad.
func RReformatPad_RightGroup() bool { return false }

// RReformatPad_RightPad is the default `def rightPad: Option[RNode] = None` of the trait RReformatPad.
func RReformatPad_RightPad() rt.Option[RNode] { return rt.None[RNode]() }

// RLeftSpace is the trait RLeftSpace extends RReformatPad { override def leftPad: Option[RNode] = Some(RSpace()) }.
type RLeftSpace interface {
	RReformatPad
	Is_RLeftSpace()
}

// RLeftSpace_LeftPad is the `leftPad` of the mixin RLeftSpace.
func RLeftSpace_LeftPad() rt.Option[RNode] { return rt.Some[RNode](NewRSpace()) }

// RRightSpace is the trait RRightSpace extends RReformatPad { override def rightPad: Option[RNode] = Some(RSpace()) }.
type RRightSpace interface {
	RReformatPad
	Is_RRightSpace()
}

// RRightSpace_RightPad is the `rightPad` of the mixin RRightSpace.
func RRightSpace_RightPad() rt.Option[RNode] { return rt.Some[RNode](NewRSpace()) }

// RRightGroupLine is the trait RRightGroupLine extends RReformatPad.
type RRightGroupLine interface {
	RReformatPad
	Is_RRightGroupLine()
}

// RRightGroupLine_RightGroup is the `override def rightGroup: Boolean = true` of the mixin RRightGroupLine.
func RRightGroupLine_RightGroup() bool { return true }

// RRightGroupLine_RightPad is the `override def rightPad: Option[RNode] = Some(RLine())` of the mixin RRightGroupLine.
func RRightGroupLine_RightPad() rt.Option[RNode] { return rt.Some[RNode](NewRLine()) }

// RRightNestGroupLine is the trait RRightNestGroupLine extends RRightGroupLine { override def rightNest: Boolean = true }.
type RRightNestGroupLine interface {
	RRightGroupLine
	Is_RRightNestGroupLine()
}

// RRightNestGroupLine_RightNest is the `override def rightNest: Boolean = true` of the mixin RRightNestGroupLine.
func RRightNestGroupLine_RightNest() bool { return true }

// RReformatPadObjT is the object RReformatPad.
type RReformatPadObjT struct{ _ byte }

var RReformatPadObj = &RReformatPadObjT{}

// Get is def get(n: PNode): Option[RReformatPad] = n match { case n: RReformatPad => Some(n); case _ => None }.
func (*RReformatPadObjT) Get(n PNode) rt.Option[RReformatPad] {
	if p, ok := n.(RReformatPad); ok {
		return rt.Some[RReformatPad](p)
	}
	return rt.None[RReformatPad]()
}

// LeftPad is def leftPad(n: PNode): Option[RNode] = get(n).flatMap(_.leftPad).
func (o *RReformatPadObjT) LeftPad(n PNode) rt.Option[RNode] {
	return o.Get(n).FlatMap(func(p RReformatPad) rt.Option[RNode] { return p.LeftPad() })
}

// RightNest is def rightNest(n: PNode): Boolean = get(n).exists(_.rightNest).
func (o *RReformatPadObjT) RightNest(n PNode) bool {
	return o.Get(n).Map(func(p RReformatPad) bool { return p.RightNest() }).GetOrElse(func() bool { return false })
}

// RightGroup is def rightGroup(n: PNode): Boolean = get(n).exists(_.rightGroup).
func (o *RReformatPadObjT) RightGroup(n PNode) bool {
	return o.Get(n).Map(func(p RReformatPad) bool { return p.RightGroup() }).GetOrElse(func() bool { return false })
}

// RightPad is def rightPad(n: PNode): Option[RNode] = get(n).flatMap(_.rightPad).
func (o *RReformatPadObjT) RightPad(n PNode) rt.Option[RNode] {
	return o.Get(n).FlatMap(func(p RReformatPad) rt.Option[RNode] { return p.RightPad() })
}

// REndLineBreak is the trait REndLineBreak { def endLinebreak: Boolean = true }.
type REndLineBreak interface {
	EndLinebreak() bool
}

// REndLineBreak_EndLinebreak is the default `def endLinebreak: Boolean = true` of the trait REndLineBreak.
func REndLineBreak_EndLinebreak() bool { return true }

// REndLineBreakObjT is the object REndLineBreak.
type REndLineBreakObjT struct{ _ byte }

var REndLineBreakObj = &REndLineBreakObjT{}

// EndLinebreak is def endLinebreak(n: PNode): Boolean = n match
// { case n: REndLineBreak => n.endLinebreak; case _ => false }.
func (*REndLineBreakObjT) EndLinebreak(n PNode) bool {
	if e, ok := n.(REndLineBreak); ok {
		return e.EndLinebreak()
	}
	return false
}

// ReformatPrettyPrinterBase is the sealed trait ReformatPrettyPrinterBase extends FastPrettyPrinterBase.
type ReformatPrettyPrinterBase interface {
	FastPrettyPrinterBase
	Is_ReformatPrettyPrinterBase()
}

// ReformatPrettyPrinterBaseBase holds the behaviour of the trait ReformatPrettyPrinterBase.
type ReformatPrettyPrinterBaseBase struct {
	FastPrettyPrinterBaseBase
}

func (*ReformatPrettyPrinterBaseBase) Is_ReformatPrettyPrinterBase() {}

// DefaultIndent is override val defaultIndent = 4.
func (*ReformatPrettyPrinterBaseBase) DefaultIndent() int { return 4 }

// DefaultWidth is override val defaultWidth = 75.
func (*ReformatPrettyPrinterBaseBase) DefaultWidth() int { return 75 }

// ReformatterContext is the case class ReformatterContext(val program: String, val offsets: Option[Seq[Int]]).
type ReformatterContext struct {
	program       string
	offsets       rt.Option[[]int]
	programChars  []rune // program as characters: positions and offsets count characters, not bytes
	// Store the last position we have processed, so we don't include certain trivia
	// twice.
	currentOffset int
}

func NewReformatterContext(program string, offsets rt.Option[[]int]) *ReformatterContext {
	return &ReformatterContext{program: program, offsets: offsets, programChars: []rune(program), currentOffset: 0}
}

func (*ReformatterContext) ProductPrefix() string    { return "ReformatterContext" }
func (c *ReformatterContext) ProductElements() []any { return []any{c.program, c.offsets} }

func (c *ReformatterContext) Program() string           { return c.program }
func (c *ReformatterContext) Offsets() rt.Option[[]int] { return c.offsets }

// CurrentOffset is var currentOffset: Int = 0.
func (c *ReformatterContext) CurrentOffset() int { return c.currentOffset }

// SetCurrentOffset is the setter of var currentOffset.
func (c *ReformatterContext) SetCurrentOffset(v int) { c.currentOffset = v }

// GetByteOffset is def getByteOffset(p: HasLineColumn): Int = { val row = offsets.get(p.line - 1); row + p.column - 1 }.
func (c *ReformatterContext) GetByteOffset(p HasLineColumn) int {
	row := c.offsets.Get()[p.Line()-1]
	return row + p.Column() - 1
}

// GetTrivia gets all trivia for a node position. The first position
// is the start position of the node (i.e. the end position when getting
// the trivia) and the second position is the end position of the node (i.e.
// the value `currentOffset` should be updated to).
func (c *ReformatterContext) GetTrivia(pos rt.Tuple2[Position, Position]) rt.Option[*RTrivia] {
	p, q, offsets := pos.F1, pos.F2, c.offsets
	hp, pok := p.(HasLineColumn)
	hq, qok := q.(HasLineColumn)
	// case (p: HasLineColumn, q: HasLineColumn, Some(_)) =>
	if pok && qok && offsets.IsDefined() {
		pOffset := c.GetByteOffset(hp)
		qOffset := c.GetByteOffset(hq)
		return c.GetTriviaByByteOffset(pOffset, qOffset)
	}
	// case _ => None
	return rt.None[*RTrivia]()
}

// GetTriviaByByteOffset is def getTriviaByByteOffset(end: Int, updateOffset: Int): Option[RTrivia].
func (c *ReformatterContext) GetTriviaByByteOffset(end int, updateOffset int) rt.Option[*RTrivia] {
	if c.currentOffset > end {
		// } else { None }
		return rt.None[*RTrivia]()
	}
	str := string(c.programChars[c.currentOffset:end])
	c.currentOffset = updateOffset
	parsed := fastparse.Parse[[]PTrivia](str, FastParserCompanion.PTrivia(), nil, false, 0)
	// case _: Parsed.Failure => None
	if !parsed.IsSuccess() {
		return rt.None[*RTrivia]()
	}
	// case Parsed.Success(value, _) =>
	value := parsed.Value()
	// Create a list of deduplicated whitespaces, and comments.
	var trivia []RCommentFragment
	newlines := 0
	spaces := 0
	// addTrivia is the by-name closure `() => if (newlines > 1) { trivia += RDLineBreak() } else if (newlines > 0)
	// { trivia += RLineBreak() } else if (spaces > 0) { trivia += RSpace() }`.
	addTrivia := func() {
		if newlines > 1 {
			trivia = append(trivia, NewRDLineBreak())
		} else if newlines > 0 {
			trivia = append(trivia, NewRLineBreak())
		} else if spaces > 0 {
			trivia = append(trivia, NewRSpace())
		}
	}
	for _, t := range value {
		switch p := t.(type) {
		case *PComment:
			addTrivia()
			trivia = append(trivia, NewRComment(p))
			newlines = 0
			spaces = 0

			// In case we had a line comment, add the linebreak
			// manually, since it was stripped in PComment.
			if p.Trimmed() {
				newlines++
			}
		case *PNewLine:
			newlines++
		case *PSpace:
			spaces++
		default:
			// case _ =>
		}
	}
	addTrivia()
	if len(trivia) == 0 {
		// case t if t.isEmpty => None
		return rt.None[*RTrivia]()
	}
	// case t => Some(RTrivia(t.toSeq))
	return rt.Some[*RTrivia](NewRTrivia(trivia))
}

// PrettyPrintContext is the class PrettyPrintContext.
type PrettyPrintContext struct {
	whitespace rt.Option[RWhitespace]
}

func NewPrettyPrintContext() *PrettyPrintContext { return &PrettyPrintContext{} }

// Whitespace is var whitespace: Option[RWhitespace] = None.
func (p *PrettyPrintContext) Whitespace() rt.Option[RWhitespace] { return p.whitespace }

// SetWhitespace is the setter of var whitespace.
func (p *PrettyPrintContext) SetWhitespace(v rt.Option[RWhitespace]) { p.whitespace = v }

// Register is def register(w: RWhitespace): Unit.
func (p *PrettyPrintContext) Register(w RWhitespace) {
	cur, ok := p.whitespace.Unpack()
	switch {
	case !ok:
		// case None => whitespace = Some(w)
		p.whitespace = rt.Some[RWhitespace](w)
	case func() bool { _, isLb := cur.(*RLineBreak); return isLb }():
		// If we already have a linebreak, it should not be overwritten e.g. by a space,
		// and special handling applies in case we want a double line break.
		switch w.(type) {
		case *RLineBreak:
			// case _: RLineBreak => whitespace = Some(RDLineBreak())
			p.whitespace = rt.Some[RWhitespace](NewRDLineBreak())
		case *RDLineBreak:
			// case _: RDLineBreak => whitespace = Some(RDLineBreak())
			p.whitespace = rt.Some[RWhitespace](NewRDLineBreak())
		default:
			// case _ =>
		}
	default:
		// case Some(_) => whitespace = Some(w)
		p.whitespace = rt.Some[RWhitespace](w)
	}
}

// ReformatPrettyPrinterT is the object ReformatPrettyPrinter extends ReformatPrettyPrinterBase.
type ReformatPrettyPrinterT struct {
	ReformatPrettyPrinterBaseBase
}

var ReformatPrettyPrinter = newReformatPrettyPrinterT()

func newReformatPrettyPrinterT() *ReformatPrettyPrinterT {
	x := &ReformatPrettyPrinterT{}
	x.InitSelf(x)
	return x
}

// ReformatAny is def reformatAny(parent: PNode, children: Iterator[Any])(implicit ctx, f): Seq[RNode]
//
//	= reformatSubnodes(children.flatMap(PNode.nodes(parent, _))).
func (o *ReformatPrettyPrinterT) ReformatAny(parent PNode, children []any, ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return o.ReformatSubnodes(rt.FlatMap(children, func(c any) []PNode {
		return PNodeObj.Nodes(parent, c)
	}), false, ctx, f)
}

// ReformatSubnodes is def reformatSubnodes(subnodes: Iterator[PNode], endLinebreak: Boolean = false)
// (implicit ctx, f): Seq[RNode].
func (o *ReformatPrettyPrinterT) ReformatSubnodes(subnodes []PNode, endLinebreak bool, ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	var nodes []RNode
	i := 0
	for i < len(subnodes) {
		n := subnodes[i]
		i++
		// RReformatPad.leftPad(n).foreach(nodes += _)
		nodes = append(nodes, RReformatPadObj.LeftPad(n).ToSeq()...)
		nodes = append(nodes, n.ReformatSuper(ctx, f)...)
		if p, ok := n.(RReformatPad); ok && (p.RightNest() || p.RightGroup()) {
			// case n: RReformatPad if (n.rightNest || n.rightGroup) =>
			var others []RNode
			others = o.ReformatSubnodes(subnodes[i:], false, ctx, f)
			if rp, ok := p.RightPad().Unpack(); ok {
				others = rt.Prepend[RNode](rp, others)
			}
			rn, rg := p.RightNest(), p.RightGroup()
			switch {
			case rn && rg:
				// case (true, true) => nodes += RNest(Seq(RGroup(others)))
				nodes = append(nodes, NewRNest([]RNode{NewRGroup(others)}))
			case rn && !rg:
				// case (true, false) => nodes += RNest(others)
				nodes = append(nodes, NewRNest(others))
			case !rn && rg:
				// case (false, true) => nodes += RGroup(others)
				nodes = append(nodes, NewRGroup(others))
			default:
				// case (false, false) => ???
				panic(rt.NewNotImplementedError("an implementation is missing"))
			}
			return nodes
		}
		if p, ok := n.(RReformatPad); ok {
			// case n: RReformatPad => { n.rightPad.foreach(nodes += _) }
			nodes = append(nodes, p.RightPad().ToSeq()...)
		}
		// case _ =>
	}
	if endLinebreak {
		nodes = append(nodes, NewRLineBreak())
	}
	return nodes
}

// ShowNode is def showNode(p: PNode)(implicit f): String = { implicit val ctx = ReformatterContext("", None);
// val reformat = p.reformatSuper; val pc = new PrettyPrintContext(); super.pretty(defaultWidth, showList(reformat, pc)) }.
func (o *ReformatPrettyPrinterT) ShowNode(p PNode, f rt.PF[PNode, []RNode]) string {
	ctx := NewReformatterContext("", rt.None[[]int]())
	reformat := p.ReformatSuper(ctx, f)
	pc := NewPrettyPrintContext()
	return o.Pretty(o.DefaultWidth(), o.ShowList(reformat, pc))
}

// ShowProgram is def showProgram(p: PProgram): String.
func (o *ReformatPrettyPrinterT) ShowProgram(p *PProgram) string {
	ctx := NewReformatterContext(p.RawProgram(), rt.Some[[]int](p.Offsets()))
	pc := NewPrettyPrintContext()
	mainProgram := p.ReformatSuper(ctx, rt.EmptyPF[PNode, []RNode]())
	// Don't forget the trivia after the last program node, i.e. trailing comments!
	trailing := rt.Up[RNode](ctx.GetTriviaByByteOffset(len(ctx.programChars), len(ctx.programChars)).ToSeq())
	finalProgram := rt.Filter(rt.Concat(mainProgram, trailing), func(n RNode) bool { return !n.IsNil() })
	return o.Pretty(o.DefaultWidth(), o.ShowList(finalProgram, pc))
}

// reformatPrettyPrinter_hasLeadingLwNode is the local def hasLeadingLwNode(l: Seq[RNode]): Boolean of showList:
//
//	l.headOption.map(_ match {
//	  case p: RGroup => hasLeadingLwNode(p.l)
//	  case p: RNest  => hasLeadingLwNode(p.l)
//	  case _: RWhitespace => true
//	  case _ => false
//	}).getOrElse(false)
func reformatPrettyPrinter_hasLeadingLwNode(l []RNode) bool {
	if len(l) == 0 {
		return false
	}
	switch p := l[0].(type) {
	case *RGroup:
		return reformatPrettyPrinter_hasLeadingLwNode(p.l)
	case *RNest:
		return reformatPrettyPrinter_hasLeadingLwNode(p.l)
	default:
		if _, ok := p.(RWhitespace); ok {
			return true
		}
		return false
	}
}

// reformatPrettyPrinter_showWhitespace is the local def showWhitespace(w: RWhitespace): Cont of showList:
//
//	w match {
//	  case RSpace()      => space
//	  case RLine()       => line
//	  case RLineBreak()  => linebreak
//	  case RDLineBreak() => linebreak <> linebreak
//	}
func reformatPrettyPrinter_showWhitespace(o *ReformatPrettyPrinterT, w RWhitespace) Cont {
	switch w.(type) {
	case *RSpace:
		return o.Space()
	case *RLine:
		return o.Line2()
	case *RLineBreak:
		return o.Linebreak()
	case *RDLineBreak:
		return ContCat(o.Linebreak(), o.Linebreak())
	}
	panic(rt.NewMatchError(w))
}

// reformatPrettyPrinter_flushWhitespace is the local def flushWhitespace(pc: PrettyPrintContext): Cont of showList:
//
//	val cont = pc.whitespace.map(showWhitespace(_)).getOrElse(nil)
//	pc.whitespace = None
//	cont
func reformatPrettyPrinter_flushWhitespace(o *ReformatPrettyPrinterT, pc *PrettyPrintContext) Cont {
	cont := pc.Whitespace().Map(func(w RWhitespace) Cont { return reformatPrettyPrinter_showWhitespace(o, w) }).GetOrElse(func() Cont { return o.Nil() })
	pc.SetWhitespace(rt.None[RWhitespace]())
	return cont
}

// reformatPrettyPrinter_showTrivia is the local def showTrivia(p: RTrivia): Cont of showList:
//
//	if (p.l.isEmpty) { nil }
//	else { p.l.map(t => t match { case w: RWhitespace => showWhitespace(w); case p: RComment => text(p.comment.str) })
//	  .reduce((acc, n) => acc <> n) }
func reformatPrettyPrinter_showTrivia(o *ReformatPrettyPrinterT, p *RTrivia) Cont {
	if len(p.l) == 0 {
		return o.Nil()
	}
	ds := make([]Cont, 0, len(p.l))
	for _, t := range p.l {
		switch tv := t.(type) {
		case RWhitespace:
			ds = append(ds, reformatPrettyPrinter_showWhitespace(o, tv))
		case *RComment:
			ds = append(ds, o.Text(tv.Comment().Str()))
		}
	}
	return o.Folddoc(ds, ContCat)
}

// reformatPrettyPrinter_showRNode is the local def showNode(p: RNode, pc: PrettyPrintContext): Cont of showList.
func reformatPrettyPrinter_showRNode(o *ReformatPrettyPrinterT, p RNode, pc *PrettyPrintContext) Cont {
	switch t := p.(type) {
	case RWhitespace:
		// case w: RWhitespace => { pc.register(w); nil }
		pc.Register(t)
		return o.Nil()
	case *RText:
		// case RText(t: String) => { flushWhitespace(pc) <> text(t) }
		return ContCat(reformatPrettyPrinter_flushWhitespace(o, pc), o.Text(t.text))
	case *RTrivia:
		// case t: RTrivia =>
		var trivia Cont
		if t.HasComment() {
			// If we already had a whitespace as part of formatting the program, we might have to
			// trim the leading whitespace from the trivia.
			cur, ok := pc.Whitespace().Unpack()
			_, isLb := cur.(*RLineBreak)
			_, isSp := cur.(*RSpace)
			switch {
			case !ok:
				trivia = reformatPrettyPrinter_showTrivia(o, t)
			case isLb:
				// If we want a double linebreak and we already had a linebreak, replace it with a simple linebreak.
				if len(t.l) > 0 && rt.Equal(t.l[0], NewRDLineBreak()) {
					trivia = reformatPrettyPrinter_showTrivia(o, t.ReplacedLw(NewRLineBreak()))
				} else {
					trivia = reformatPrettyPrinter_showTrivia(o, t.TrimmedLw())
				}
			case isSp:
				// If we want a space and already had a space, do not write double space, trim it instead.
				if len(t.l) > 0 && rt.Equal(t.l[0], NewRSpace()) {
					trivia = reformatPrettyPrinter_showTrivia(o, t.TrimmedLw())
				} else {
					trivia = reformatPrettyPrinter_showTrivia(o, t)
				}
			default:
				trivia = reformatPrettyPrinter_showTrivia(o, t.TrimmedLw())
			}
		} else {
			newlines := 0
			for _, n := range t.l {
				switch n.(type) {
				case *RLineBreak:
					newlines++
				case *RDLineBreak:
					newlines += 2
				}
			}
			trivia = o.Nil()
			if cur, ok := pc.Whitespace().Unpack(); ok {
				if _, isLb := cur.(*RLineBreak); isLb && newlines > 1 {
					trivia = o.Linebreak()
				}
			}
		}
		return ContCat(reformatPrettyPrinter_flushWhitespace(o, pc), trivia)
	case *RGroup:
		// case RGroup(l: Seq[RNode]) => {
		lw := reformatPrettyPrinter_flushWhitespace(o, pc)
		grouped := o.Group(o.ShowList(t.l, pc))
		if reformatPrettyPrinter_hasLeadingLwNode(t.l) {
			return grouped
		}
		// Only add the leading whitespace if the current group doesn't start with one.
		return ContCat(lw, grouped)
	case *RNest:
		// case RNest(l: Seq[RNode]) => {
		lw := reformatPrettyPrinter_flushWhitespace(o, pc)
		nested := o.Nest(o.DefaultIndent(), o.ShowList(t.l, pc))
		if reformatPrettyPrinter_hasLeadingLwNode(t.l) {
			return nested
		}
		// Only add the leading whitespace if the current nesting doesn't start with one.
		return ContCat(lw, nested)
	}
	panic(rt.NewMatchError(p))
}

// ShowList is def showList(p: Seq[RNode], pc: PrettyPrintContext): Cont.
func (o *ReformatPrettyPrinterT) ShowList(p []RNode, pc *PrettyPrintContext) Cont {
	reformatted := o.Nil()
	for _, n := range p {
		reformatted = ContCat(reformatted, reformatPrettyPrinter_showRNode(o, n, pc))
	}
	return reformatted
}
