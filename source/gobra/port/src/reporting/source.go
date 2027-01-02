// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/reporting/Source.scala.
package reporting

import (
	"fmt"
	"strings"
	"sync"

	"gobra-direct/ast/frontend"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type AbstractOrigin interface {
	Position() *vpr.SourcePosition
	Tag() string
}

type Origin struct {
	Pos       *vpr.SourcePosition
	SourceTag string
}

func (o Origin) Position() *vpr.SourcePosition { return o.Pos }
func (o Origin) Tag() string                   { return o.SourceTag }
func (Origin) ProductPrefix() string           { return "Origin" }
func (o Origin) ProductElements() []any {
	if o.Pos == nil {
		return []any{nil, o.SourceTag}
	}
	return []any{o.Pos, o.SourceTag}
}

type AnnotatedOrigin struct {
	Origin     AbstractOrigin
	Annotation Annotation
}

func (o AnnotatedOrigin) Position() *vpr.SourcePosition { return o.Origin.Position() }
func (o AnnotatedOrigin) Tag() string                   { return o.Origin.Tag() }
func (AnnotatedOrigin) ProductPrefix() string           { return "AnnotatedOrigin" }
func (o AnnotatedOrigin) ProductElements() []any        { return []any{o.Origin, o.Annotation} }

type Annotation interface{ annotation() }
type annotationMarker struct{}

func (annotationMarker) annotation() {}

type OverflowCheckAnnotation struct{ annotationMarker }
type ReceiverNotNilCheckAnnotation struct{ annotationMarker }
type ImportPreNotEstablished struct{ annotationMarker }
type MainPreNotEstablished struct{ annotationMarker }
type LoopInvariantNotEstablishedAnnotation struct{ annotationMarker }
type NoPermissionToRangeExpressionAnnotation struct{ annotationMarker }
type InsufficientPermissionToRangeExpressionAnnotation struct{ annotationMarker }
type AutoImplProofAnnotation struct {
	annotationMarker
	SubT   string
	SuperT string
}
type InvalidImplTermMeasureAnnotation struct{ annotationMarker }
type IsInvariantAnnotation struct{ annotationMarker }
type InvariantMightBeOpenAnnotation struct{ annotationMarker }
type InvariantNotRestoredAnnotation struct{ annotationMarker }

type OverwriteErrorAnnotation struct {
	annotationMarker
	NewError      func(VerificationError) VerificationError
	AttachReasons bool
}

func NewOverwriteErrorAnnotation(newError func(VerificationError) VerificationError, attachReasons ...bool) OverwriteErrorAnnotation {
	attach := true
	if len(attachReasons) != 0 {
		attach = attachReasons[0]
	}
	return OverwriteErrorAnnotation{NewError: newError, AttachReasons: attach}
}

func (a OverwriteErrorAnnotation) Apply(err VerificationError) VerificationError {
	if a.AttachReasons {
		reasons := err.Reasons()
		result := a.NewError(err)
		for _, reason := range reasons {
			result = result.DueTo(reason)
		}
		return result
	}
	return a.NewError(err)
}

// InternalNode is internal.Node as far as this file needs it. Package ast/ast_internal imports
// reporting, so its Node type cannot be named here.
type InternalNode interface {
	GetInfo() ParserInfo
	String() string
}

// SourceVerifierInfo is `case class Info` of `object Verifier`. The comment is a method, because
// vpr.Info requires one.
type SourceVerifierInfo struct {
	PNode   frontend.PNode
	Node    InternalNode
	Origin  AbstractOrigin
	comment []string
}

var _ vpr.Info = (*SourceVerifierInfo)(nil)

func NewSourceVerifierInfo(pnode frontend.PNode, node InternalNode, origin AbstractOrigin, comment ...string) *SourceVerifierInfo {
	return &SourceVerifierInfo{PNode: pnode, Node: node, Origin: origin, comment: append([]string(nil), comment...)}
}

func (*SourceVerifierInfo) Is_Info()              {}
func (i *SourceVerifierInfo) Comment() []string   { return append([]string(nil), i.comment...) }
func (*SourceVerifierInfo) IsCached() bool        { return false }
func (*SourceVerifierInfo) ProductPrefix() string { return "Info" }
func (i *SourceVerifierInfo) ProductElements() []any {
	return []any{i.PNode, i.Node, i.Origin, i.Comment()}
}
func (i *SourceVerifierInfo) AddComment(cs []string) *SourceVerifierInfo {
	return NewSourceVerifierInfo(i.PNode, i.Node, i.Origin, rt.Concat(i.comment, cs)...)
}
func TrySrc[T any](i *SourceVerifierInfo, postfix string) string {
	if _, ok := any(i.PNode).(T); ok {
		return strings.TrimFunc(i.Origin.Tag(), scalaTrimSpace) + postfix
	}
	return ""
}
func scalaTrimSpace(r rune) bool { return r <= 0x20 }
func (i *SourceVerifierInfo) CreateAnnotatedInfo(annotation Annotation) *SourceVerifierInfo {
	return NewSourceVerifierInfo(i.PNode, i.Node, AnnotatedOrigin{i.Origin, annotation}, i.comment...)
}
func (i *SourceVerifierInfo) UnapplyAnnotation() (*SourceVerifierInfo, Annotation, bool) {
	if ann, ok := i.Origin.(AnnotatedOrigin); ok {
		return i, ann.Annotation, true
	}
	return nil, nil, false
}

// noInfoNode is internal.LabelProxy("unknown")(Source.Parser.Internal), see BindNoInfoNode.
var noInfoNode InternalNode

// BindNoInfoNode supplies the internal node of VerifierNoInfo. Package ast/ast_internal calls it when
// it is initialized, because reporting cannot import that package.
func BindNoInfoNode(node InternalNode) { noInfoNode = node }

// VerifierNoInfo is Verifier.noInfo.
var VerifierNoInfo = sync.OnceValue(func() *SourceVerifierInfo {
	if noInfoNode == nil {
		panic("Verifier.noInfo is not bound: package ast/ast_internal is not linked")
	}
	return NewSourceVerifierInfo(
		frontend.Init(&frontend.PLabelDef{Name: "unknown"}),
		noInfoNode,
		Origin{Pos: vpr.SourcePositionObj.Apply(rt.NewPath("."), 0, 0), SourceTag: "unknown"},
	)
})

// Synthesized is Synthesized.unapply.
func Synthesized(node vpr.Node) (*SourceVerifierInfo, bool) {
	simple, ok := node.Meta().F2.(*vpr.SimpleInfo)
	if !ok {
		return nil, false
	}
	info, ok := SearchInfo(node)
	if !ok {
		return nil, false
	}
	return info.AddComment(simple.Comment()), true
}

// CertainSynthesized is CertainSynthesized.unapply. As in Scala, it is always defined.
func CertainSynthesized(node vpr.Node) (*SourceVerifierInfo, bool) {
	if info, ok := Synthesized(node); ok {
		return info, true
	}
	return VerifierNoInfo(), true
}

// Source is Source.unapply.
func Source(node vpr.Node) (*SourceVerifierInfo, bool) {
	return vpr.Info_GetUniqueInfo[*SourceVerifierInfo](node.GetPrettyMetadata().F2).Unpack()
}

// CertainSource is CertainSource.unapply, which is always defined.
func CertainSource(node vpr.Node) *SourceVerifierInfo {
	if info, ok := Source(node); ok {
		return info
	}
	return VerifierNoInfo()
}

// CertainSourceUnapply is CertainSource.unapply with its Scala result type.
func CertainSourceUnapply(node vpr.Node) rt.Option[*SourceVerifierInfo] {
	return rt.Some(CertainSource(node))
}

// WithInfo is Source.withInfo: it constructs a node with the source information of source.
func WithInfo[N vpr.Node](n func(vpr.Position, vpr.Info, vpr.ErrorTrafo) N, source InternalNode) N {
	switch info := source.GetInfo().(type) {
	case *ParserInternal:
		return n(vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	case *ParserUnsourced:
		panic(rt.NewIllegalStateException(""))
	case *ParserSingle:
		newInfo := NewSourceVerifierInfo(info.PNode, source, info.Src)
		newPos := vpr.NewTranslatedPosition(info.Src.Position())
		return n(newPos, newInfo, vpr.NoTrafos)
	default:
		panic(rt.NewMatchError(info))
	}
}

// SearchInfo searches for source information in the AST (sub)graph of node
// and returns the first info encountered; or false if no such info exists.
func SearchInfo(node vpr.Node) (*SourceVerifierInfo, bool) {
	if info, ok := node.Meta().F2.(*SourceVerifierInfo); ok {
		return info, true
	}
	for _, sub := range node.Subnodes() {
		if info, ok := SearchInfo(sub); ok {
			return info, true
		}
	}
	return nil, false
}

// RichViperNode is `implicit class RichViperNode[N <: vpr.Node](node: N)`.
type RichViperNode[N vpr.Node] struct{ Node N }

// WithInfo returns the node annotated with the source information of source.
func (r RichViperNode[N]) WithInfo(source InternalNode) N {
	meta := r.Node.GetPrettyMetadata()
	message := func(fieldName string) func() string {
		return func() string {
			return fmt.Sprintf("Node to annotate ('%s' of class %s) already has field '%s' set",
				r.Node.String(), strings.TrimPrefix(rt.JavaClassName("", r.Node), "."), fieldName)
		}
	}
	rt.Require(rt.Equal(meta.F2, vpr.NoInfo), message("info"))
	rt.Require(rt.Equal(meta.F1, vpr.NoPosition), message("pos"))

	switch info := source.GetInfo().(type) {
	case *ParserInternal:
		return r.Node
	case *ParserUnsourced:
		panic(util.NewLogicException("Logic error: information cannot be taken from an unsourced node " + source.String()))
	case *ParserSingle:
		var newInfo vpr.Info = NewSourceVerifierInfo(info.PNode, source, info.Src)
		var newPos vpr.Position = vpr.NewTranslatedPosition(info.Src.Position())
		return rt.As[N](r.Node.WithMeta(rt.T3(newPos, newInfo, meta.F3)))
	default:
		panic(rt.NewMatchError(info))
	}
}

// TransformWithNoRec rewrites with pre and does not recurse into nodes on which pre is undefined.
// Upstream defaults: pre = rt.EmptyPF, recurse = Traverse.TopDown().
func (r RichViperNode[N]) TransformWithNoRec(pre rt.PF[vpr.Node, vpr.Node], recurse *rt.EnumValue) N {
	var strategy vpr.Strategy[vpr.Node, vpr.SimpleContext[vpr.Node]]
	strategy = vpr.StrategyBuilder.Slim(func(n vpr.Node) (vpr.Node, bool) {
		if res, ok := pre(n); ok {
			return res, true
		}
		return vpr.StrategyInterface_NoRec[vpr.Node, vpr.Node](strategy, n), true
	}, recurse)
	return rt.As[N](strategy.Execute(r.Node))
}

// WithDeepInfo annotates the node and its descendants that have neither position nor info.
func (r RichViperNode[N]) WithDeepInfo(source InternalNode) N {
	return r.TransformWithNoRec(func(n vpr.Node) (vpr.Node, bool) {
		m := n.GetPrettyMetadata()
		if !rt.Equal(m.F1, vpr.NoPosition) || !rt.Equal(m.F2, vpr.NoInfo) {
			return nil, false
		}
		return RichViperNode[vpr.Node]{n}.WithInfo(source), true
	}, vpr.Traverse.TopDown())
}

// VprNoInfo is vpr.NoInfo, for callers that compare the Info of a VprMeta.
var VprNoInfo = vpr.NoInfo

// ParserInfo is `sealed trait Info` of `object Parser` (Source.scala:52-80): the source
// information an internal (translator) node carries.
type ParserInfo interface {
	// Origin mirrors `def origin: Option[AbstractOrigin]`.
	Origin() (AbstractOrigin, bool)
	// VprMeta mirrors `def vprMeta(node: internal.Node)`.
	VprMeta(node InternalNode) VprMeta
	// Tag mirrors `def tag = origin.map(_.tag.trim).getOrElse("unknown")`.
	Tag() string
	isParserInfo()
}

// VprMeta is Scala's (vpr.Position, vpr.Info, vpr.ErrorTrafo).
type VprMeta struct {
	Position   vpr.Position
	Info       vpr.Info
	ErrorTrafo vpr.ErrorTrafo
}

type parserInfoMarker struct{}

func (parserInfoMarker) isParserInfo() {}

// ParserUnsourced mirrors `object Unsourced extends Info`: origin and vprMeta throw.
type ParserUnsourced struct{ parserInfoMarker }

var ParserUnsourcedSingleton = &ParserUnsourced{}

func (*ParserUnsourced) Origin() (AbstractOrigin, bool) {
	panic(rt.NewIllegalStateException(""))
}
func (*ParserUnsourced) VprMeta(InternalNode) VprMeta {
	panic(rt.NewIllegalStateException(""))
}
func (i *ParserUnsourced) Tag() string {
	if o, ok := i.Origin(); ok {
		return strings.TrimFunc(o.Tag(), scalaTrimSpace)
	}
	return "unknown"
}

// ParserInternal mirrors `object Internal extends Info`: origin None; vprMeta is
// (NoPosition, NoInfo, NoTrafos).
type ParserInternal struct{ parserInfoMarker }

var ParserInternalSingleton = &ParserInternal{}

func (*ParserInternal) Origin() (AbstractOrigin, bool) { var zero AbstractOrigin; return zero, false }
func (*ParserInternal) VprMeta(InternalNode) VprMeta {
	return VprMeta{Position: vpr.NoPosition, Info: vpr.NoInfo, ErrorTrafo: vpr.NoTrafos}
}
func (*ParserInternal) Tag() string { return "unknown" }

// ParserSingle mirrors `case class Single(pnode: frontend.PNode, src: AbstractOrigin) extends Info`.
type ParserSingle struct {
	parserInfoMarker
	PNode frontend.PNode
	Src   AbstractOrigin
}

func NewParserSingle(pnode frontend.PNode, src AbstractOrigin) *ParserSingle {
	return &ParserSingle{PNode: pnode, Src: src}
}

// ParserSingleFromVpr mirrors `Single.fromVpr`. It panics if src has no source information.
func ParserSingleFromVpr(src vpr.Exp) *ParserSingle {
	info, ok := Source(src)
	if !ok {
		panic(rt.NewNoSuchElementException("None.get"))
	}
	return NewParserSingle(info.PNode, info.Origin)
}

func (i *ParserSingle) Origin() (AbstractOrigin, bool) { return i.Src, true }
func (i *ParserSingle) VprMeta(node InternalNode) VprMeta {
	return VprMeta{
		Position:   vpr.NewTranslatedPosition(i.Src.Position()),
		Info:       NewSourceVerifierInfo(i.PNode, node, i.Src),
		ErrorTrafo: vpr.NoTrafos,
	}
}
func (i *ParserSingle) Tag() string {
	if o, ok := i.Origin(); ok {
		return strings.TrimFunc(o.Tag(), scalaTrimSpace)
	}
	return "unknown"
}

// CreateAnnotatedInfo mirrors `def createAnnotatedInfo(annotation) = Single(pnode, AnnotatedOrigin(src, annotation))`.
func (i *ParserSingle) CreateAnnotatedInfo(annotation Annotation) *ParserSingle {
	return NewParserSingle(i.PNode, AnnotatedOrigin{Origin: i.Src, Annotation: annotation})
}
