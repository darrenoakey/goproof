// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/parser/ParseAst.scala

package silver

import (
	"fmt"
	"math/big"
	"strings"
	"sync/atomic"

	"gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourcewriterlist"
)

type Where interface {
	Pos() rt.Tuple2[Position, Position]
	ErrorPosition() Position
}

// The root of the parser abstract syntax tree.  Note that we prefix all nodes with `P` to avoid confusion
// with the actual Viper abstract syntax tree.
type PNode interface {
	Where
	rt.Product
	Rewritable
	HasExtraValList
	Is_PNode()
	pnodeBase() *PNodeBase
	// Outputs a formatted representation of the AST. The `ReformatterContext` contains information needed to include trivia (e.g. comments).
	// Do not override, to customise the output override the `reformat` instead.
	ReformatSuper(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode
	// Override this method to customize reformat output.
	// Call `reformatSuper` to recurse on a single child or `reformatSubnodes` to recurse on groups of children.
	Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode
	// Outputs a formatted representation of the AST as a string. All trivia (e.g. comments) is removed.
	// The string can be displayed to the user.
	Pretty(f rt.PF[PNode, string]) string
	// Returns a list of all direct sub-nodes of this node.
	Subnodes() []PNode
	// The direct subnodes, computed once
	SubnodesSeq() []PNode
	// @see [[Visitor.visit()]]
	Visit(f rt.PF[PNode, struct{}])
	// @see [[Visitor.visit()]]
	Visit2(f1, f2 rt.PF[PNode, struct{}])
	// @see [[Visitor.visitOpt()]]
	VisitOpt(f func(PNode) bool)
	// @see [[Visitor.visitOpt()]]
	VisitOpt2(f1 func(PNode) bool, f2 func(PNode))
	GetParent() rt.Option[PNode]
	GetEnclosingScope() rt.Option[PScope]
	Index() int
	SetIndex(v int)
	Next() rt.Option[PNode]
	SetNext(v rt.Option[PNode])
	Prev() rt.Option[PNode]
	SetPrev(v rt.Option[PNode])
	InitProperties()
	GetExtraVals() []any
}

// PNodeBase holds the state and the behaviour shared by all PNode classes (upstream trait PNode).
type PNodeBase struct {
    sourceMemberAnnotations *sourceParsedMemberAnnotationOwner
	RewritableBase
	pos         rt.Tuple2[Position, Position]
	parent      rt.Option[PNode]
	index       int
	next        rt.Option[PNode]
	prev        rt.Option[PNode]
	subnodesSeq rt.Lazy[[]PNode]
    sourceLinks *sourcePNodeLinksOwner
    sourceSubnodes *sourcePNodeChildCache
 sourceSkippedMemberChildren sourcewriterlist.List[any]
 sourceTerminationChildren sourcewriterlist.List[any]
}

// InitPNode is the constructor step of every PNode class: it sets the self reference and the position.
func (b *PNodeBase) InitPNode(self any, pos rt.Tuple2[Position, Position]) {
	b.InitSelf(self)
	b.pos = pos
	b.index = -1
}

func (b *PNodeBase) pnodeBase() *PNodeBase { return b }
func (*PNodeBase) Is_PNode()               {}

func (b *PNodeBase) Pos() rt.Tuple2[Position, Position] { return b.pos }

func (b *PNodeBase) ErrorPosition() Position {
	if slc, ok := b.pos.F1.(*FilePosition); ok {
		if flc, ok := b.pos.F2.(HasLineColumn); ok {
			return SourcePositionObj.Apply2(slc.File(), slc, flc)
		}
		return SourcePositionObj.Apply(slc.File(), slc.Line(), slc.Column())
	}
	return b.pos.F1
}

func (b *PNodeBase) ReformatSuper(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	if out, ok := f(b.Self().(PNode)); ok {
		return out
	}
	return b.Self().(PNode).Reformat(ctx, f)
}

func (b *PNodeBase) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return ReformatPrettyPrinter.ReformatSubnodes(b.Subnodes(), REndLineBreakObj.EndLinebreak(b.Self().(PNode)), ctx, f)
}

func (b *PNodeBase) Pretty(f rt.PF[PNode, string]) string {
	g := func(n PNode) ([]RNode, bool) {
		s, ok := f(n)
		if !ok {
			return nil, false
		}
		return RNodeObj.Rt(s), true
	}
	return ReformatPrettyPrinter.ShowNode(b.Self().(PNode), g)
}

func (b *PNodeBase) Subnodes() []PNode { return b.SubnodesSeq() }

func (b *PNodeBase) SubnodesSeq() []PNode {
	return b.subnodesSeq.Get(func() []PNode {
		self := b.Self().(PNode)
		return rt.FlatMap(PNodeObj.Children(self, self), func(c any) []PNode {
			return PNodeObj.Nodes(self, c)
		})
	})
}

func (b *PNodeBase) Visit(f rt.PF[PNode, struct{}]) {
	Visitor.Visit(b.Self().(PNode), PNodeObj.CallSubnodes, f)
}

func (b *PNodeBase) Visit2(f1, f2 rt.PF[PNode, struct{}]) {
	Visitor.Visit2(b.Self().(PNode), PNodeObj.CallSubnodes, f1, f2)
}

func (b *PNodeBase) VisitOpt(f func(PNode) bool) {
	Visitor.VisitOpt(b.Self().(PNode), PNodeObj.CallSubnodes, f)
}

func (b *PNodeBase) VisitOpt2(f1 func(PNode) bool, f2 func(PNode)) {
	Visitor.VisitOpt2(b.Self().(PNode), PNodeObj.CallSubnodes, f1, func(n PNode) struct{} {
		f2(n)
		return struct{}{}
	})
}

// PNode_DeepCollect is PNode.deepCollect.
func PNode_DeepCollect[A any](self PNode, f rt.PF[PNode, A]) []A {
	return Visitor.DeepCollect([]PNode{self}, PNodeObj.CallSubnodes, f)
}

// PNode_ShallowCollect is PNode.shallowCollect.
func PNode_ShallowCollect[R any](self PNode, f rt.PF[PNode, R]) []R {
	return Visitor.ShallowCollect([]PNode{self}, PNodeObj.CallSubnodes, f)
}

// PNode_ReduceTree is PNode.reduceTree.
func PNode_ReduceTree[T any](self PNode, f func(PNode, []T) T) T {
	return Visitor.ReduceTree(self, PNodeObj.CallSubnodes, f)
}

// PNode_ReduceWithContext is PNode.reduceWithContext.
func PNode_ReduceWithContext[C, R any](self PNode, context C, enter func(PNode, C) C, combine func(PNode, C, []R) R) R {
	return Visitor.ReduceWithContext(self, PNodeObj.CallSubnodes, context, enter, combine)
}

// PNode_DeepCopyAll is PNode.deepCopyAll. This method clones the pAST starting from the current node.
// The pAST is not immutable (certain nodes may have mutable fields).
// Therefore, additional initialization may be required for the newly created node.
//
// The concrete implementations of PNode may introduce [[deepCopy]] methods that would allow
// creating pAST nodes based on some prototype pAST node, but with changes to some
// of its fields. For example, [[m.deepCopy( idndef = PIdnDef(s"${m.idndef}_new") )]]
// will create a pAST node that is identical to [[m]] modulo its [[idndef]] field.
// Note that the [[deepCopy]] should not be overridng nor overloading deepCopyAll
// (Its implementation(s) depend on the argument list of a concrete PNode type.)
//
// @see [[PNode.initProperties()]]
func PNode_DeepCopyAll[A PNode](self PNode) PNode {
	return StrategyBuilder.Slim[PNode](func(n PNode) (PNode, bool) { return n, true }, Traverse.TopDown()).ForceCopy(true).Execute(self)
}

func (b *PNodeBase) GetParent() rt.Option[PNode] { return b.parent }

// PNode_GetAncestor is PNode.getAncestor: the nearest ancestor that is an instance of T.
func PNode_GetAncestor[T any](self PNode) rt.Option[T] {
	p := self.GetParent()
	for p.IsDefined() {
		if _, ok := any(p.Get()).(T); ok {
			break
		}
		p = p.Get().GetParent()
	}
	if !p.IsDefined() {
		return rt.None[T]()
	}
	return rt.Some(any(p.Get()).(T))
}

func (b *PNodeBase) GetEnclosingScope() rt.Option[PScope] {
	return PNode_GetAncestor[PScope](b.Self().(PNode))
}

// PNode_IsDescendant is PNode.isDescendant.
func PNode_IsDescendant[T any](self PNode) bool {
	return PNode_GetAncestor[T](self).IsDefined()
}

func (b *PNodeBase) Index() int             { return b.index }
func (b *PNodeBase) SetIndex(v int)         { b.index = v }
func (b *PNodeBase) Next() rt.Option[PNode] { return b.next }
func (b *PNodeBase) SetNext(v rt.Option[PNode]) {
	b.next = v
}
func (b *PNodeBase) Prev() rt.Option[PNode] { return b.prev }
func (b *PNodeBase) SetPrev(v rt.Option[PNode]) {
	b.prev = v
}

func (b *PNodeBase) InitProperties() {
	self := b.Self().(PNode)
	ind := 0
	var prev rt.Option[PNode]
	for _, c := range self.Subnodes() {
		cb := c.pnodeBase()
		cb.parent = rt.Some(self)
		cb.index = ind
		ind++
		cb.prev = prev
		cb.next = rt.None[PNode]()
		if prev.IsDefined() {
			prev.Get().pnodeBase().next = rt.Some(c)
		}
		prev = rt.Some(c)
		c.InitProperties()
	}
}

func (b *PNodeBase) GetExtraVals() []any { return []any{b.pos} }

// PLeaf marks that this class contains no PNodes and thus should not be traversed deeper.
type PLeaf interface {
	PNode
	Is_PLeaf()
	Display() string
}

// PLeaf_Reformat is PLeaf.reformat, shared by all leaf classes.
func PLeaf_Reformat(self PLeaf, ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	var pre []RNode
	if t := ctx.GetTrivia(self.Pos()); t.IsDefined() {
		pre = []RNode{t.Get()}
	}
	return rt.Concat(pre, RNodeObj.Rt(self.Display()))
}

type PNodeObjT struct{ _ byte }

var PNodeObj = &PNodeObjT{}

// Children includes `Option`, `Seq`, etc.
// Includes `Either`, all case classes, etc.
// This case should be avoided by marking your node as a `PLeaf`.
func (*PNodeObjT) Children(parent PNode, n any) []any {
	switch x := n.(type) {
	case PLeaf:
		return nil
	case struct{}:
		return nil
	case rt.AnyOption:
		if v, ok := x.AnyGet(); ok {
			return []any{v}
		}
		return nil
	}
	if xs, ok := rt.AsIterable(n); ok {
		return xs
	}
	if p, ok := n.(rt.Product); ok {
		return p.ProductElements()
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected node type `%s`. Make `%s` a `PLeaf` if it has no `PNode` children or put the `%s` field into a `PLeaf` wrapper node.", pNodeGetClass(n), pNodeGetClass(parent), pNodeGetClass(n))))
}

// pNodeGetClass is the interpolation `${n.getClass}`.
func pNodeGetClass(n any) string {
	switch n.(type) {
	case string:
		return "class java.lang.String"
	case int:
		return "class java.lang.Integer"
	case int64:
		return "class java.lang.Long"
	case bool:
		return "class java.lang.Boolean"
	case *big.Int:
		return "class scala.math.BigInt"
	}
	return "class " + rt.JavaClassName("viper.silver.parser", n)
}

func (*PNodeObjT) Nodes(parent PNode, n any) []PNode {
	if pn, ok := n.(PNode); ok {
		return []PNode{pn}
	}
	return rt.FlatMap(PNodeObj.Children(parent, n), func(c any) []PNode {
		return PNodeObj.Nodes(parent, c)
	})
}

func (*PNodeObjT) CallSubnodes(n PNode) []PNode { return n.SubnodesSeq() }

///////////////////////////////////////////////////////////////////////////
// Type helpers used during parsing, constructed with NoPosition.

type TypeHelperT struct {
	intT      *PPrimitiv[*IntObjT]
	boolT     *PPrimitiv[*BoolObjT]
	permT     *PPrimitiv[*PermObjT]
	refT      *PPrimitiv[*RefObjT]
	impure    *PBoolImpureType
	wand      *PBoolWandType
	predicate *PBoolPredicateType
}

var TypeHelper = newTypeHelperT()

func newTypeHelperT() *TypeHelperT {
	return &TypeHelperT{
		intT:      NewPPrimitiv[*IntObjT](PReservedObj.Implied(IntObj), rt.T2[Position, Position](NoPosition, NoPosition)),
		boolT:     NewPPrimitiv[*BoolObjT](PReservedObj.Implied(BoolObj), rt.T2[Position, Position](NoPosition, NoPosition)),
		permT:     NewPPrimitiv[*PermObjT](PReservedObj.Implied(PermObj), rt.T2[Position, Position](NoPosition, NoPosition)),
		refT:      NewPPrimitiv[*RefObjT](PReservedObj.Implied(RefObj), rt.T2[Position, Position](NoPosition, NoPosition)),
		impure:    NewPBoolImpureType(),
		wand:      NewPBoolWandType(),
		predicate: NewPBoolPredicateType(),
	}
}

func (t *TypeHelperT) Int() *PPrimitiv[*IntObjT]   { return t.intT }
func (t *TypeHelperT) Bool() *PPrimitiv[*BoolObjT] { return t.boolT }
func (t *TypeHelperT) Perm() *PPrimitiv[*PermObjT] { return t.permT }
func (t *TypeHelperT) Ref() *PPrimitiv[*RefObjT]   { return t.refT }
func (t *TypeHelperT) Impure() *PBoolImpureType    { return t.impure }
func (t *TypeHelperT) Wand() *PBoolWandType        { return t.wand }
func (t *TypeHelperT) Predicate() *PBoolPredicateType {
	return t.predicate
}

func (*TypeHelperT) MakeSet(typ PType) *PSetType {
	return NewPSetType(PReservedObj.Implied(Set), PGroupedObj.ImpliedBracket(typ), rt.T2[Position, Position](NoPosition, NoPosition))
}

func (*TypeHelperT) MakeSeq(typ PType) *PSeqType {
	return NewPSeqType(PReservedObj.Implied(Seq), PGroupedObj.ImpliedBracket(typ), rt.T2[Position, Position](NoPosition, NoPosition))
}

func (*TypeHelperT) MakeMap(key PType, value PType) *PMapType {
	return NewPMapType(PReservedObj.Implied(Map), PGroupedObj.ImpliedBracket(
		NewPPairArgument(key, PReservedObj.Implied(Comma), value, rt.T2[Position, Position](NoPosition, NoPosition)),
	), rt.T2[Position, Position](NoPosition, NoPosition))
}

func (*TypeHelperT) MakeMultiset(typ PType) *PMultisetType {
	return NewPMultisetType(PReservedObj.Implied(Multiset), PGroupedObj.ImpliedBracket(typ), rt.T2[Position, Position](NoPosition, NoPosition))
}

func (*TypeHelperT) CommonSupertype(a PType, b PType) rt.Option[PType] {
	if rt.Equal(a, b) {
		return rt.Some(a)
	}
	if fa, ok := a.(*PFunctionType); ok {
		if fb, ok := b.(*PFunctionType); ok && len(fa.ArgTypes()) == len(fb.ArgTypes()) {
			args := rt.Map1(rt.Zip(fa.ArgTypes(), fb.ArgTypes()), func(p rt.Tuple2[PType, PType]) rt.Option[PType] {
				return TypeHelper.CommonSubtype(p.F1, p.F2)
			})
			res := TypeHelper.CommonSupertype(fa.ResultType(), fb.ResultType())
			allDefined := rt.Forall(args, func(o rt.Option[PType]) bool { return o.IsDefined() })
			if allDefined && res.IsDefined() {
				argTypes := rt.Map1(args, func(o rt.Option[PType]) PType { return o.Get() })
				return rt.Some[PType](NewPFunctionType(argTypes, res.Get()))
			}
			return rt.None[PType]()
		}
	}
	au, aok := a.Umbrella().Unpack()
	bu, bok := b.Umbrella().Unpack()
	switch {
	case aok && bok && rt.Equal(au, bu):
		return rt.Some(au)
	case aok && !bok && rt.Equal(au, b):
		return rt.Some(au)
	case !aok && bok && rt.Equal(a, bu):
		return rt.Some(a)
	}
	return rt.None[PType]()
}

func (*TypeHelperT) CommonSubtype(a PType, b PType) rt.Option[PType] {
	if rt.Equal(a, b) {
		return rt.Some(a)
	}
	if fa, ok := a.(*PFunctionType); ok {
		if fb, ok := b.(*PFunctionType); ok && len(fa.ArgTypes()) == len(fb.ArgTypes()) {
			args := rt.Map1(rt.Zip(fa.ArgTypes(), fb.ArgTypes()), func(p rt.Tuple2[PType, PType]) rt.Option[PType] {
				return TypeHelper.CommonSupertype(p.F1, p.F2)
			})
			res := TypeHelper.CommonSubtype(fa.ResultType(), fb.ResultType())
			allDefined := rt.Forall(args, func(o rt.Option[PType]) bool { return o.IsDefined() })
			if allDefined && res.IsDefined() {
				argTypes := rt.Map1(args, func(o rt.Option[PType]) PType { return o.Get() })
				return rt.Some[PType](NewPFunctionType(argTypes, res.Get()))
			}
			return rt.None[PType]()
		}
	}
	au, aok := a.Umbrella().Unpack()
	bu, bok := b.Umbrella().Unpack()
	switch {
	case aok && !bok && rt.Equal(au, b):
		return rt.Some(a)
	case !aok && bok && rt.Equal(a, bu):
		return rt.Some(b)
	}
	return rt.None[PType]()
}

// IsSubtype is `sub` can be used in a place where `sup` is expected.
func (t *TypeHelperT) IsSubtype(sub PType, sup PType) bool {
	commonSup := t.CommonSupertype(sub, sup)
	return commonSup.IsDefined() && rt.Equal(commonSup.Get(), sup)
}

///////////////////////////////////////////////////////////////////////////
// Identifiers (uses and definitions)

type PIdentifier interface {
	PLeaf
	Is_PIdentifier()
	Name() string
}

// PIdentifier_Display is PIdentifier.display.
func PIdentifier_Display(self PIdentifier) string { return self.Name() }

type PIdnDef struct {
	PNodeBase
	name string
}

func NewPIdnDef(name string, pos rt.Tuple2[Position, Position]) *PIdnDef {
	x := &PIdnDef{name: name}
	x.InitPNode(x, pos)
	return x
}
func (*PIdnDef) Is_PIdentifier()   {}
func (*PIdnDef) Is_PLeaf()         {}
func (x *PIdnDef) Name() string    { return x.name }
func (x *PIdnDef) Display() string { return PIdentifier_Display(x) }
func (x *PIdnDef) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (*PIdnDef) ProductPrefix() string    { return "PIdnDef" }
func (x *PIdnDef) ProductElements() []any { return []any{x.name} }
func (x *PIdnDef) ConstructFrom(args []any) any {
	return NewPIdnDef(args[0].(string), rt.As[rt.Tuple2[Position, Position]](args[1]))
}

type PIdnUse interface {
	PNode
	PIdentifier
	Is_PIdnUse()
	Decl() rt.Option[PDeclarationInner]
	AssignUse() bool
	SetAssignUse(v bool)
	// Rename returns a new use with the given name.
	Rename(newName string) PIdnUse
}

// PIdnUseBase is the state of a PIdnUse: `assignUse` is set for `x` when `x := ...`, set for `f` only when `x.f := ...`.
type PIdnUseBase struct {
	assignUse bool
}

func (*PIdnUseBase) Is_PIdnUse()           {}
func (b *PIdnUseBase) AssignUse() bool     { return b.assignUse }
func (b *PIdnUseBase) SetAssignUse(v bool) { b.assignUse = v }
// PIdnUseName is any `PIdnUse` which should have it's `decl` resolved by the `NameAnalyser`
// (upstream: sealed trait PIdnUseName[T <: PDeclarationInner] extends PIdnUse). T is carried only by the
// implicit ClassTag and by the runtime test `case d: T`, so the Go trait is non-generic and the test is
// the member TypePredicate; the override of `decl` keeps the root signature PIdnUse.Decl.
type PIdnUseName interface {
	PIdnUse
	Is_PIdnUseName()
	// TypePredicate is the runtime `case d: T` of `decls`.
	TypePredicate() func(PDeclarationInner) bool
	// Could refer to one of these decls
	Decls_() []PDeclarationInner
	SetDecls_(v []PDeclarationInner)
	filters_() []func(PDeclarationInner) bool
	setFilters_(v []func(PDeclarationInner) bool)
	Decls() []PDeclarationInner
	PrependDecls(ds []PDeclarationInner)
	NewDecl(d PDeclarationInner)
	// Filters `decls` according to the given predicate, returns `true` if any are left.
	FilterDecls(f func(PDeclarationInner) bool) bool
}

// PIdnUseNameMixin is the state of every PIdnUseName: `protected var _decls: Seq[PDeclarationInner] = Nil`
// and `private var _filters: Seq[T => Boolean] = Nil`.
type PIdnUseNameMixin struct {
 sourceNameUse *sourceIdnUseOwner
	declsVar   []PDeclarationInner
	filtersVar []func(PDeclarationInner) bool
}

func (*PIdnUseNameMixin) Is_PIdnUseName()                           {}
func (m *PIdnUseNameMixin) Decls_() []PDeclarationInner {
    if m.sourceNameUse!=nil{o,k:=sourceIdnUseFields(m.sourceNameUse.self);if !k||o.mixin!=m{panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn _decls"})};return o.decls.Values()}
    return m.declsVar
}
func (m *PIdnUseNameMixin) SetDecls_(v []PDeclarationInner) {
    if m.sourceNameUse!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn native _decls update"})}
    m.declsVar = v
}
func (m *PIdnUseNameMixin) filters_() []func(PDeclarationInner) bool {
    if m.sourceNameUse!=nil{o,k:=sourceIdnUseFields(m.sourceNameUse.self);if !k||o.mixin!=m{panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn _filters"})};return o.filters.Values()}
    return m.filtersVar
}
func (m *PIdnUseNameMixin) setFilters_(v []func(PDeclarationInner) bool) {
    if m.sourceNameUse!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn native _filters update"})}
	m.filtersVar = v
}

// PIdnUseName_Decls is `def decls: Seq[T] = _decls.flatMap(_ match { case d: T => Some(d); case _ => None })
// .filter(t => _filters.forall(_(t)))`.
func PIdnUseName_Decls(self PIdnUseName) []PDeclarationInner {
    if sourceIdnUseMarked(self){v,k:=sourceIdnUseDecls(self);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn decls"})};return v.Values()}
	var typed []PDeclarationInner
	for _, d := range self.Decls_() {
		if self.TypePredicate()(d) {
			typed = append(typed, d)
		}
	}
	return rt.Filter(typed, func(t PDeclarationInner) bool {
		for _, fl := range self.filters_() {
			if !fl(t) {
				return false
			}
		}
		return true
	})
}

// PIdnUseName_Decl is `override def decl: Option[T] = if (decls.length == 1) Some(decls.head) else None`.
func PIdnUseName_Decl(self PIdnUseName) rt.Option[PDeclarationInner] {
    if sourceIdnUseMarked(self){v,k:=sourceIdnUseDecl(self);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn decl"})};return sourcePDelimitedProjection(v)}
	ds := PIdnUseName_Decls(self)
	if len(ds) == 1 {
		return rt.Some[PDeclarationInner](ds[0])
	}
	return rt.None[PDeclarationInner]()
}

// PIdnUseName_PrependDecls is `def prependDecls(ds: Seq[PDeclarationInner]) = _decls = ds ++ _decls`.
func PIdnUseName_PrependDecls(self PIdnUseName, ds []PDeclarationInner) {
    if sourceIdnUseMarked(self){panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn native prependDecls"})}
	self.SetDecls_(rt.Concat(ds, self.Decls_()))
}

// PIdnUseName_NewDecl is `def newDecl(d: PDeclarationInner) = _decls :+= d`.
func PIdnUseName_NewDecl(self PIdnUseName, d PDeclarationInner) {
    if sourceIdnUseMarked(self){if !sourceIdnUseNewDecl(self,d){panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn newDecl"})};return}
	self.SetDecls_(rt.Append(self.Decls_(), d))
}

// PIdnUseName_FilterDecls is `def filterDecls(f: T => Boolean): Boolean = { _filters :+= f; decls.isEmpty }`.
func PIdnUseName_FilterDecls(self PIdnUseName, f func(PDeclarationInner) bool) bool {
    if sourceIdnUseMarked(self){v,k:=sourceIdnUseFilter(self,f);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn filterDecls"})};return v}
	self.setFilters_(rt.Append(self.filters_(), f))
	return len(PIdnUseName_Decls(self)) == 0
}

// idnUseNameIsType is the `case d: T` for a concrete declaration type T.
func idnUseNameIsType[T PDeclarationInner]() func(PDeclarationInner) bool {
	return func(d PDeclarationInner) bool { _, ok := d.(T); return ok }
}

// PNameAnalyserOpaque is `/** Any `PNode` which should be ignored (as well as it's children) by the
// `NameAnalyser`. */ trait PNameAnalyserOpaque extends PNode`.
type PNameAnalyserOpaque interface {
	PNode
	Is_PNameAnalyserOpaque()
}

// PIdnRef is the case class PIdnRef[T <: PDeclarationInner](name: String)(val pos: (Position, Position))
// (implicit val ctag: scala.reflect.ClassTag[T]) extends PIdnUseName[T]. The ClassTag is kept as
// the runtime test `case d: T`, so every construction names the declaration type T.
type PIdnRef struct {
	PNodeBase
	PIdnUseBase
	PIdnUseNameMixin
	name      string
	predicate func(PDeclarationInner) bool
}

func NewPIdnRef[T PDeclarationInner](name string, pos rt.Tuple2[Position, Position]) *PIdnRef {
	return newPIdnRef(name, pos, idnUseNameIsType[T]())
}

// newPIdnRef is PIdnRef(name)(pos)(ctag) with an existing ctag.
func newPIdnRef(name string, pos rt.Tuple2[Position, Position], ctag func(PDeclarationInner) bool) *PIdnRef {
	x := &PIdnRef{name: name, predicate: ctag}
	x.InitPNode(x, pos)
	return x
}
func (*PIdnRef) Is_PIdnRef()              {}
func (*PIdnRef) Is_PIdentifier()          {}
func (*PIdnRef) Is_PLeaf()                {}
func (*PIdnRef) ProductPrefix() string    { return "PIdnRef" }
func (x *PIdnRef) ProductElements() []any { return []any{x.name} }
func (x *PIdnRef) ConstructFrom(args []any) any {
	return newPIdnRef(args[0].(string), rt.As[rt.Tuple2[Position, Position]](args[1]), args[2].(func(PDeclarationInner) bool))
}
func (x *PIdnRef) Name() string    { return x.name }
func (x *PIdnRef) Display() string { return PIdentifier_Display(x) }
func (x *PIdnRef) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (x *PIdnRef) TypePredicate() func(PDeclarationInner) bool { return x.predicate }

// Rename is override def rename(newName: String): PIdnUse = PIdnRef(newName)(pos).
func (x *PIdnRef) Rename(newName string) PIdnUse {
    result:=newPIdnRef(newName,x.Pos(),x.predicate)
    if sourceIdnUseMarked(x){if _,k:=sourceIdnUseFields(x);!k||!sourceInitIdnUse(result){panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn rename"})}}
    return result
}

// Retype is `def retype[U <: PDeclarationInner]()(implicit ctag: ClassTag[U]): PIdnRef[U]`: changes the type of
// declaration which is referenced, preserves all previously added `decls` but discards `filters`.
func PIdnRef_Retype[U PDeclarationInner](x *PIdnRef) *PIdnRef {
    newRef := NewPIdnRef[U](x.name, x.Pos())
    if sourceIdnUseMarked(x){
        o,k:=sourceIdnUseFields(x);if !k||!sourceInitIdnUse(newRef){panic(SourceAnnotationInfoUnavailable{Stage:"actual source idn retype"})}
        // Original assignment of same _decls; fresh filters Nil.
        newRef.sourceNameUse.decls=o.decls
        return newRef
    }
    newRef.SetDecls_(x.Decls_())
	return newRef
}

// Replace is `def replace(n: PNode): Option[PIdnRef[T]] = n match { case n: PIdnUse => Some(PIdnRef(n.name)(n.pos)(ctag));
// case n: PIdnUseExp => Some(PIdnRef(n.name)(n.pos)(ctag)); case _ => None }`.
func (x *PIdnRef) Replace(n PNode) rt.Option[*PIdnRef] {
	switch u := n.(type) {
	case PIdnUse:
		return rt.Some(newPIdnRef(u.Name(), u.Pos(), x.predicate))
	case *PIdnUseExp:
		return rt.Some(newPIdnRef(u.Name(), u.Pos(), x.predicate))
	}
	return rt.None[*PIdnRef]()
}

// GetExtraVals is override def getExtraVals: Seq[Any] = Seq(pos, ctag).
func (x *PIdnRef) GetExtraVals() []any { return []any{x.Pos(), x.predicate} }

func (x *PIdnRef) Decls() []PDeclarationInner { return PIdnUseName_Decls(x) }
func (x *PIdnRef) Decl() rt.Option[PDeclarationInner] {
	return PIdnUseName_Decl(x)
}
func (x *PIdnRef) PrependDecls(ds []PDeclarationInner) { PIdnUseName_PrependDecls(x, ds) }
func (x *PIdnRef) NewDecl(d PDeclarationInner)         { PIdnUseName_NewDecl(x, d) }
func (x *PIdnRef) FilterDecls(f func(PDeclarationInner) bool) bool {
	return PIdnUseName_FilterDecls(x, f)
}

///////////////////////////////////////////////////////////////////////////
// Expressions

// typeSubstitutions are the possible substitutions used for type checking and inference
// The argument types are unified with the (fresh versions of) types  are
// PExp is the trait PExp extends PNode with PDefineBody.
type PExp interface {
	PNode
	PDefineBody
	Is_PExp()
	Brackets() rt.Option[*PGrouped[PExp]]
	SetBrackets(v rt.Option[*PGrouped[PExp]])
	Typ() PType
	SetTyp(v PType)
	TypeSubstitutions() []PTypeSubstitution
	/** Rule out e.g. `Impure && Impure` if `Bool && Bool` is an option (since `Bool <: Impure`). */
	TypeSubsDistinct() []PTypeSubstitution
	ForceSubstitution(ts PTypeSubstitution)
	ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode
}

// PExpBase is the chain base of every class whose main parent is PExp: the vars `brackets` and `typ`.
type PExpBase struct {
    sourceLiteralSubs *sourceLiteralSubstitutionsOwner
    sourceBrackets *sourceParserBracketsOwner
	PNodeBase
	brackets rt.Option[*PGrouped[PExp]]
	typ      PType
}

func (*PExpBase) Is_PExp() {}

// InitPExp is the constructor step of every PExp class: `var brackets = None; var typ: PType = PUnknown()`.
func (b *PExpBase) InitPExp(self any, pos rt.Tuple2[Position, Position]) {
	b.InitPNode(self, pos)
	b.brackets = rt.None[*PGrouped[PExp]]()
    sourceInitParserBrackets(b,self)
	b.typ = NewPUnknown()
}

func (b *PExpBase) Brackets() rt.Option[*PGrouped[PExp]]       { return b.brackets }
func (b *PExpBase) SetBrackets(v rt.Option[*PGrouped[PExp]]) { if b.sourceBrackets!=nil{b.sourceBrackets.invalid=true}; b.brackets = v }
func (b *PExpBase) Typ() PType                                   { return b.typ }
func (b *PExpBase) SetTyp(v PType)                               { b.typ = v }

// PExp_TypeSubsDistinct is `def typeSubsDistinct: Seq[PTypeSubstitution]` of the trait PExp:
//
//	val substitutions = typeSubstitutions
//	if (substitutions.sizeIs <= 1) substitutions.toList
//	else {
//	  val all = substitutions.distinct.zipWithIndex
//	  all.filter { case (sub, i) => all.forall {
//	    case (sup, j) => i == j || !sub.m.forall {
//	      case (name, t) => sup.m.contains(name) && isSubtype(sup.m(name), t)
//	    }
//	  }} map (_._1)
//	}
func PExp_TypeSubsDistinct(self PExp) []PTypeSubstitution {
    if b,k:=sourceLiteralBase(self);k&&b.sourceLiteralSubs!=nil{
        // Original singleton substitutions.sizeIs <= 1 and
        // List.toList retains same exact source list.
        return sourceLiteralSubstitutionsProjection(self)
    }
	substitutions := self.TypeSubstitutions()
	// Fewer than two substitutions have no duplicates to remove. `toList` copies them, because
	// `typeSubstitutions` may be a mutable buffer.
	if len(substitutions) <= 1 {
		return rt.Concat(substitutions)
	}
	all := rt.ZipWithIndex(rt.Distinct(substitutions))
	var out []PTypeSubstitution
	for _, si := range all {
		sub, i := si.F1, si.F2
		keep := true
		for _, sj := range all {
			sup, j := sj.F1, sj.F2
			if i == j {
				continue
			}
			// !sub.m.forall { case (name, t) => sup.m.contains(name) && isSubtype(sup.m(name), t) }
			subForall := true
			sub.M().Foreach(func(name string, t PType) {
				if !(sup.M().Contains(name) && TypeHelper.IsSubtype(sup.M().Get(name).Get(), t)) {
					subForall = false
				}
			})
			if subForall {
				keep = false
				break
			}
		}
		if keep {
			out = append(out, sub)
		}
	}
	return out
}

// PExp_Reformat is the `override def reformat` of the trait PExp. Note: We override the `reformatInner`
// for all expressions here, classes implementing this trait should not override it. Instead, they should
// implement the `reformatExp` method.
func PExp_Reformat(self PExp, ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	// Unfortunately, we cannot just call reformat on exp.brackets, because then we end up in an
	// endless recursion. So instead, we need to add them manually.
	if b, ok := self.Brackets().Unpack(); ok {
		return rt.Concat(b.L().ReformatSuper(ctx, f), self.ReformatExp(ctx, f), b.R().ReformatSuper(ctx, f))
	}
	return self.ReformatExp(ctx, f)
}

// PExp_ReformatExp is `def reformatExp = super.reformat` of the trait PExp.
func PExp_ReformatExp(self PExp, ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return ReformatPrettyPrinter.ReformatSubnodes(self.Subnodes(), REndLineBreakObj.EndLinebreak(self), ctx, f)
}

// PVersionedIdnUseExp is the case class PVersionedIdnUseExp(name: String, version: String, separator: String = "@")
// (val pos: (Position, Position)) extends PIdnUseName[PTypedVarDecl] with PExp.
type PVersionedIdnUseExp struct {
	PExpBase
	PIdnUseBase
	PIdnUseNameMixin
	name          string
	predicate     func(PDeclarationInner) bool
	version       string
	separator     string
	versionedName string
}

// NewPVersionedIdnUseExp: the default `separator: String = "@"` is passed explicitly at every call site.
func NewPVersionedIdnUseExp(name string, version string, separator string, pos rt.Tuple2[Position, Position]) *PVersionedIdnUseExp {
	x := &PVersionedIdnUseExp{name: name, version: version, separator: separator}
	x.InitPExp(x, pos)
	x.versionedName = name + separator + version
    sourceInitLiteralSubstitutions(x)
	// override def ctag = scala.reflect.classTag[PTypedVarDecl]
	x.predicate = idnUseNameIsType[PTypedVarDecl]()
	return x
}
func (*PVersionedIdnUseExp) Is_PIdnUse()           {}
func (*PVersionedIdnUseExp) Is_PIdentifier()       {}
func (*PVersionedIdnUseExp) Is_PDefineBody()       {}
func (*PVersionedIdnUseExp) ProductPrefix() string { return "PVersionedIdnUseExp" }
func (x *PVersionedIdnUseExp) ProductElements() []any {
	return []any{x.name, x.version, x.separator}
}
func (x *PVersionedIdnUseExp) ConstructFrom(args []any) any {
	return NewPVersionedIdnUseExp(args[0].(string), args[1].(string), args[2].(string), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PVersionedIdnUseExp) Name() string    { return x.name }
func (x *PVersionedIdnUseExp) Display() string { return PIdentifier_Display(x) }
func (x *PVersionedIdnUseExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
// ReformatExp is PExp.reformatExp, whose super.reformat is PLeaf.reformat in this class.
func (x *PVersionedIdnUseExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (x *PVersionedIdnUseExp) TypePredicate() func(PDeclarationInner) bool { return x.predicate }

// Rename is override def rename(newName: String) = PVersionedIdnUseExp(newName, version, separator)(pos).
func (x *PVersionedIdnUseExp) Rename(newName string) PIdnUse {
	return NewPVersionedIdnUseExp(newName, x.version, x.separator, x.Pos())
}

// Version is val version: String.
func (x *PVersionedIdnUseExp) Version() string { return x.version }

// Separator is val separator: String.
func (x *PVersionedIdnUseExp) Separator() string { return x.separator }

// VersionedName is val versionedName: String = name + separator + version.
func (x *PVersionedIdnUseExp) VersionedName() string { return x.versionedName }

// TypeSubstitutions is override val typeSubstitutions = List(PTypeSubstitution.id).
func (x *PVersionedIdnUseExp) TypeSubstitutions() []PTypeSubstitution { return sourceLiteralSubstitutionsProjection(x) }

// ForceSubstitution is `def forceSubstitution(ts: PTypeSubstitution) = { typ = typ.substitute(ts); assert(typ.isGround) }`.
func (x *PVersionedIdnUseExp) ForceSubstitution(ts PTypeSubstitution) {
	x.typ = x.typ.Substitute(ts)
	rt.Assert(x.typ.IsGround(), nil)
}

func (x *PVersionedIdnUseExp) Decls() []PDeclarationInner { return PIdnUseName_Decls(x) }
func (x *PVersionedIdnUseExp) Decl() rt.Option[PDeclarationInner] {
	return PIdnUseName_Decl(x)
}
func (x *PVersionedIdnUseExp) PrependDecls(ds []PDeclarationInner) { PIdnUseName_PrependDecls(x, ds) }
func (x *PVersionedIdnUseExp) NewDecl(d PDeclarationInner)         { PIdnUseName_NewDecl(x, d) }
func (x *PVersionedIdnUseExp) FilterDecls(f func(PDeclarationInner) bool) bool {
	return PIdnUseName_FilterDecls(x, f)
}
func (x *PVersionedIdnUseExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }
func (*PVersionedIdnUseExp) Is_PLeaf()                               {}

///////////////////////////////////////////////////////////////////////////
// Variable declarations

// PAnyFormalArgDecl is the trait PAnyFormalArgDecl extends PNode with PUnnamedTypedDeclaration.
type PAnyFormalArgDecl interface {
	PNode
	PUnnamedTypedDeclaration
	Is_PAnyFormalArgDecl()
}

/** The declaration of an argument to a domain function. Not a `PDeclaration` as it will never clash. */
// PDomainFunctionArg is the case class PDomainFunctionArg(name: Option[PIdnDef], c: Option[PSym.Colon], typ: PType)
// (val pos: (Position, Position)) extends PAnyFormalArgDecl.
type PDomainFunctionArg struct {
	PNodeBase
	name rt.Option[*PIdnDef]
	c    rt.Option[*PReserved]
	typ  PType
    sourceDomainArg *sourcePDomainArgOwner
}

func NewPDomainFunctionArg(name rt.Option[*PIdnDef], c rt.Option[*PReserved], typ PType, pos rt.Tuple2[Position, Position]) *PDomainFunctionArg {
	x := &PDomainFunctionArg{name: name, c: c, typ: typ}
	x.InitPNode(x, pos)
	return x
}
func (*PDomainFunctionArg) Is_PAnyFormalArgDecl()     {}
func (*PDomainFunctionArg) Is_PUnnamedTypedDeclaration() {}
func (*PDomainFunctionArg) ProductPrefix() string     { return "PDomainFunctionArg" }
func (x *PDomainFunctionArg) ProductElements() []any {
	return []any{x.name, x.c, x.typ}
}
func (x *PDomainFunctionArg) ConstructFrom(args []any) any {
	return NewPDomainFunctionArg(rt.CastOption[*PIdnDef](args[0]), rt.CastOption[*PReserved](args[1]), rt.As[PType](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PDomainFunctionArg) Name() rt.Option[*PIdnDef] { return x.name }
func (x *PDomainFunctionArg) C() rt.Option[*PReserved]     { return x.c }
func (x *PDomainFunctionArg) Typ() PType                 { return x.typ }

// PDomainFunctionArgObjT is the object PDomainFunctionArg.
type PDomainFunctionArgObjT struct{ _ byte }

var PDomainFunctionArgObj = &PDomainFunctionArgObjT{}

// Apply is `def apply(d: PIdnTypeBinding): PDomainFunctionArg = PDomainFunctionArg(Some(d.idndef), Some(d.c), d.typ)(d.pos)`.
func (*PDomainFunctionArgObjT) Apply(d *PIdnTypeBinding) *PDomainFunctionArg {
	return NewPDomainFunctionArg(rt.Some[*PIdnDef](d.Idndef()), rt.Some[*PReserved](d.C()), d.Typ(), d.Pos())
}

/** Any `var: Type` style binding, only useful during parsing and therefore not a `PNode`. */
// PIdnTypeBinding is the case class PIdnTypeBinding(idndef: PIdnDef, c: PSym.Colon, typ: PType)(val pos: (Position, Position)).
type PIdnTypeBinding struct {
	idndef *PIdnDef
	c      *PReserved
	typ    PType
	pos    rt.Tuple2[Position, Position]
}

func NewPIdnTypeBinding(idndef *PIdnDef, c *PReserved, typ PType, pos rt.Tuple2[Position, Position]) *PIdnTypeBinding {
	return &PIdnTypeBinding{idndef: idndef, c: c, typ: typ, pos: pos}
}
func (*PIdnTypeBinding) ProductPrefix() string    { return "PIdnTypeBinding" }
func (x *PIdnTypeBinding) ProductElements() []any { return []any{x.idndef, x.c, x.typ} }
func (x *PIdnTypeBinding) Idndef() *PIdnDef        { return x.idndef }
func (x *PIdnTypeBinding) C() *PReserved              { return x.c }
func (x *PIdnTypeBinding) Typ() PType              { return x.typ }
func (x *PIdnTypeBinding) Pos() rt.Tuple2[Position, Position] {
	return x.pos
}

/** Anything that can be `PIdnUse`d as an expression (e.g. the receiver of a `PFieldAccess`). */
// PTypedVarDecl is the sealed trait PTypedVarDecl extends PTypedDeclaration with PDeclarationInner.
type PTypedVarDecl interface {
	PTypedDeclaration
	PDeclarationInner
	Is_PTypedVarDecl()
	Idndef() *PIdnDef
	ToIdnUse() *PIdnUseExp
}

// PTypedVarDecl_ToIdnUse is the concrete `def toIdnUse: PIdnUseExp` of the trait PTypedVarDecl:
//
//	val ref = PIdnRef[PTypedVarDecl](idndef.name)(idndef.pos)
//	ref.newDecl(this)
//	val use = PIdnUseExp(ref)
//	use.typ = typ
//	use
func PTypedVarDecl_ToIdnUse(self PTypedVarDecl) *PIdnUseExp {
	ref := NewPIdnRef[PTypedVarDecl](self.Idndef().Name(), self.Idndef().Pos())
	ref.NewDecl(self)
	use := NewPIdnUseExp(ref)
	use.SetTyp(self.Typ())
	return use
}

/** Anything that can be `PIdnUse`d as the target of a `PAssign`. */
// PAssignableVarDecl is the sealed trait PAssignableVarDecl extends PTypedVarDecl.
type PAssignableVarDecl interface {
	PTypedVarDecl
	Is_PAssignableVarDecl()
}

/** Any argument to a method, function or predicate. */
// PFormalArgDecl is the case class PFormalArgDecl(idndef: PIdnDef, c: PSym.Colon, typ: PType)(val pos: (Position, Position))
// extends PAnyFormalArgDecl with PTypedVarDecl with PMemberDeclaration with PMemberUniqueDeclaration.
type PFormalArgDecl struct {
	PNodeBase
	idndef *PIdnDef
	c      *PReserved
	typ    PType
}

func NewPFormalArgDecl(idndef *PIdnDef, c *PReserved, typ PType, pos rt.Tuple2[Position, Position]) *PFormalArgDecl {
	x := &PFormalArgDecl{idndef: idndef, c: c, typ: typ}
	x.InitPNode(x, pos)
	return x
}
func (*PFormalArgDecl) Is_PAnyFormalArgDecl()        {}
func (*PFormalArgDecl) Is_PUnnamedTypedDeclaration() {}
func (*PFormalArgDecl) Is_PTypedDeclaration()        {}
func (*PFormalArgDecl) Is_PDeclarationInner()        {}
func (*PFormalArgDecl) Is_PTypedVarDecl()            {}
func (*PFormalArgDecl) Is_PDeclaration()             {}
func (*PFormalArgDecl) Is_PMemberDeclaration()       {}
func (*PFormalArgDecl) Is_PMemberUniqueDeclaration() {}
func (*PFormalArgDecl) ProductPrefix() string        { return "PFormalArgDecl" }
func (x *PFormalArgDecl) ProductElements() []any     { return []any{x.idndef, x.c, x.typ} }
func (x *PFormalArgDecl) ConstructFrom(args []any) any {
	return NewPFormalArgDecl(rt.As[*PIdnDef](args[0]), rt.As[*PReserved](args[1]), rt.As[PType](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PFormalArgDecl) Idndef() *PIdnDef         { return x.idndef }
func (x *PFormalArgDecl) C() *PReserved               { return x.c }
func (x *PFormalArgDecl) Typ() PType               { return x.typ }
func (x *PFormalArgDecl) ToIdnUse() *PIdnUseExp    { return PTypedVarDecl_ToIdnUse(x) }
func (*PFormalArgDecl) Is_PEntity() {}
func (*PFormalArgDecl) Is_PUniqueDeclaration() {}

// PFormalArgDeclObjT is the object PFormalArgDecl.
type PFormalArgDeclObjT struct{ _ byte }

var PFormalArgDeclObj = &PFormalArgDeclObjT{}

// Apply is `def apply(d: PIdnTypeBinding): PFormalArgDecl = PFormalArgDecl(d.idndef, d.c, d.typ)(d.pos)`.
func (*PFormalArgDeclObjT) Apply(d *PIdnTypeBinding) *PFormalArgDecl {
	return NewPFormalArgDecl(d.Idndef(), d.C(), d.Typ(), d.Pos())
}

/** The return arguments of methods. */
// PFormalReturnDecl is the case class PFormalReturnDecl(idndef: PIdnDef, c: PSym.Colon, typ: PType)(val pos: (Position, Position))
// extends PAssignableVarDecl with PMemberDeclaration with PMemberUniqueDeclaration.
type PFormalReturnDecl struct {
	PNodeBase
	idndef *PIdnDef
	c      *PReserved
	typ    PType
}

func NewPFormalReturnDecl(idndef *PIdnDef, c *PReserved, typ PType, pos rt.Tuple2[Position, Position]) *PFormalReturnDecl {
	x := &PFormalReturnDecl{idndef: idndef, c: c, typ: typ}
	x.InitPNode(x, pos)
	return x
}
func (*PFormalReturnDecl) Is_PUnnamedTypedDeclaration() {}
func (*PFormalReturnDecl) Is_PTypedDeclaration()        {}
func (*PFormalReturnDecl) Is_PDeclarationInner()        {}
func (*PFormalReturnDecl) Is_PTypedVarDecl()            {}
func (*PFormalReturnDecl) Is_PAssignableVarDecl()       {}
func (*PFormalReturnDecl) Is_PDeclaration()             {}
func (*PFormalReturnDecl) Is_PMemberDeclaration()       {}
func (*PFormalReturnDecl) Is_PMemberUniqueDeclaration() {}
func (*PFormalReturnDecl) ProductPrefix() string        { return "PFormalReturnDecl" }
func (x *PFormalReturnDecl) ProductElements() []any     { return []any{x.idndef, x.c, x.typ} }
func (x *PFormalReturnDecl) ConstructFrom(args []any) any {
	return NewPFormalReturnDecl(rt.As[*PIdnDef](args[0]), rt.As[*PReserved](args[1]), rt.As[PType](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PFormalReturnDecl) Idndef() *PIdnDef      { return x.idndef }
func (x *PFormalReturnDecl) C() *PReserved            { return x.c }
func (x *PFormalReturnDecl) Typ() PType            { return x.typ }
func (x *PFormalReturnDecl) ToIdnUse() *PIdnUseExp { return PTypedVarDecl_ToIdnUse(x) }
func (*PFormalReturnDecl) Is_PEntity() {}
func (*PFormalReturnDecl) Is_PUniqueDeclaration() {}

// PFormalReturnDeclObjT is the object PFormalReturnDecl.
type PFormalReturnDeclObjT struct{ _ byte }

var PFormalReturnDeclObj = &PFormalReturnDeclObjT{}

// Apply is `def apply(d: PIdnTypeBinding): PFormalReturnDecl = PFormalReturnDecl(d.idndef, d.c, d.typ)(d.pos)`.
func (*PFormalReturnDeclObjT) Apply(d *PIdnTypeBinding) *PFormalReturnDecl {
	return NewPFormalReturnDecl(d.Idndef(), d.C(), d.Typ(), d.Pos())
}

// PLogicalVarDecl is the case class PLogicalVarDecl(idndef: PIdnDef, c: PSym.Colon, typ: PType)(val pos: (Position, Position))
// extends PTypedVarDecl with PLocalDeclaration with PScopeUniqueDeclaration.
type PLogicalVarDecl struct {
	PNodeBase
	idndef *PIdnDef
	c      *PReserved
	typ    PType
}

func NewPLogicalVarDecl(idndef *PIdnDef, c *PReserved, typ PType, pos rt.Tuple2[Position, Position]) *PLogicalVarDecl {
	x := &PLogicalVarDecl{idndef: idndef, c: c, typ: typ}
	x.InitPNode(x, pos)
	return x
}
func (*PLogicalVarDecl) Is_PUnnamedTypedDeclaration() {}
func (*PLogicalVarDecl) Is_PTypedDeclaration()        {}
func (*PLogicalVarDecl) Is_PDeclarationInner()        {}
func (*PLogicalVarDecl) Is_PTypedVarDecl()            {}
func (*PLogicalVarDecl) Is_PDeclaration()             {}
func (*PLogicalVarDecl) Is_PLocalDeclaration()        {}
func (*PLogicalVarDecl) Is_PScopeUniqueDeclaration()  {}
func (*PLogicalVarDecl) ProductPrefix() string        { return "PLogicalVarDecl" }
func (x *PLogicalVarDecl) ProductElements() []any     { return []any{x.idndef, x.c, x.typ} }
func (x *PLogicalVarDecl) ConstructFrom(args []any) any {
	return NewPLogicalVarDecl(rt.As[*PIdnDef](args[0]), rt.As[*PReserved](args[1]), rt.As[PType](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PLogicalVarDecl) Idndef() *PIdnDef      { return x.idndef }
func (x *PLogicalVarDecl) C() *PReserved            { return x.c }
func (x *PLogicalVarDecl) Typ() PType            { return x.typ }
func (x *PLogicalVarDecl) ToIdnUse() *PIdnUseExp { return PTypedVarDecl_ToIdnUse(x) }
func (*PLogicalVarDecl) Is_PEntity() {}
func (*PLogicalVarDecl) Is_PUniqueDeclaration() {}

// PLogicalVarDeclObjT is the object PLogicalVarDecl.
type PLogicalVarDeclObjT struct{ _ byte }

var PLogicalVarDeclObj = &PLogicalVarDeclObjT{}

// Apply is `def apply(d: PIdnTypeBinding): PLogicalVarDecl = PLogicalVarDecl(d.idndef, d.c, d.typ)(d.pos)`.
func (*PLogicalVarDeclObjT) Apply(d *PIdnTypeBinding) *PLogicalVarDecl {
	return NewPLogicalVarDecl(d.Idndef(), d.C(), d.Typ(), d.Pos())
}

/** Declaration of a local variable. */
// PLocalVarDecl is the case class PLocalVarDecl(idndef: PIdnDef, c: PSym.Colon, typ: PType)(val pos: (Position, Position))
// extends PAssignableVarDecl with PLocalDeclaration with PScopeUniqueDeclaration.
type PLocalVarDecl struct {
	PNodeBase
	idndef *PIdnDef
	c      *PReserved
	typ    PType
}

func NewPLocalVarDecl(idndef *PIdnDef, c *PReserved, typ PType, pos rt.Tuple2[Position, Position]) *PLocalVarDecl {
	x := &PLocalVarDecl{idndef: idndef, c: c, typ: typ}
	x.InitPNode(x, pos)
	return x
}
func (*PLocalVarDecl) Is_PUnnamedTypedDeclaration() {}
func (*PLocalVarDecl) Is_PTypedDeclaration()        {}
func (*PLocalVarDecl) Is_PDeclarationInner()        {}
func (*PLocalVarDecl) Is_PTypedVarDecl()            {}
func (*PLocalVarDecl) Is_PAssignableVarDecl()       {}
func (*PLocalVarDecl) Is_PDeclaration()             {}
func (*PLocalVarDecl) Is_PLocalDeclaration()        {}
func (*PLocalVarDecl) Is_PScopeUniqueDeclaration()  {}
func (*PLocalVarDecl) ProductPrefix() string        { return "PLocalVarDecl" }
func (x *PLocalVarDecl) ProductElements() []any     { return []any{x.idndef, x.c, x.typ} }
func (x *PLocalVarDecl) ConstructFrom(args []any) any {
	return NewPLocalVarDecl(rt.As[*PIdnDef](args[0]), rt.As[*PReserved](args[1]), rt.As[PType](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PLocalVarDecl) Idndef() *PIdnDef      { return x.idndef }
func (x *PLocalVarDecl) C() *PReserved            { return x.c }
func (x *PLocalVarDecl) Typ() PType            { return x.typ }
func (x *PLocalVarDecl) ToIdnUse() *PIdnUseExp { return PTypedVarDecl_ToIdnUse(x) }
func (*PLocalVarDecl) Is_PEntity() {}
func (*PLocalVarDecl) Is_PUniqueDeclaration() {}

// PLocalVarDeclObjT is the object PLocalVarDecl.
type PLocalVarDeclObjT struct{ _ byte }

var PLocalVarDeclObj = &PLocalVarDeclObjT{}

// Apply is `def apply(d: PIdnTypeBinding): PLocalVarDecl = PLocalVarDecl(d.idndef, d.c, d.typ)(d.pos)`.
func (*PLocalVarDeclObjT) Apply(d *PIdnTypeBinding) *PLocalVarDecl {
	return NewPLocalVarDecl(d.Idndef(), d.C(), d.Typ(), d.Pos())
}

// PFieldDecl is the case class PFieldDecl(idndef: PIdnDef, c: PSym.Colon, typ: PType)(val pos: (Position, Position))
// extends PTypedDeclaration with PGlobalDeclaration with PGlobalUniqueDeclaration.
type PFieldDecl struct {
    sourceFieldParent *sourcePFieldParentOwner
	PNodeBase
	idndef *PIdnDef
	c      *PReserved
	typ    PType
	decl   rt.Option[*PFields]
}

func NewPFieldDecl(idndef *PIdnDef, c *PReserved, typ PType, pos rt.Tuple2[Position, Position]) *PFieldDecl {
	x := &PFieldDecl{idndef: idndef, c: c, typ: typ, decl: rt.None[*PFields]()}
	x.InitPNode(x, pos)
	return x
}
func (*PFieldDecl) Is_PUnnamedTypedDeclaration()  {}
func (*PFieldDecl) Is_PTypedDeclaration()         {}
func (*PFieldDecl) Is_PDeclarationInner()         {}
func (*PFieldDecl) Is_PDeclaration()              {}
func (*PFieldDecl) Is_PGlobalDeclaration()        {}
func (*PFieldDecl) Is_PGlobalUniqueDeclaration()  {}
func (*PFieldDecl) Is_PBackwardDeclaration()      {}
func (*PFieldDecl) Is_PAnnotated()                {}
func (*PFieldDecl) ProductPrefix() string         { return "PFieldDecl" }
func (x *PFieldDecl) ProductElements() []any      { return []any{x.idndef, x.c, x.typ} }
func (x *PFieldDecl) ConstructFrom(args []any) any {
	return NewPFieldDecl(rt.As[*PIdnDef](args[0]), rt.As[*PReserved](args[1]), rt.As[PType](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PFieldDecl) Idndef() *PIdnDef           { return x.idndef }
func (x *PFieldDecl) C() *PReserved                 { return x.c }
func (x *PFieldDecl) Typ() PType                 { return x.typ }

// Decl is `var decl: Option[PFields] = None`.
func (x *PFieldDecl) Decl() rt.Option[*PFields] {
    if x.sourceFieldParent!=nil{o,k:=sourcePFieldParent(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PFieldDecl parent"})};return sourcePDelimitedProjection(o.decl)}
    return x.decl
}

// SetDecl is the setter of var decl.
func (x *PFieldDecl) SetDecl(v rt.Option[*PFields]) {
    if x.sourceFieldParent!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PFieldDecl unqualified parent"})}
    x.decl=v
}

// Annotations is `override def annotations = decl.toSeq.flatMap(_.annotations)`.
func (x *PFieldDecl) Annotations() []*PAnnotation {
    if x.sourceFieldParent!=nil{v,k:=sourcePFieldAnnotations(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source field annotations"})};return v.Values()}
	var out []*PAnnotation
	if d, ok := x.decl.Unpack(); ok {
		out = d.Annotations()
	}
	return out
}
func (*PFieldDecl) Is_PEntity()            {}
func (*PFieldDecl) Is_PUniqueDeclaration() {}

// PFieldDeclObjT is the object PFieldDecl.
type PFieldDeclObjT struct{ _ byte }

var PFieldDeclObj = &PFieldDeclObjT{}

// Apply is `def apply(d: PIdnTypeBinding): PFieldDecl = PFieldDecl(d.idndef, d.c, d.typ)(d.pos)`.
func (*PFieldDeclObjT) Apply(d *PIdnTypeBinding) *PFieldDecl {
	return NewPFieldDecl(d.Idndef(), d.C(), d.Typ(), d.Pos())
}

///////////////////////////////////////////////////////////////////////////
// Types

// PType is the trait PType extends PNode. Every concrete member is a package function PType_X(self, ...)
// that dispatches through the receiver.
type PType interface {
	PNode
	Is_PType()
	IsUnknown() bool
	IsValidOrUndeclared() bool
	IsGround() bool
	Substitute(ts PTypeSubstitution) PType
	SubNodes() []PType
	IsPure() bool
	Umbrella() rt.Option[PType]
	//If we add type quantification or any type binders we need to modify this
	FreeTypeVariables() rt.Set[string]
	/** Whether some free type variable of this type satisfies `p`. Unlike [[freeTypeVariables]], this does not build a set. */
	ExistsFreeTypeVariable(p func(string) bool) bool
	freeTypeVariableName() rt.Option[string]
	String() string
}

// PType_IsUnknown is `def isUnknown: Boolean = this.isInstanceOf[PUnknown]`.
func PType_IsUnknown(self PType) bool { _, ok := self.(*PUnknown); return ok }

// PType_IsGround is `def isGround: Boolean = true`.
func PType_IsGround(self PType) bool { return true }

// PType_IsPure is `def isPure: Boolean = true`.
func PType_IsPure(self PType) bool { return true }

// PType_Umbrella is `def umbrella: Option[PType] = None`.
func PType_Umbrella(self PType) rt.Option[PType] { return rt.None[PType]() }

// PType_FreeTypeVariables is `def freeTypeVariables: Set[String] =
// subNodes.flatMap(_.freeTypeVariables).toSet union freeTypeVariableName.toSet`.
func PType_FreeTypeVariables(self PType) rt.Set[string] {
	out := rt.EmptySet[string]()
	for _, n := range self.SubNodes() {
		out = out.Union(n.FreeTypeVariables())
	}
	if name, ok := PType_freeTypeVariableName(self).Unpack(); ok {
		out = out.Plus(name)
	}
	return out
}

// PType_ExistsFreeTypeVariable is `def existsFreeTypeVariable(p: String => Boolean): Boolean =
// freeTypeVariableName.exists(p) || subNodes.exists(_.existsFreeTypeVariable(p))`.
func PType_ExistsFreeTypeVariable(self PType, p func(string) bool) bool {
	if name, ok := PType_freeTypeVariableName(self).Unpack(); ok && p(name) {
		return true
	}
	for _, n := range self.SubNodes() {
		if n.ExistsFreeTypeVariable(p) {
			return true
		}
	}
	return false
}

// PType_freeTypeVariableName is the private `def freeTypeVariableName: Option[String] = this match
// { case pdt: PDomainType if pdt.isTypeVar && PTypeVar.isFreePTVName(pdt.domain.name) => Some(pdt.genericName); case _ => None }`.
func PType_freeTypeVariableName(self PType) rt.Option[string] {
	if pdt, ok := self.(*PDomainType); ok && pdt.IsTypeVar() && PTypeVar.IsFreePTVName(pdt.Domain().Name()) {
		return rt.Some[string](pdt.GenericName())
	}
	return rt.None[string]()
}

// PType_String is `override def toString(): String = this.pretty()`.
func PType_String(self PType) string { return self.Pretty(rt.EmptyPF[PNode, string]()) }

// PPrimitiv is the case class PPrimitiv[T <: PKeywordType](name: PReserved[T])(val pos: (Position, Position) =
// (NoPosition, NoPosition)) extends PType. T is a phantom of the reserved keyword's type and is erased.
type PPrimitiv[T PKeywordType] struct {
	PNodeBase
	name *PReserved
}

func NewPPrimitiv[T PKeywordType](name *PReserved, pos rt.Tuple2[Position, Position]) *PPrimitiv[T] {
	x := &PPrimitiv[T]{name: name}
	x.InitPNode(x, pos)
	return x
}
func (*PPrimitiv[T]) Is_PType()           {}
func (*PPrimitiv[T]) ProductPrefix() string { return "PPrimitiv" }
func (x *PPrimitiv[T]) ProductElements() []any { return []any{x.name} }
func (x *PPrimitiv[T]) ConstructFrom(args []any) any {
	return NewPPrimitiv[T](rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PPrimitiv[T]) Name() *PReserved { return x.name }

// IsValidOrUndeclared is override def isValidOrUndeclared = true.
func (x *PPrimitiv[T]) IsValidOrUndeclared() bool { return true }

// Substitute is override def substitute(ts: PTypeSubstitution): PType = this.
func (x *PPrimitiv[T]) Substitute(ts PTypeSubstitution) PType { return x }

// SubNodes is override val subNodes = Seq().
func (x *PPrimitiv[T]) SubNodes() []PType { return []PType{} }

// Umbrella is override def umbrella: Option[PType] (see the Scala body).
// Umbrella is override def umbrella: Option[PType] = name.rs.asInstanceOf[PKeywordType] match
// { case PKw.Bool => Some(TypeHelper.Impure); case PKw.Rational => Some(TypeHelper.Perm); case _ => None }.
func (x *PPrimitiv[T]) Umbrella() rt.Option[PType] {
	switch x.name.Rs() {
	case BoolObj:
		return rt.Some[PType](TypeHelper.Impure())
	case RationalObj:
		return rt.Some[PType](TypeHelper.Perm())
	}
	return rt.None[PType]()
}

func (x *PPrimitiv[T]) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PPrimitiv[T]) IsGround() bool  { return PType_IsGround(x) }
func (x *PPrimitiv[T]) IsPure() bool    { return PType_IsPure(x) }
func (x *PPrimitiv[T]) FreeTypeVariables() rt.Set[string] {
	return PType_FreeTypeVariables(x)
}
func (x *PPrimitiv[T]) ExistsFreeTypeVariable(p func(string) bool) bool {
	return PType_ExistsFreeTypeVariable(x, p)
}
func (x *PPrimitiv[T]) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PPrimitiv[T]) String() string                           { return PType_String(x) }

// PDomainType is the case class PDomainType(domain: PIdnRef[PTypeDeclaration], args: Option[PDelimited.Comma[PSym.Bracket, PType]])
// (val pos: (Position, Position)) extends PGenericType with HasExtraVars.
type PDomainType struct {
    sourceParsedDomainType *sourceParsedDomainTypeOwner
	PNodeBase
	domain        *PIdnRef
	args          rt.Option[*PGrouped[*PDelimited[PType, *PReserved]]]
	genericName_  string
	typeArguments_ []PType
	kind_         PDomainTypeKinds_Kind
}

func NewPDomainType(domain *PIdnRef, args rt.Option[*PGrouped[*PDelimited[PType, *PReserved]]], pos rt.Tuple2[Position, Position]) *PDomainType {
	x := &PDomainType{domain: domain, args: args}
	x.InitPNode(x, pos)
	// val genericName = domain.name
	x.genericName_ = domain.Name()
	// override val typeArguments = typeArgs
	x.typeArguments_ = x.TypeArgs()
	// var kind: PDomainTypeKinds.Kind = PDomainTypeKinds.Unresolved
	x.kind_ = Unresolved
	return x
}
func (*PDomainType) Is_PType()            {}
func (*PDomainType) Is_PGenericType()     {}
func (*PDomainType) Is_HasExtraVars()     {}
func (*PDomainType) ProductPrefix() string { return "PDomainType" }
func (x *PDomainType) ProductElements() []any { return []any{x.domain, x.args} }
func (x *PDomainType) ConstructFrom(args []any) any {
	return NewPDomainType(rt.As[*PIdnRef](args[0]), rt.CastOption[*PGrouped[*PDelimited[PType, *PReserved]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PDomainType) Domain() *PIdnRef { return x.domain }
func (x *PDomainType) Args() rt.Option[*PGrouped[*PDelimited[PType, *PReserved]]] { return x.args }

// GenericName is val genericName = domain.name.
func (x *PDomainType) GenericName() string { return x.genericName_ }

// TypeArguments is override val typeArguments = typeArgs.
func (x *PDomainType) TypeArguments() []PType {
    if x.sourceParsedDomainType!=nil{v,k:=sourceParsedDomainTypeEager(x,false);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed DomainType eager arguments"})};return v.Values()}
    return x.typeArguments_
}

// Kind is var kind: PDomainTypeKinds.Kind.
func (x *PDomainType) Kind() PDomainTypeKinds_Kind { return x.kind_ }

// SetKind is the setter of var kind.
func (x *PDomainType) SetKind(v PDomainTypeKinds_Kind) { x.kind_ = v }

// SubNodes is override val subNodes = typeArgs.
func (x *PDomainType) SubNodes() []PType {
    if x.sourceParsedDomainType!=nil{v,k:=sourceParsedDomainTypeEager(x,true);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed DomainType eager subNodes"})};return v.Values()}
    return x.TypeArgs()
}

// TypeArgs is `def typeArgs = args.map(_.inner.toSeq).getOrElse(Nil)`.
func (x *PDomainType) TypeArgs() []PType {
    if x.sourceParsedDomainType!=nil{v,k:=sourceParsedDomainTypeArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed DomainType typeArgs"})};return v.Values()}
	if a, ok := x.args.Unpack(); ok {
		return a.Inner().ToSeq()
	}
	return nil
}

/* This class is also used to represent type variables, as they cannot
 * be distinguished syntactically from domain types without generic arguments.
 * For type variables, we have args.length = 0
 */
// IsTypeVar is def isTypeVar = kind == PDomainTypeKinds.TypeVar.
func (x *PDomainType) IsTypeVar() bool { return rt.Same(x.kind_, TypeVarObj) }

// IsValidOrUndeclared is override def isValidOrUndeclared =
// (isTypeVar || kind == PDomainTypeKinds.Domain || kind == PDomainTypeKinds.Undeclared) && typeArgs.forall(_.isValidOrUndeclared).
func (x *PDomainType) IsValidOrUndeclared() bool {
    if x.sourceParsedDomainType!=nil{v,k:=sourceParserPopulatedDomainValid(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed DomainType validity"})};return v}
	if !(x.IsTypeVar() || rt.Same(x.kind_, DomainObj) || rt.Same(x.kind_, Undeclared)) {
		return false
	}
	for _, t := range x.TypeArgs() {
		if !t.IsValidOrUndeclared() {
			return false
		}
	}
	return true
}

// IsResolved is def isResolved = kind != PDomainTypeKinds.Unresolved.
func (x *PDomainType) IsResolved() bool { return !rt.Same(x.kind_, Unresolved) }

// IsUndeclared is def isUndeclared = kind == PDomainTypeKinds.Undeclared.
func (x *PDomainType) IsUndeclared() bool { return rt.Same(x.kind_, Undeclared) }

// IsGround is override def isGround: Boolean = { typeArgs.forall(_.isGround) && (!isTypeVar || !PTypeVar.isFreePTVName(domain.name)) }.
func (x *PDomainType) IsGround() bool {
    if x.sourceParsedDomainType!=nil{v,k:=sourceParserPopulatedDomainGround(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed DomainType ground"})};return v}
	for _, t := range x.TypeArgs() {
		if !t.IsGround() {
			return false
		}
	}
	return !x.IsTypeVar() || !PTypeVar.IsFreePTVName(x.domain.Name())
}

// Substitute is override def substitute(ts: PTypeSubstitution): PType.
func (x *PDomainType) Substitute(ts PTypeSubstitution) PType {
    if x.sourceParsedDomainType!=nil{v,k:=sourceParserSelectedSubstitute(x,ts);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed DomainType substitute"})};return v}
	rt.Require(rt.Same(x.kind_, DomainObj) || rt.Same(x.kind_, TypeVarObj) || rt.Same(x.kind_, Undeclared), nil)
	if x.IsTypeVar() {
		if ts.IsDefinedAt(x.domain.Name()) {
			return ts.Get(x.domain.Name()).Get()
		}
		return x
	}
	typeArgs := x.TypeArgs()
	newArgs := rt.Map1(typeArgs, func(a PType) PType { return a.Substitute(ts) })
	if rt.Equal(typeArgs, newArgs) {
		return x
	}
	r := x.WithTypeArgumentsT(newArgs)
	r.SetKind(DomainObj)
	return r
}

// WithTypeArguments is override def withTypeArguments(s: Seq[PType]): PDomainType =
// if (s.length == 0 && args.isEmpty) this else copy(args = Some(args.get.update(s)))(pos).
func (x *PDomainType) WithTypeArguments(s []PType) PGenericType {
    if x.sourceParsedDomainType!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed DomainType native replacement slice"})}
	if len(s) == 0 && x.args.IsEmpty() {
		return x
	}
	return NewPDomainType(x.domain, rt.Some[*PGrouped[*PDelimited[PType, *PReserved]]](x.args.Get().Update(x.args.Get().Inner().Update(s))), x.Pos())
}

// WithTypeArgumentsT is the narrowed `override def withTypeArguments(s: Seq[PType]): PDomainType` (callers of the
// concrete type use this; the interface member keeps the root result type).
func (x *PDomainType) WithTypeArgumentsT(s []PType) *PDomainType {
	return rt.As[*PDomainType](x.WithTypeArguments(s))
}

// CopyExtraVars is override def copyExtraVars(from: Any): Unit = this.kind = from.asInstanceOf[PDomainType].kind.
func (x *PDomainType) CopyExtraVars(from any) { x.kind_ = from.(*PDomainType).kind_ }

func (x *PDomainType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PDomainType) IsPure() bool    { return PType_IsPure(x) }
func (x *PDomainType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PDomainType) FreeTypeVariables() rt.Set[string] {
	return PType_FreeTypeVariables(x)
}
func (x *PDomainType) ExistsFreeTypeVariable(p func(string) bool) bool {
	return PType_ExistsFreeTypeVariable(x, p)
}
func (x *PDomainType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PDomainType) String() string                           { return PType_String(x) }

// PDomainTypeKinds_Kind is the nested trait PDomainTypeKinds.Kind (the table's flat name `Kind` collides with the cfg
// package object `Kind`, so the qualified spelling is used; reported as a table collision).
type PDomainTypeKinds_Kind interface {
	Is_PDomainTypeKinds_Kind()
}

// UnresolvedT is the nested case object PDomainTypeKinds.Unresolved extends Kind.
type UnresolvedT struct{ _ byte }

var Unresolved = &UnresolvedT{}

func (*UnresolvedT) Is_PDomainTypeKinds_Kind()  {}
func (*UnresolvedT) ProductPrefix() string       { return "Unresolved" }
func (*UnresolvedT) ProductElements() []any      { return nil }

// DomainObjT is the nested case object PDomainTypeKinds.Domain extends Kind.
type DomainObjT struct{ _ byte }

var DomainObj = &DomainObjT{}

func (*DomainObjT) Is_PDomainTypeKinds_Kind()  {}
func (*DomainObjT) ProductPrefix() string       { return "Domain" }
func (*DomainObjT) ProductElements() []any      { return nil }

// TypeVarObjT is the nested case object PDomainTypeKinds.TypeVar extends Kind.
type TypeVarObjT struct{ _ byte }

var TypeVarObj = &TypeVarObjT{}

func (*TypeVarObjT) Is_PDomainTypeKinds_Kind()  {}
func (*TypeVarObjT) ProductPrefix() string       { return "TypeVar" }
func (*TypeVarObjT) ProductElements() []any      { return nil }

// UndeclaredT is the nested case object PDomainTypeKinds.Undeclared extends Kind.
type UndeclaredT struct{ _ byte }

var Undeclared = &UndeclaredT{}

func (*UndeclaredT) Is_PDomainTypeKinds_Kind()  {}
func (*UndeclaredT) ProductPrefix() string       { return "Undeclared" }
func (*UndeclaredT) ProductElements() []any      { return nil }

// PDomainTypeKindsT is the object PDomainTypeKinds.
type PDomainTypeKindsT struct {
	Unresolved *UnresolvedT
	Domain     *DomainObjT
	TypeVar    *TypeVarObjT
	Undeclared *UndeclaredT
}

var PDomainTypeKinds = &PDomainTypeKindsT{
	Unresolved: Unresolved,
	Domain:     DomainObj,
	TypeVar:    TypeVarObj,
	Undeclared: Undeclared,
}

// PTypeVarT is the object PTypeVar.
type PTypeVarT struct{ _ byte }

var PTypeVar = &PTypeVarT{}

// pTypeVarLastIndex is the Scala `private val lastIndex = new AtomicInteger(0)` of the object PTypeVar.
var pTypeVarLastIndex atomic.Int32

// Unapply is `def unapply(pt: PType): Option[String] = pt match { case pdt: PDomainType if pdt.isTypeVar => Some(pdt.domain.name); case _ => None }`.
func (*PTypeVarT) Unapply(pt PType) rt.Option[string] {
    if pdt,ok:=pt.(*PDomainType);ok&&pdt!=nil&&pdt.sourceParsedDomainType!=nil{
        value,known:=sourceParserTypeVarUnapply(pdt);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PTypeVar.unapply"})}
        return sourcePDelimitedProjection(value)
    }
    if pdt, ok := pt.(*PDomainType); ok && pdt.IsTypeVar() {
		return rt.Some[string](pdt.Domain().Name())
	}
	return rt.None[string]()
}

// Apply is `def apply(name: String) = { val t = PDomainType(PIdnRef(name)((NoPosition, NoPosition)), None)((NoPosition, NoPosition));
// t.kind = PDomainTypeKinds.TypeVar; t }`.
func (*PTypeVarT) Apply(name string) *PDomainType {
    return sourceParserTypeVar(name)
}

// Sep is val sep = "#".
func (*PTypeVarT) Sep() string { return "#" }

// DomainNameSep is val domainNameSep = "%".
func (*PTypeVarT) DomainNameSep() string { return "%" }

// IsFreePTVName is def isFreePTVName(s: String) = s.contains(sep).
func (*PTypeVarT) IsFreePTVName(s string) bool { return strings.Contains(s, "#") }

// Fresh is `def fresh(old: PDomainType) = { require(old.isTypeVar); val ind = lastIndex.getAndIncrement();
// val freshName = getFreshName(old.domain.name, ind); PTypeVar(freshName) }`.
func (*PTypeVarT) Fresh(old *PDomainType) *PDomainType {
	rt.Require(old.IsTypeVar(), nil)
	ind := pTypeVarLastIndex.Add(1) - 1
	freshName := PTypeVar.getFreshName(old.Domain().Name(), int(ind))
	return PTypeVar.Apply(freshName)
}

// getFreshName is private def getFreshName(name: String, ind: Int) = name + sep + ind.
func (*PTypeVarT) getFreshName(name string, ind int) string { return name + "#" + rt.Str(ind) }

// FreshTypeSubstitutionPTVs is `def freshTypeSubstitutionPTVs(tvs: Seq[PDomainType]): PTypeRenaming = {
// require(tvs.forall(_.isTypeVar)); freshTypeSubstitution(tvs map (tv => tv.domain.name)) }`.
func (*PTypeVarT) FreshTypeSubstitutionPTVs(tvs []*PDomainType) *PTypeRenaming {
	rt.Require(rt.Forall(tvs, func(tv *PDomainType) bool { return tv.IsTypeVar() }), nil)
	return PTypeVar.FreshTypeSubstitution(rt.Map1(tvs, func(tv *PDomainType) string { return tv.Domain().Name() }), rt.None[string]())
}

// FreshTypeSubstitution is `def freshTypeSubstitution(tvns: Seq[String], domainName: Option[String] = None): PTypeRenaming`
// (the default `domainName = None` is passed explicitly at every call site):
//
//	val ind = lastIndex.getAndIncrement()
//	new PTypeRenaming((tvns map (tv => {
//	  val tvName = domainName match { case Some(dn) => dn + domainNameSep + tv; case None => tv }
//	  tv -> getFreshName(tvName, ind)
//	})).toMap)
func (*PTypeVarT) FreshTypeSubstitution(tvns []string, domainName rt.Option[string]) *PTypeRenaming {
	ind := int(pTypeVarLastIndex.Add(1) - 1)
	pairs := rt.Map1(tvns, func(tv string) rt.Tuple2[string, string] {
		tvName := tv
		if dn, ok := domainName.Unpack(); ok {
			tvName = dn + PTypeVar.DomainNameSep() + tv
		}
		return rt.T2[string, string](tv, PTypeVar.getFreshName(tvName, ind))
	})
	return NewPTypeRenaming(rt.MapOf(pairs...))
}

// PGenericType is the trait PGenericType extends PType.
type PGenericType interface {
	PType
	Is_PGenericType()
	GenericName() string
	TypeArguments() []PType
	WithTypeArguments(s []PType) PGenericType
}

// PGenericType_IsGround is override def isGround = typeArguments.forall(_.isGround).
func PGenericType_IsGround(self PGenericType) bool {
	for _, t := range self.TypeArguments() {
		if !t.IsGround() {
			return false
		}
	}
	return true
}

// PGenericCollectionType is the sealed trait PGenericCollectionType extends PGenericType. Its concrete members
// are the package functions PGenericCollectionType_X(self, ...).
type PGenericCollectionType interface {
	PGenericType
	Is_PGenericCollectionType()
	ElementType() *PGrouped[PType]
	Update(newType PType) PGenericCollectionType
}

// PGenericCollectionType_TypeArguments is override val typeArguments = Seq(elementType.inner).
func PGenericCollectionType_TypeArguments(self PGenericCollectionType) []PType {
	return []PType{self.ElementType().Inner()}
}

// PGenericCollectionType_SubNodes is override val subNodes = Seq(elementType.inner).
func PGenericCollectionType_SubNodes(self PGenericCollectionType) []PType {
	return []PType{self.ElementType().Inner()}
}

// PGenericCollectionType_IsValidOrUndeclared is override def isValidOrUndeclared = typeArguments.forall(_.isValidOrUndeclared).
func PGenericCollectionType_IsValidOrUndeclared(self PGenericCollectionType) bool {
	for _, t := range self.TypeArguments() {
		if !t.IsValidOrUndeclared() {
			return false
		}
	}
	return true
}

// PGenericCollectionType_Substitute is override def substitute(map: PTypeSubstitution) = update(elementType.inner.substitute(map)).
func PGenericCollectionType_Substitute(self PGenericCollectionType, m PTypeSubstitution) PType {
	return self.Update(self.ElementType().Inner().Substitute(m))
}

// PGenericCollectionType_WithTypeArguments is override def withTypeArguments(s: Seq[PType]) = update(s.head).
func PGenericCollectionType_WithTypeArguments(self PGenericCollectionType, s []PType) PGenericType {
	return self.Update(rt.Head(s))
}

// PSeqType is the case class PSeqType(seq: PKw.Seq, elementType: PGrouped[PSym.Bracket, PType])(val pos: (Position, Position))
// extends PType with PGenericCollectionType.
type PSeqType struct {
	PNodeBase
    sourceCollection *sourceParserCollectionOwner
	seq         *PReserved
	elementType *PGrouped[PType]
}

func NewPSeqType(seq *PReserved, elementType *PGrouped[PType], pos rt.Tuple2[Position, Position]) *PSeqType {
	x := &PSeqType{seq: seq, elementType: elementType}
	x.InitPNode(x, pos)
	return x
}
func (*PSeqType) Is_PType()                   {}
func (*PSeqType) Is_PGenericType()            {}
func (*PSeqType) Is_PGenericCollectionType()  {}
func (*PSeqType) ProductPrefix() string       { return "PSeqType" }
func (x *PSeqType) ProductElements() []any    { return []any{x.seq, x.elementType} }
func (x *PSeqType) ConstructFrom(args []any) any {
	return NewPSeqType(rt.As[*PReserved](args[0]), rt.As[*PGrouped[PType]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PSeqType) Seq() *PReserved                  { return x.seq }
func (x *PSeqType) ElementType() *PGrouped[PType]    { return x.elementType }

// GenericName is override val genericName = "Seq".
func (x *PSeqType) GenericName() string { return "Seq" }

// Update is override def update(newType: PType) = copy(elementType = elementType.update(newType))(pos).
func (x *PSeqType) Update(newType PType) PGenericCollectionType {
	return NewPSeqType(x.seq, x.elementType.Update(newType), x.Pos())
}
func (x *PSeqType) TypeArguments() []PType { if x.sourceCollection!=nil{o,k:=sourceParserCollectionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection TypeArguments"})};return o.args.Values()}; return PGenericCollectionType_TypeArguments(x) }
func (x *PSeqType) SubNodes() []PType { if x.sourceCollection!=nil{o,k:=sourceParserCollectionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection SubNodes"})};return o.nodes.Values()}; return PGenericCollectionType_SubNodes(x) }
func (x *PSeqType) IsValidOrUndeclared() bool { return PGenericCollectionType_IsValidOrUndeclared(x) }
func (x *PSeqType) Substitute(m PTypeSubstitution) PType { return PGenericCollectionType_Substitute(x, m) }
func (x *PSeqType) WithTypeArguments(s []PType) PGenericType {
	return PGenericCollectionType_WithTypeArguments(x, s)
}
func (x *PSeqType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PSeqType) IsGround() bool  { return PGenericType_IsGround(x) }
func (x *PSeqType) IsPure() bool    { return PType_IsPure(x) }
func (x *PSeqType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PSeqType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PSeqType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PSeqType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PSeqType) String() string { return PType_String(x) }

// PSetType is the case class PSetType(set: PKw.Set, elementType: PGrouped[PSym.Bracket, PType])(val pos: (Position, Position))
// extends PType with PGenericCollectionType.
type PSetType struct {
	PNodeBase
    sourceCollection *sourceParserCollectionOwner
	set         *PReserved
	elementType *PGrouped[PType]
}

func NewPSetType(set *PReserved, elementType *PGrouped[PType], pos rt.Tuple2[Position, Position]) *PSetType {
	x := &PSetType{set: set, elementType: elementType}
	x.InitPNode(x, pos)
	return x
}
func (*PSetType) Is_PType()                   {}
func (*PSetType) Is_PGenericType()            {}
func (*PSetType) Is_PGenericCollectionType()  {}
func (*PSetType) ProductPrefix() string       { return "PSetType" }
func (x *PSetType) ProductElements() []any    { return []any{x.set, x.elementType} }
func (x *PSetType) ConstructFrom(args []any) any {
	return NewPSetType(rt.As[*PReserved](args[0]), rt.As[*PGrouped[PType]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PSetType) Set() *PReserved                  { return x.set }
func (x *PSetType) ElementType() *PGrouped[PType]    { return x.elementType }

// GenericName is override val genericName = "Set".
func (x *PSetType) GenericName() string { return "Set" }

// Update is override def update(newType: PType) = copy(elementType = elementType.update(newType))(pos).
func (x *PSetType) Update(newType PType) PGenericCollectionType {
	return NewPSetType(x.set, x.elementType.Update(newType), x.Pos())
}
func (x *PSetType) TypeArguments() []PType { if x.sourceCollection!=nil{o,k:=sourceParserCollectionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection TypeArguments"})};return o.args.Values()}; return PGenericCollectionType_TypeArguments(x) }
func (x *PSetType) SubNodes() []PType { if x.sourceCollection!=nil{o,k:=sourceParserCollectionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection SubNodes"})};return o.nodes.Values()}; return PGenericCollectionType_SubNodes(x) }
func (x *PSetType) IsValidOrUndeclared() bool { return PGenericCollectionType_IsValidOrUndeclared(x) }
func (x *PSetType) Substitute(m PTypeSubstitution) PType { return PGenericCollectionType_Substitute(x, m) }
func (x *PSetType) WithTypeArguments(s []PType) PGenericType {
	return PGenericCollectionType_WithTypeArguments(x, s)
}
func (x *PSetType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PSetType) IsGround() bool  { return PGenericType_IsGround(x) }
func (x *PSetType) IsPure() bool    { return PType_IsPure(x) }
func (x *PSetType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PSetType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PSetType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PSetType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PSetType) String() string { return PType_String(x) }

// PMultisetType is the case class PMultisetType(multiset: PKw.Multiset, elementType: PGrouped[PSym.Bracket, PType])
// (val pos: (Position, Position)) extends PType with PGenericCollectionType.
type PMultisetType struct {
	PNodeBase
    sourceCollection *sourceParserCollectionOwner
	multiset    *PReserved
	elementType *PGrouped[PType]
}

func NewPMultisetType(multiset *PReserved, elementType *PGrouped[PType], pos rt.Tuple2[Position, Position]) *PMultisetType {
	x := &PMultisetType{multiset: multiset, elementType: elementType}
	x.InitPNode(x, pos)
	return x
}
func (*PMultisetType) Is_PType()                   {}
func (*PMultisetType) Is_PGenericType()            {}
func (*PMultisetType) Is_PGenericCollectionType()  {}
func (*PMultisetType) ProductPrefix() string       { return "PMultisetType" }
func (x *PMultisetType) ProductElements() []any    { return []any{x.multiset, x.elementType} }
func (x *PMultisetType) ConstructFrom(args []any) any {
	return NewPMultisetType(rt.As[*PReserved](args[0]), rt.As[*PGrouped[PType]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PMultisetType) Multiset() *PReserved      { return x.multiset }
func (x *PMultisetType) ElementType() *PGrouped[PType] { return x.elementType }

// GenericName is override val genericName = "Multiset".
func (x *PMultisetType) GenericName() string { return "Multiset" }

// Update is override def update(newType: PType) = copy(elementType = elementType.update(newType))(pos).
func (x *PMultisetType) Update(newType PType) PGenericCollectionType {
	return NewPMultisetType(x.multiset, x.elementType.Update(newType), x.Pos())
}
func (x *PMultisetType) TypeArguments() []PType { if x.sourceCollection!=nil{o,k:=sourceParserCollectionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection TypeArguments"})};return o.args.Values()}; return PGenericCollectionType_TypeArguments(x) }
func (x *PMultisetType) SubNodes() []PType { if x.sourceCollection!=nil{o,k:=sourceParserCollectionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection SubNodes"})};return o.nodes.Values()}; return PGenericCollectionType_SubNodes(x) }
func (x *PMultisetType) IsValidOrUndeclared() bool { return PGenericCollectionType_IsValidOrUndeclared(x) }
func (x *PMultisetType) Substitute(m PTypeSubstitution) PType { return PGenericCollectionType_Substitute(x, m) }
func (x *PMultisetType) WithTypeArguments(s []PType) PGenericType {
	return PGenericCollectionType_WithTypeArguments(x, s)
}
func (x *PMultisetType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PMultisetType) IsGround() bool  { return PGenericType_IsGround(x) }
func (x *PMultisetType) IsPure() bool    { return PType_IsPure(x) }
func (x *PMultisetType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PMultisetType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PMultisetType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PMultisetType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PMultisetType) String() string { return PType_String(x) }

// PMapType is the case class PMapType(map: PKw.Map, typ: PGrouped[PSym.Bracket, PPairArgument[PType, PType]])
// (val pos: (Position, Position)) extends PType with PGenericType.
type PMapType struct {
	PNodeBase
    sourceCollection *sourceParserCollectionOwner
	map_ *PReserved
	typ  *PGrouped[*PPairArgument[PType, PType]]
}

func NewPMapType(map_ *PReserved, typ *PGrouped[*PPairArgument[PType, PType]], pos rt.Tuple2[Position, Position]) *PMapType {
	x := &PMapType{map_: map_, typ: typ}
	x.InitPNode(x, pos)
	return x
}
func (*PMapType) Is_PType()                 {}
func (*PMapType) Is_PGenericType()          {}
func (*PMapType) ProductPrefix() string     { return "PMapType" }
func (x *PMapType) ProductElements() []any  { return []any{x.map_, x.typ} }
func (x *PMapType) ConstructFrom(args []any) any {
	return NewPMapType(rt.As[*PReserved](args[0]), rt.As[*PGrouped[*PPairArgument[PType, PType]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PMapType) Map() *PReserved { return x.map_ }
func (x *PMapType) Typ() *PGrouped[*PPairArgument[PType, PType]] { return x.typ }

// GenericName is override val genericName = "Map".
func (x *PMapType) GenericName() string { return "Map" }

// KeyType is def keyType = typ.inner.first.
func (x *PMapType) KeyType() PType { return x.typ.Inner().First() }

// ValueType is def valueType = typ.inner.second.
func (x *PMapType) ValueType() PType { return x.typ.Inner().Second() }

// SubNodes is override val subNodes = Seq(keyType, valueType).
func (x *PMapType) SubNodes() []PType { if x.sourceCollection!=nil{o,k:=sourceParserCollectionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection SubNodes"})};return o.nodes.Values()}; return []PType{x.KeyType(), x.ValueType()} }

// TypeArguments is override val typeArguments = Seq(keyType, valueType).
func (x *PMapType) TypeArguments() []PType { if x.sourceCollection!=nil{o,k:=sourceParserCollectionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source collection TypeArguments"})};return o.args.Values()}; return []PType{x.KeyType(), x.ValueType()} }

// IsValidOrUndeclared is override def isValidOrUndeclared = typeArguments.forall(_.isValidOrUndeclared).
func (x *PMapType) IsValidOrUndeclared() bool {
	for _, t := range x.TypeArguments() {
		if !t.IsValidOrUndeclared() {
			return false
		}
	}
	return true
}

// Substitute is override def substitute(map: PTypeSubstitution): PMapType =
// copy(typ = typ.update(PPairArgument(keyType.substitute(map), typ.inner.c, valueType.substitute(map))(typ.inner.pos)))(pos).
func (x *PMapType) Substitute(m PTypeSubstitution) PType {
	return NewPMapType(x.map_, x.typ.Update(NewPPairArgument(x.KeyType().Substitute(m), x.typ.Inner().C(), x.ValueType().Substitute(m), x.typ.Inner().Pos())), x.Pos())
}

// WithTypeArguments is override def withTypeArguments(s: Seq[PType]): PMapType =
// copy(typ = typ.update(PPairArgument(s(0), typ.inner.c, s(1))(typ.inner.pos)))(pos).
func (x *PMapType) WithTypeArguments(s []PType) PGenericType {
	return NewPMapType(x.map_, x.typ.Update(NewPPairArgument(s[0], x.typ.Inner().C(), s[1], x.typ.Inner().Pos())), x.Pos())
}
func (x *PMapType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PMapType) IsGround() bool  { return PGenericType_IsGround(x) }
func (x *PMapType) IsPure() bool    { return PType_IsPure(x) }
func (x *PMapType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PMapType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PMapType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PMapType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PMapType) String() string { return PType_String(x) }

/** Exists temporarily after parsing and is replaced with
 * a real type by macro expansion.
 */
// PMacroType is the case class PMacroType(use: PCall) extends PType.
type PMacroType struct {
	PNodeBase
	use *PCall
}

func NewPMacroType(use *PCall) *PMacroType {
	x := &PMacroType{use: use}
	x.InitPNode(x, use.Pos())
	return x
}
func (*PMacroType) Is_PType()                {}
func (*PMacroType) ProductPrefix() string    { return "PMacroType" }
func (x *PMacroType) ProductElements() []any { return []any{x.use} }
func (x *PMacroType) ConstructFrom(args []any) any { return NewPMacroType(rt.As[*PCall](args[0])) }
func (x *PMacroType) Use() *PCall { return x.use }

// IsValidOrUndeclared is override def isValidOrUndeclared: Boolean = ???.
func (x *PMacroType) IsValidOrUndeclared() bool { panic(rt.NewNotImplementedError("an implementation is missing")) }

// Substitute is override def substitute(ts: PTypeSubstitution): PType = ???.
func (x *PMacroType) Substitute(ts PTypeSubstitution) PType { panic(rt.NewNotImplementedError("an implementation is missing")) }

// SubNodes is override def subNodes: Seq[PType] = ???.
func (x *PMacroType) SubNodes() []PType { panic(rt.NewNotImplementedError("an implementation is missing")) }

func (x *PMacroType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PMacroType) IsGround() bool  { return PType_IsGround(x) }
func (x *PMacroType) IsPure() bool    { return PType_IsPure(x) }
func (x *PMacroType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PMacroType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PMacroType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PMacroType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PMacroType) String() string { return PType_String(x) }

/** Type used for internal nodes (e.g. typing predicate accesses) - should not be
 * the type of any expression whose value is meaningful in the translation.
 */
// PInternalType is the sealed trait PInternalType extends PType: `override val pos = (NoPosition, NoPosition)`,
// `override val subNodes: Seq[PType] = Seq()`, `override def substitute(ts: PTypeSubstitution) = this`.
// Its concrete members are the package functions PInternalType_X(self, ...).
type PInternalType interface {
	PType
	Is_PInternalType()
}

// PInternalType_SubNodes is override val subNodes: Seq[PType] = Seq().
func PInternalType_SubNodes(self PInternalType) []PType { return []PType{} }

// PInternalType_Substitute is override def substitute(ts: PTypeSubstitution) = this.
func PInternalType_Substitute(self PInternalType, ts PTypeSubstitution) PType { return self }

// for resolving if something cannot be typed
// PUnknown is the case class PUnknown() extends PInternalType with PLeaf.
type PUnknown struct {
	PNodeBase
}

func NewPUnknown() *PUnknown {
	x := &PUnknown{}
	x.InitPNode(x, rt.T2[Position, Position](NoPosition, NoPosition))
	return x
}
func (*PUnknown) Is_PType()                 {}
func (*PUnknown) Is_PInternalType()         {}
func (*PUnknown) Is_PLeaf()                 {}
func (*PUnknown) ProductPrefix() string     { return "PUnknown" }
func (*PUnknown) ProductElements() []any    { return nil }
func (*PUnknown) ConstructFrom(args []any) any { return NewPUnknown() }

// IsValidOrUndeclared is override def isValidOrUndeclared = false.
func (x *PUnknown) IsValidOrUndeclared() bool { return false }

// Display is override def display = "<error>".
func (x *PUnknown) Display() string { return "<error>" }
func (x *PUnknown) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (x *PUnknown) SubNodes() []PType { return PInternalType_SubNodes(x) }
func (x *PUnknown) Substitute(ts PTypeSubstitution) PType { return PInternalType_Substitute(x, ts) }
func (x *PUnknown) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PUnknown) IsGround() bool  { return PType_IsGround(x) }
func (x *PUnknown) IsPure() bool    { return PType_IsPure(x) }
func (x *PUnknown) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PUnknown) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PUnknown) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PUnknown) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PUnknown) String() string { return PType_String(x) }

// PBoolImpureType is the case class PBoolImpureType() extends PInternalType with PLeaf.
type PBoolImpureType struct {
	PNodeBase
}

func NewPBoolImpureType() *PBoolImpureType {
	x := &PBoolImpureType{}
	x.InitPNode(x, rt.T2[Position, Position](NoPosition, NoPosition))
	return x
}
func (*PBoolImpureType) Is_PType()                 {}
func (*PBoolImpureType) Is_PInternalType()         {}
func (*PBoolImpureType) Is_PLeaf()                 {}
func (*PBoolImpureType) ProductPrefix() string     { return "PBoolImpureType" }
func (*PBoolImpureType) ProductElements() []any    { return nil }
func (*PBoolImpureType) ConstructFrom(args []any) any { return NewPBoolImpureType() }

// IsValidOrUndeclared is override def isValidOrUndeclared = true.
func (x *PBoolImpureType) IsValidOrUndeclared() bool { return true }

// IsPure is override def isPure: Boolean = false.
func (x *PBoolImpureType) IsPure() bool { return false }

// Display is override def display = "<impure>".
func (x *PBoolImpureType) Display() string { return "<impure>" }
func (x *PBoolImpureType) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (x *PBoolImpureType) SubNodes() []PType { return PInternalType_SubNodes(x) }
func (x *PBoolImpureType) Substitute(ts PTypeSubstitution) PType { return PInternalType_Substitute(x, ts) }
func (x *PBoolImpureType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PBoolImpureType) IsGround() bool  { return PType_IsGround(x) }
func (x *PBoolImpureType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PBoolImpureType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PBoolImpureType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PBoolImpureType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PBoolImpureType) String() string { return PType_String(x) }

// PBoolWandType is the case class PBoolWandType() extends PInternalType with PLeaf.
type PBoolWandType struct {
	PNodeBase
}

func NewPBoolWandType() *PBoolWandType {
	x := &PBoolWandType{}
	x.InitPNode(x, rt.T2[Position, Position](NoPosition, NoPosition))
	return x
}
func (*PBoolWandType) Is_PType()                 {}
func (*PBoolWandType) Is_PInternalType()         {}
func (*PBoolWandType) Is_PLeaf()                 {}
func (*PBoolWandType) ProductPrefix() string     { return "PBoolWandType" }
func (*PBoolWandType) ProductElements() []any    { return nil }
func (*PBoolWandType) ConstructFrom(args []any) any { return NewPBoolWandType() }

// IsValidOrUndeclared is override def isValidOrUndeclared = true.
func (x *PBoolWandType) IsValidOrUndeclared() bool { return true }

// IsPure is override def isPure: Boolean = false.
func (x *PBoolWandType) IsPure() bool { return false }

// Umbrella is override def umbrella: Option[PType] = Some(TypeHelper.Impure).
func (x *PBoolWandType) Umbrella() rt.Option[PType] { return rt.Some[PType](TypeHelper.Impure()) }

// Display is override def display = "<wand>".
func (x *PBoolWandType) Display() string { return "<wand>" }
func (x *PBoolWandType) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (x *PBoolWandType) SubNodes() []PType { return PInternalType_SubNodes(x) }
func (x *PBoolWandType) Substitute(ts PTypeSubstitution) PType { return PInternalType_Substitute(x, ts) }
func (x *PBoolWandType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PBoolWandType) IsGround() bool  { return PType_IsGround(x) }
func (x *PBoolWandType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PBoolWandType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PBoolWandType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PBoolWandType) String() string { return PType_String(x) }

// PBoolPredicateType is the case class PBoolPredicateType() extends PInternalType with PLeaf.
type PBoolPredicateType struct {
	PNodeBase
}

func NewPBoolPredicateType() *PBoolPredicateType {
	x := &PBoolPredicateType{}
	x.InitPNode(x, rt.T2[Position, Position](NoPosition, NoPosition))
	return x
}
func (*PBoolPredicateType) Is_PType()                 {}
func (*PBoolPredicateType) Is_PInternalType()         {}
func (*PBoolPredicateType) Is_PLeaf()                 {}
func (*PBoolPredicateType) ProductPrefix() string     { return "PBoolPredicateType" }
func (*PBoolPredicateType) ProductElements() []any    { return nil }
func (*PBoolPredicateType) ConstructFrom(args []any) any { return NewPBoolPredicateType() }

// IsValidOrUndeclared is override def isValidOrUndeclared = true.
func (x *PBoolPredicateType) IsValidOrUndeclared() bool { return true }

// IsPure is override def isPure: Boolean = false.
func (x *PBoolPredicateType) IsPure() bool { return false }

// Umbrella is override def umbrella: Option[PType] = Some(TypeHelper.Impure).
func (x *PBoolPredicateType) Umbrella() rt.Option[PType] { return rt.Some[PType](TypeHelper.Impure()) }

// Display is override def display = "<predicate>".
func (x *PBoolPredicateType) Display() string { return "<predicate>" }
func (x *PBoolPredicateType) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (x *PBoolPredicateType) SubNodes() []PType { return PInternalType_SubNodes(x) }
func (x *PBoolPredicateType) Substitute(ts PTypeSubstitution) PType { return PInternalType_Substitute(x, ts) }
func (x *PBoolPredicateType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PBoolPredicateType) IsGround() bool  { return PType_IsGround(x) }
func (x *PBoolPredicateType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PBoolPredicateType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PBoolPredicateType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PBoolPredicateType) String() string { return PType_String(x) }

/** The type of a `PIdnUse` which refers to a function. Ensures that we get a
 * typecheck error if we try to use a function as a value.
 */
// PFunctionType is the case class PFunctionType(argTypes: Seq[PType], resultType: PType) extends PInternalType.
type PFunctionType struct {
    sourceFunctionType *sourceParsedFunctionTypeOwner
	PNodeBase
	argTypes   []PType
	resultType PType
	subNodes_  []PType
}

func NewPFunctionType(argTypes []PType, resultType PType) *PFunctionType {
	x := &PFunctionType{argTypes: argTypes, resultType: resultType}
	x.InitPNode(x, rt.T2[Position, Position](NoPosition, NoPosition))
	x.subNodes_ = rt.Concat(argTypes, []PType{resultType})
	return x
}
func (*PFunctionType) Is_PType()             {}
func (*PFunctionType) Is_PInternalType()     {}
func (*PFunctionType) ProductPrefix() string { return "PFunctionType" }
func (x *PFunctionType) ProductElements() []any { return []any{x.argTypes, x.resultType} }
func (x *PFunctionType) ConstructFrom(args []any) any {
	return NewPFunctionType(rt.CastSeq[PType](args[0]), rt.As[PType](args[1]))
}
func (x *PFunctionType) ArgTypes() []PType {
    if x.sourceFunctionType!=nil{o,k:=sourceParsedFunctionTypeFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed FunctionType args"})};return o.args.Values()}
    return x.argTypes
}
func (x *PFunctionType) ResultType() PType   { return x.resultType }

// IsValidOrUndeclared is override def isValidOrUndeclared: Boolean = subNodes.forall(_.isValidOrUndeclared).
func (x *PFunctionType) IsValidOrUndeclared() bool {
	for _, t := range x.SubNodes() {
		if !t.IsValidOrUndeclared() {
			return false
		}
	}
	return true
}

// Substitute is override def substitute(ts: PTypeSubstitution): PFunctionType =
// PFunctionType(argTypes.map(_.substitute(ts)), resultType.substitute(ts)).
func (x *PFunctionType) Substitute(ts PTypeSubstitution) PType {
	return NewPFunctionType(rt.Map1(x.argTypes, func(a PType) PType { return a.Substitute(ts) }), x.resultType.Substitute(ts))
}

// SubNodes is override val subNodes: Seq[PType] = argTypes ++ Seq(resultType).
func (x *PFunctionType) SubNodes() []PType {
    if x.sourceFunctionType!=nil{o,k:=sourceParsedFunctionTypeFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed FunctionType subNodes"})};return o.subNodes.Values()}
    return x.subNodes_
}

// Reformat is the override of PFunctionType:
//
//	val subnodes = Iterator(PDelimited.impliedParenComma(argTypes), PReserved.implied(PSym.Colon), resultType)
//	ReformatPrettyPrinter.reformatSubnodes(subnodes)
func (x *PFunctionType) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	subnodes := []PNode{PDelimitedObj.ImpliedParenComma(x.argTypes), PReservedObj.Implied(Colon), x.resultType}
	return ReformatPrettyPrinter.ReformatSubnodes(subnodes, false, ctx, f)
}
func (x *PFunctionType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PFunctionType) IsGround() bool  { return PType_IsGround(x) }
func (x *PFunctionType) IsPure() bool    { return PType_IsPure(x) }
func (x *PFunctionType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PFunctionType) FreeTypeVariables() rt.Set[string] { return PType_FreeTypeVariables(x) }
func (x *PFunctionType) ExistsFreeTypeVariable(p func(string) bool) bool { return PType_ExistsFreeTypeVariable(x, p) }
func (x *PFunctionType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PFunctionType) String() string { return PType_String(x) }

// PAnnotatedExp is the case class PAnnotatedExp(annotation: PAnnotation, e: PExp)(val pos: (Position, Position)) extends PExp.
type PAnnotatedExp struct {
	PExpBase
	annotation *PAnnotation
	e          PExp
}

func NewPAnnotatedExp(annotation *PAnnotation, e PExp, pos rt.Tuple2[Position, Position]) *PAnnotatedExp {
	x := &PAnnotatedExp{annotation: annotation, e: e}
	x.InitPExp(x, pos)
	return x
}
func (*PAnnotatedExp) Is_PDefineBody()          {}
func (*PAnnotatedExp) ProductPrefix() string    { return "PAnnotatedExp" }
func (x *PAnnotatedExp) ProductElements() []any { return []any{x.annotation, x.e} }
func (x *PAnnotatedExp) ConstructFrom(args []any) any {
	return NewPAnnotatedExp(rt.As[*PAnnotation](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PAnnotatedExp) Annotation() *PAnnotation { return x.annotation }
func (x *PAnnotatedExp) E() PExp                   { return x.e }

// TypeSubstitutions is override def typeSubstitutions: collection.Seq[PTypeSubstitution] = e.typeSubstitutions.
func (x *PAnnotatedExp) TypeSubstitutions() []PTypeSubstitution { return x.e.TypeSubstitutions() }

// ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution): Unit = e.forceSubstitution(ts).
func (x *PAnnotatedExp) ForceSubstitution(ts PTypeSubstitution) { x.e.ForceSubstitution(ts) }

func (x *PAnnotatedExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PAnnotatedExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PAnnotatedExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PSubstitutionMap is the trait PSubstitutionMap[S <: PSubstitutionMap[S]]. The generic `add[T]` is erased
// (its result is the receiver type, recovered by the caller with rt.As).
type PSubstitutionMap interface {
	/** Add a new substitution from `a` to `b`. */
	Add(a PType, b PType, deflt any) rt.Either[rt.Tuple2[PType, PType], any]
	/** Insert a substitution which does not yet exist. Should not be called directly. */
	Insert(name string, t PType) rt.Either[rt.Tuple2[PType, PType], any]
	/** Replace a substitution which already exists. Should not be called directly. */
	Replace(name string, t PType) any
}

/** An internal map which is temporarily used for construction a substitution for an expression before being `collapse`d.
 * Uses two `PTypeSubstitution` maps, one which is the composition of all maps of subexpressions and the other which is for
 * the signature of the current expression (and `canGeneralise`). */
// PTypeSubstitutionInternal is the case class PTypeSubstitutionInternal(m: PTypeSubstitution, added: PTypeSubstitution =
// PTypeSubstitution(Map(), true)) extends PSubstitutionMap[PTypeSubstitutionInternal].
type PTypeSubstitutionInternal struct {
    sourceInternal *sourceParserInternalOwner
	m     PTypeSubstitution
	added PTypeSubstitution
}

// NewPTypeSubstitutionInternal: the default `added: PTypeSubstitution = PTypeSubstitution(Map(), true)` is passed
// explicitly at every call site.
func NewPTypeSubstitutionInternal(m PTypeSubstitution, added PTypeSubstitution) *PTypeSubstitutionInternal {
	x := &PTypeSubstitutionInternal{m: m, added: added}
	// require(!m.canGeneralise && added.canGeneralise)
	rt.Require(!m.CanGeneralise() && added.CanGeneralise(), nil)
	return x
}
func (*PTypeSubstitutionInternal) ProductPrefix() string    { return "PTypeSubstitutionInternal" }
func (x *PTypeSubstitutionInternal) ProductElements() []any { return []any{x.m, x.added} }
func (x *PTypeSubstitutionInternal) ConstructFrom(args []any) any {
	return NewPTypeSubstitutionInternal(rt.As[PTypeSubstitution](args[0]), rt.As[PTypeSubstitution](args[1]))
}
func (x *PTypeSubstitutionInternal) M() PTypeSubstitution     { return x.m }
func (x *PTypeSubstitutionInternal) Added() PTypeSubstitution { return x.added }

// KeySet is def keySet: Set[String] = m.keySet ++ added.keySet.
func (x *PTypeSubstitutionInternal) KeySet() rt.Set[string] {
	return x.m.KeySet().Union(x.added.KeySet())
}

// Get is def get(key: String): Option[PType] = added.get(key).orElse(m.get(key)).
func (x *PTypeSubstitutionInternal) Get(key string) rt.Option[PType] {
	if v, ok := x.added.Get(key).Unpack(); ok {
		return rt.Some[PType](v)
	}
	return x.m.Get(key)
}

// Compose is def compose(other: PTypeSubstitution): Either[(PType, PType), PTypeSubstitutionInternal].
func (x *PTypeSubstitutionInternal) Compose(other PTypeSubstitution) rt.Either[rt.Tuple2[PType, PType], *PTypeSubstitutionInternal] {
	// Composing with an empty substitution changes nothing
	if other.M().IsEmpty() {
		return rt.Right[rt.Tuple2[PType, PType], *PTypeSubstitutionInternal](x)
	}
	sharedKeys := x.m.KeySet().Intersect(other.KeySet())
	// if (sharedKeys.exists(p => this.m.get(p).get != other.get(p).get))
	mismatch := func(p string) bool {
		return !rt.Equal(x.m.Get(p).Get(), other.Get(p).Get())
	}
	if sharedKeys.Exists(mismatch) {
		/* no composed substitution if input substitutions do not match */
		nonMatchingKey := sharedKeys.Find(mismatch).Get()
		return rt.Left[rt.Tuple2[PType, PType], *PTypeSubstitutionInternal](rt.T2[PType, PType](x.m.Get(nonMatchingKey).Get(), other.Get(nonMatchingKey).Get()))
	}
	// val newSub = new PTypeSubstitution(
	//   this.m.map({ case (s: String, pt: PType) => s -> pt.substitute(other) }) ++
	//     other.map({ case (s: String, pt: PType) => s -> pt.substitute(this.m) }))
	var newMap rt.Map[string, PType]
	x.m.M().Foreach(func(s string, pt PType) { newMap = newMap.Updated(s, pt.Substitute(other)) })
	other.M().Foreach(func(s string, pt PType) { newMap = newMap.Updated(s, pt.Substitute(x.m)) })
	newSub := NewPTypeSubstitution(newMap, false)
	return rt.Right[rt.Tuple2[PType, PType], *PTypeSubstitutionInternal](NewPTypeSubstitutionInternal(newSub, x.added))
}

// Insert is override def insert(name: String, t: PType): Either[(PType, PType), PTypeSubstitutionInternal] = {
// val newAdded = added.add(name, t); if (newAdded.toOption.isDefined) Right(PTypeSubstitutionInternal(m, newAdded.toOption.get))
// else Left(newAdded.swap.toOption.get) }.
func (x *PTypeSubstitutionInternal) Insert(name string, t PType) rt.Either[rt.Tuple2[PType, PType], any] {
	newAdded := x.added.Add2(name, t)
	if newAdded.IsRight() {
		return rt.Right[rt.Tuple2[PType, PType], any](NewPTypeSubstitutionInternal(x.m, newAdded.RightGet()))
	}
	return rt.Left[rt.Tuple2[PType, PType], any](newAdded.LeftGet())
}

// Replace is override def replace(name: String, t: PType): PTypeSubstitutionInternal = PTypeSubstitutionInternal(m.replace(name, t), added).
func (x *PTypeSubstitutionInternal) Replace(name string, t PType) any {
	return NewPTypeSubstitutionInternal(rt.As[PTypeSubstitution](x.m.Replace(name, t)), x.added)
}

// Add is the override `def add[T <: PSubstitutionMap[T]](a: PType, b: PType, default: T = this): Either[(PType, PType), T] = m.add(a, b, default)`.
// The expected call sequence is `m.add` -> `this.insert` -> `added.add` -> `added.insert/replace`. We need to call `add` on both
// sub-maps to ensure that we also `add` any generics with the match case of `PGenericType`.
func (x *PTypeSubstitutionInternal) Add(a PType, b PType, deflt any) rt.Either[rt.Tuple2[PType, PType], any] {
	return x.m.Add(a, b, deflt)
}

// Collapse is def collapse: PTypeSubstitution =
// added.m.foldLeft(m)({ case (s, (a, b)) => s.substitute(a, b).insert(a, b.substitute(s)).toOption.get }).
func (x *PTypeSubstitutionInternal) Collapse() PTypeSubstitution {
	s := x.m
	x.added.M().Foreach(func(a string, b PType) {
		s = s.Substitute(a, b).InsertT(a, b.Substitute(s)).RightGet()
	})
	return s
}

/** If `!canGeneralise` this is a substitution map which supports basic add, where we can check if an expression corresponds
 * to some expected type. This is done by calling `add(a, b)` where `a` is the type of the expression and `b` is the expected
 * type of the slot. For example, one might call `add(Int, Bool)` if they see `3 ? ... : ...` and get an error (Left) since `3`
 * is not a subtype of the expected `Bool`.
 *
 * On the other hand if `canGeneralise` is true, then this is a substitution map which supports generalisation. This means that
 * a call to `add(a, b)` is symmetric in `a` and `b`. For example, one might call `add(Wand, Bool)` if they see
 * `... ? ... --* ... : true` (or more likely will have called `add(#T0, Wand)` and `add(#T0, Bool)` where the second call is
 * turned into `add(Wand, Bool)`) where the type is generalised to `Impure` without error.
 */
// PTypeSubstitution is the case class PTypeSubstitution(m: Map[String, PType], canGeneralise: Boolean = false)
// extends PSubstitutionMap[PTypeSubstitution]. Upstream form: extended-class/case.
type PTypeSubstitution interface {
	PSubstitutionMap
	Is_PTypeSubstitution()
	M() rt.Map[string, PType]
	CanGeneralise() bool
	Minus(key string) PTypeSubstitution
	Get(key string) rt.Option[PType]
	plus(kv rt.Tuple2[string, PType]) PTypeSubstitution
	Iterator() []rt.Tuple2[string, PType]
	IsDefinedAt(key string) bool
	KeySet() rt.Set[string]
	Restrict(s rt.Set[string]) PTypeSubstitution
	// InsertT is `insert` with its narrowed result type.
	InsertT(name string, t PType) rt.Either[rt.Tuple2[PType, PType], PTypeSubstitution]
	Contains(key *PDomainType) bool
	Contains2(key string) bool
	Substitute(a string, b PType) PTypeSubstitution
	Times(other PTypeSubstitution) rt.Either[rt.Tuple2[PType, PType], PTypeSubstitution]
	Add2(a string, b PType) rt.Either[rt.Tuple2[PType, PType], PTypeSubstitution]
	Add(a PType, b PType, deflt any) rt.Either[rt.Tuple2[PType, PType], any]
	IsFullyReduced() bool
}

// PTypeSubstitutionBase holds the state and behaviour of PTypeSubstitution.
type PTypeSubstitutionBase struct {
    sourceEmptySubstitution *sourceEmptyTypeSubstitutionOwner
    sourcePositiveSubstitution *sourcePositiveTypeSubstitutionOwner
	rt.SelfHolder
	m             rt.Map[string, PType]
	canGeneralise bool
}

func (*PTypeSubstitutionBase) Is_PTypeSubstitution() {}
func (b *PTypeSubstitutionBase) M() rt.Map[string, PType] { return b.m }
func (b *PTypeSubstitutionBase) CanGeneralise() bool       { return b.canGeneralise }

// PTypeSubstitutionImpl is the concrete struct of the extended class.
type PTypeSubstitutionImpl struct {
	PTypeSubstitutionBase
}

func NewPTypeSubstitution(m rt.Map[string, PType], canGeneralise bool) PTypeSubstitution {
	x := &PTypeSubstitutionImpl{PTypeSubstitutionBase{m: m, canGeneralise: canGeneralise}}
	x.InitSelf(x)
	// require(m.values.forall(_.isValidOrUndeclared), s"Invalid type substitution: $m (${m.map(kv => kv._1 -> kv._2.isValidOrUndeclared)})")
	ok := true
	m.Foreach(func(_ string, pt PType) { if !pt.IsValidOrUndeclared() { ok = false } })
	rt.Require(ok, func() string {
		return "Invalid type substitution: " + m.String() + " (" + pTypeSubstitutionValidity(m) + ")"
	})
	rt.Assert(x.IsFullyReduced(), nil)
	return x
}

// pTypeSubstitutionValidity is the interpolation `${m.map(kv => kv._1 -> kv._2.isValidOrUndeclared)}` of the require message.
func pTypeSubstitutionValidity(m rt.Map[string, PType]) string {
	return m.MapValues(func(v PType) bool { return v.IsValidOrUndeclared() }).String()
}

func (*PTypeSubstitutionImpl) ProductPrefix() string { return "PTypeSubstitution" }
func (x *PTypeSubstitutionImpl) ProductElements() []any { return []any{x.m, x.canGeneralise} }
func (x *PTypeSubstitutionImpl) ConstructFrom(args []any) any {
	return NewPTypeSubstitution(rt.As[rt.Map[string, PType]](args[0]), args[1].(bool))
}

// Insert is override def insert(name: String, t: PType): Either[(PType, PType), PTypeSubstitution] = {
// require(!m.contains(name)); Right(substitute(name, t) + (name -> t)) }.
func (b *PTypeSubstitutionBase) Insert(name string, t PType) rt.Either[rt.Tuple2[PType, PType], any] {
	return rt.Right[rt.Tuple2[PType, PType], any](b.InsertT(name, t).RightGet())
}

// InsertT is the narrowed `override def insert(name: String, t: PType): Either[(PType, PType), PTypeSubstitution]`.
func (b *PTypeSubstitutionBase) InsertT(name string, t PType) rt.Either[rt.Tuple2[PType, PType], PTypeSubstitution] {
	rt.Require(!b.m.Contains(name), nil)
	return rt.Right[rt.Tuple2[PType, PType], PTypeSubstitution](b.Substitute(name, t).plus(rt.T2[string, PType](name, t)))
}

// Replace is override def replace(name: String, t: PType): PTypeSubstitution = {
// assert(m.contains(name) && canGeneralise); PTypeSubstitution(m + (name -> t), canGeneralise) }.
func (b *PTypeSubstitutionBase) Replace(name string, t PType) any {
	return b.ReplaceT(name, t)
}

// ReplaceT is the narrowed `override def replace(name: String, t: PType): PTypeSubstitution`.
func (b *PTypeSubstitutionBase) ReplaceT(name string, t PType) PTypeSubstitution {
	rt.Assert(b.Contains2(name) && b.canGeneralise, nil)
	return NewPTypeSubstitution(b.m.Updated(name, t), b.canGeneralise)
}

// Minus is `def -(key: String) = new PTypeSubstitution(m.-(key), canGeneralise)`.
func (b *PTypeSubstitutionBase) Minus(key string) PTypeSubstitution {
	return NewPTypeSubstitution(b.m.Removed(key), b.canGeneralise)
}

// Get is def get(key: String): Option[PType] = m.get(key).
func (b *PTypeSubstitutionBase) Get(key string) rt.Option[PType] {
    if b.sourcePositiveSubstitution!=nil{
        v,k:=sourcePositiveTypeSubstitutionGet(b,key);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source positive TypeSubstitution.get"})}
        return sourcePDelimitedProjection(v)
    }
    if b.sourceEmptySubstitution!=nil{v,k:=sourceEmptyTypeSubstitutionGet(b,key);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual empty TypeSubstitution get"})};return sourcePDelimitedProjection(v)}
    return b.m.Get(key)
}

// plus is private def +(kv: (String, PType)): PTypeSubstitution = new PTypeSubstitution(m + kv, canGeneralise).
func (b *PTypeSubstitutionBase) plus(kv rt.Tuple2[string, PType]) PTypeSubstitution {
	return NewPTypeSubstitution(b.m.Updated(kv.F1, kv.F2), b.canGeneralise)
}

// Iterator is def iterator: Iterator[(String, PType)] = m.iterator.
func (b *PTypeSubstitutionBase) Iterator() []rt.Tuple2[string, PType] { return b.m.Entries() }

// IsDefinedAt is def isDefinedAt(key: String) = contains(key).
func (b *PTypeSubstitutionBase) IsDefinedAt(key string) bool { return b.Contains2(key) }

// KeySet is def keySet: Set[String] = m.keySet.
func (b *PTypeSubstitutionBase) KeySet() rt.Set[string] { return b.m.KeySet() }

// Restrict is def restrict(s: Set[String]) = PTypeSubstitution(m.filter(s contains _._1), canGeneralise).
func (b *PTypeSubstitutionBase) Restrict(s rt.Set[string]) PTypeSubstitution {
	return NewPTypeSubstitution(b.m.Filter(func(k string, _ PType) bool { return s.Contains(k) }), b.canGeneralise)
}

// Contains is def contains(key: PDomainType): Boolean = contains(key.domain.name).
func (b *PTypeSubstitutionBase) Contains(key *PDomainType) bool { return b.Contains2(key.Domain().Name()) }

// Contains2 is def contains(key: String): Boolean = get(key).nonEmpty.
func (b *PTypeSubstitutionBase) Contains2(key string) bool { return b.Get(key).IsDefined() }

// Substitute is def substitute(a: String, b: PType): PTypeSubstitution = { require(!contains(a), s"Substituting $a -> $b into $this");
// val ts = PTypeSubstitution(Map(a -> b)); PTypeSubstitution(m.map(kv => kv._1 -> kv._2.substitute(ts)), canGeneralise) }.
func (rc *PTypeSubstitutionBase) Substitute(a string, b PType) PTypeSubstitution {
	rt.Require(!rc.Contains2(a), func() string {
		return "Substituting " + a + " -> " + b.String() + " into " + rt.Str(rc.self())
	})
	ts := NewPTypeSubstitution(rt.MapOf(rt.T2[string, PType](a, b)), false)
	res := rt.EmptyMap[string, PType]()
	rc.m.Foreach(func(k string, pt PType) { res = res.Updated(k, pt.Substitute(ts)) })
	return NewPTypeSubstitution(res , rc.canGeneralise)
}

// Times is `def *(other: PTypeSubstitution): Either[(PType, PType), PTypeSubstitution] =
// other.m.foldLeft(Right(this): Either[(PType, PType), PTypeSubstitution])({ case (Right(s), p) => s.add(PTypeVar(p._1), p._2); case (l@Left(_), _) => l })`.
// The following methods all return a type substitution if successful, otherwise a pair containing the expected and the found type.
func (b *PTypeSubstitutionBase) Times(other PTypeSubstitution) rt.Either[rt.Tuple2[PType, PType], PTypeSubstitution] {
	res := rt.Right[rt.Tuple2[PType, PType], PTypeSubstitution](b.self())
	other.M().Foreach(func(p1 string, p2 PType) {
		if res.IsLeft() {
			return
		}
		s := res.RightGet()
		res = pTypeSubstitutionResult(s.Add(PTypeVar.Apply(p1), p2, s))
	})
	return res
}

// Add2 is def add(a: String, b: PType): Either[(PType, PType), PTypeSubstitution] = add(PTypeVar(a), b).
func (rc *PTypeSubstitutionBase) Add2(a string, b PType) rt.Either[rt.Tuple2[PType, PType], PTypeSubstitution] {
	self := rc.self()
	return pTypeSubstitutionResult(self.Add(PTypeVar.Apply(a), b, self))
}

// Add is the override `def add[T <: PSubstitutionMap[T]](a: PType, b: PType, default: T = this): Either[(PType, PType), T]`.
// If `!canGeneralise` then `a` is the type of the expression being used, `b` is the expected type of the slot.
// The result is the `default` value (type T) on success; callers cast with rt.As.
func (rc *PTypeSubstitutionBase) Add(a PType, b PType, deflt any) rt.Either[rt.Tuple2[PType, PType], any] {
	self := rc.self()
	as := a.Substitute(self)
	bs := b.Substitute(self)
	if rt.Equal(as, bs) {
		return rt.Right[rt.Tuple2[PType, PType], any](deflt)
	}
	sup := TypeHelper.CommonSupertype(as, bs)

	// Try to generalise the substitution
	if rc.canGeneralise {
		var generalised rt.Option[any]
		// a match { // The current value in the map (`as`) is less general than the common supertype.
		//   case PTypeVar(name) if PTypeVar.isFreePTVName(name) && sup.isDefined && sup.get != as => ... }
		if name, ok := PTypeVar.Unapply(a).Unpack(); ok && PTypeVar.IsFreePTVName(name) && sup.IsDefined() && !rt.Equal(sup.Get(), as) {
			d := deflt
			if g, ok := generalised.Unpack(); ok {
				d = g
			}
			generalised = rt.Some[any](rt.As[PSubstitutionMap](d).Replace(name, sup.Get()))
		}
		// b match { // The current value in the map (`bs`) is less general than the common supertype.
		//   case PTypeVar(name) if PTypeVar.isFreePTVName(name) && sup.isDefined && sup.get != bs => ... }
		if name, ok := PTypeVar.Unapply(b).Unpack(); ok && PTypeVar.IsFreePTVName(name) && sup.IsDefined() && !rt.Equal(sup.Get(), bs) {
			d := deflt
			if g, ok := generalised.Unpack(); ok {
				d = g
			}
			generalised = rt.Some[any](rt.As[PSubstitutionMap](d).Replace(name, sup.Get()))
		}
		if g, ok := generalised.Unpack(); ok {
			return rt.Right[rt.Tuple2[PType, PType], any](g)
		}
	}
	// Could not generalise
	// (as, bs) match {
	//   // The slot type is more general than the expression type (all is good)
	//   case _ if sup.isDefined && sup.get == bs => Right(default)
	if sup.IsDefined() && rt.Equal(sup.Get(), bs) {
		return rt.Right[rt.Tuple2[PType, PType], any](deflt)
	}
	//   // The already present type is the more general one
	//   case _ if canGeneralise && sup.isDefined && sup.get == as => Right(default)
	if rc.canGeneralise && sup.IsDefined() && rt.Equal(sup.Get(), as) {
		return rt.Right[rt.Tuple2[PType, PType], any](deflt)
	}
	//   case (PTypeVar(name), t) if PTypeVar.isFreePTVName(name) => default.insert(name, t)
	//   case (t, PTypeVar(name)) if PTypeVar.isFreePTVName(name) => default.insert(name, t)
	if name, ok := PTypeVar.Unapply(as).Unpack(); ok && PTypeVar.IsFreePTVName(name) {
		return rt.As[PSubstitutionMap](deflt).Insert(name, bs)
	}
	if name, ok := PTypeVar.Unapply(bs).Unpack(); ok && PTypeVar.IsFreePTVName(name) {
		return rt.As[PSubstitutionMap](deflt).Insert(name, as)
	}
	//   case (gt1: PGenericType, gt2: PGenericType) if gt1.genericName == gt2.genericName => ...
	gt1, ok1 := as.(PGenericType)
	gt2, ok2 := bs.(PGenericType)
	if ok1 && ok2 && gt1.GenericName() == gt2.GenericName() {
		zippedArgs := rt.Zip(gt1.TypeArguments(), gt2.TypeArguments())
		res := rt.Right[rt.Tuple2[PType, PType], any](deflt)
		for _, p := range zippedArgs {
			if res.IsLeft() {
				// case Left((aa, bb)) => Left((aa, bb))
				return res
			}
			sss := res.RightGet()
			r := rt.As[PSubstitutionMap](sss).Add(p.F1, p.F2, sss)
			if r.IsRight() {
				res = r
				continue
			}
			// case l@Left(pair) =>
			pair := r.LeftGet()
			index := -1
			for i, za := range zippedArgs {
				if rt.Equal(za.F1, pair.F1) && rt.Equal(za.F2, pair.F2) {
					index = i
					break
				}
			}
			if index == -1 {
				// case None => l
				return r
			}
			// case Some((_, index)) => val newArgs = zippedArgs.updated(index, pair); val (argsA, argsB) = newArgs.unzip;
			//   Left(gt1.withTypeArguments(argsA), gt1.withTypeArguments(argsB))
			newArgs := rt.Updated(zippedArgs, index, pair)
			argsA, argsB := rt.Unzip(newArgs)
			return rt.Left[rt.Tuple2[PType, PType], any](rt.T2[PType, PType](gt1.WithTypeArguments(argsA), gt1.WithTypeArguments(argsB)))
		}
		return res
	}
	//   case (aa, bb) => Left((aa, bb))
	return rt.Left[rt.Tuple2[PType, PType], any](rt.T2[PType, PType](as, bs))
}

// IsFullyReduced is def isFullyReduced = m.values.forall(pt => !pt.existsFreeTypeVariable(m.contains)).
func (b *PTypeSubstitutionBase) IsFullyReduced() bool {
    if b.sourcePositiveSubstitution!=nil{
        v,k:=sourcePositiveTypeSubstitutionReduced(b);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source positive TypeSubstitution.isFullyReduced"})}
        return v
    }
    if b.sourceEmptySubstitution!=nil{v,k:=sourceEmptyTypeSubstitutionReduced(b);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual empty TypeSubstitution isFullyReduced"})};return v}
	ok := true
	b.m.Foreach(func(_ string, pt PType) {
		if pt.ExistsFreeTypeVariable(b.Contains2) {
			ok = false
		}
	})
	return ok
}

// Equals is the case class equality. PTypeRenaming is a plain subclass and inherits it, so a renaming equals the
// substitution with the same `m` and `canGeneralise`.
func (b *PTypeSubstitutionBase) Equals(that any) bool {
	other, ok := that.(PTypeSubstitution)
	return ok && rt.Equal(b.m, other.M()) && b.canGeneralise == other.CanGeneralise()
}

// self is `this`.
func (b *PTypeSubstitutionBase) self() PTypeSubstitution { return b.Self().(PTypeSubstitution) }

// pTypeSubstitutionResult narrows the result of Add called with a PTypeSubstitution as default.
func pTypeSubstitutionResult(e rt.Either[rt.Tuple2[PType, PType], any]) rt.Either[rt.Tuple2[PType, PType], PTypeSubstitution] {
	if e.IsLeft() {
		return rt.Left[rt.Tuple2[PType, PType], PTypeSubstitution](e.LeftGet())
	}
	return rt.Right[rt.Tuple2[PType, PType]](rt.As[PTypeSubstitution](e.RightGet()))
}

// PTypeSubstitutionObjT is the object PTypeSubstitution.
type PTypeSubstitutionObjT struct{ _ byte }

var PTypeSubstitutionObj = &PTypeSubstitutionObjT{}

// pTypeSubstitutionId is the lazy `val id = new PTypeSubstitution(Seq())`.
var pTypeSubstitutionId = rt.Lazy[PTypeSubstitution]{}

// Id is val id = new PTypeSubstitution(Seq()).
func (*PTypeSubstitutionObjT) Id() PTypeSubstitution {
	return pTypeSubstitutionId.Get(func() PTypeSubstitution {
        x,k:=sourceNewTypeSubstitutionIdentity();if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parser TypeSubstitution id"})}
        return x
    })
}

// Apply is implicit def apply(m: Map[String, PType]): PTypeSubstitution = new PTypeSubstitution(m).
func (*PTypeSubstitutionObjT) Apply(m rt.Map[string, PType]) PTypeSubstitution {
	return NewPTypeSubstitution(m, false)
}

// DefaultType is val defaultType = Int.
func (*PTypeSubstitutionObjT) DefaultType() *PPrimitiv[*IntObjT] { return TypeHelper.Int() }

// PTypeSubstitution_Map is `def map[B](f: ((String, PType)) => B): Seq[B] = m.map(f).toSeq` (generic member, call_form func).
func PTypeSubstitution_Map[B any](self PTypeSubstitution, f func(rt.Tuple2[string, PType]) B) []B {
	return rt.Map1(self.M().Entries(), f)
}

// This is the auxiliary constructor `def this(s: Seq[(String, PType)]) = this(s.toMap)`.
func (*PTypeSubstitutionObjT) This(s []rt.Tuple2[string, PType]) PTypeSubstitution {
	return NewPTypeSubstitution(rt.MapOf(s...), false)
}
// PTypeRenaming is class PTypeRenaming(val mm: Map[String, String]) extends PTypeSubstitution(mm.map(kv => kv._1 -> PTypeVar(kv._2)))).
type PTypeRenaming struct {
    sourceRenaming *sourceParserRenamingOwner
	PTypeSubstitutionImpl
	mm rt.Map[string, string]
}

func NewPTypeRenaming(mm rt.Map[string, string]) *PTypeRenaming {
	sub := rt.EmptyMap[string, PType]()
	mm.Foreach(func(k string, v string) { sub = sub.Updated(k, PTypeVar.Apply(v)) })
	x := &PTypeRenaming{mm: mm}
	x.PTypeSubstitutionImpl.PTypeSubstitutionBase = PTypeSubstitutionBase{m: sub, canGeneralise: false}
	x.InitSelf(x)
	// the require/isFullyReduced assertions of the PTypeSubstitution constructor
	rt.Assert(x.IsFullyReduced(), nil)
	return x
}
// Mm is val mm: Map[String, String].
func (x *PTypeRenaming) Mm() rt.Map[string, string] { return x.mm }

// Plus is def +(kv: (String, String)): PTypeRenaming = new PTypeRenaming(mm + (kv._1 -> kv._2)).
func (x *PTypeRenaming) Plus(kv rt.Tuple2[string, string]) *PTypeRenaming {
	return NewPTypeRenaming(x.mm.Updated(kv.F1, kv.F2))
}

// GetS is def getS(key: String): Option[String] = mm.get(key).
func (x *PTypeRenaming) GetS(key string) rt.Option[string] {
    if x.sourceRenaming!=nil{v,k:=sourceParserRenamingGet(x,key);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PTypeRenaming.getS"})};return sourcePDelimitedProjection(v)}
    return x.mm.Get(key)
}

// Rename is def rename(key: String): String = getS(key) match { case Some(s) => s; case None => key }.
func (x *PTypeRenaming) Rename(key string) string {
    if x.sourceRenaming!=nil{v,k:=sourceParserRenamingName(x,key);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PTypeRenaming.rename"})};return v}
    if v, ok := x.mm.Get(key).Unpack(); ok {
		return v
	}
	return key
}

///////////////////////////////////////////////////////////////////////////
// Operator applications

// POpApp is the trait POpApp extends PExp. Its state (`_typeSubstitutions`) is POpAppMixin and its concrete
// members are the package functions POpApp_X(self, m, ...).
type POpApp interface {
	PExp
	Is_POpApp()
	Args() []PExp
	/** Which `args` must be pure? Enforced at type checking. */
	RequirePure() []PExp
	Signatures() []PTypeSubstitution
	ExtraLocalTypeVariables() rt.Set[*PDomainType]
	LocalScope() rt.Set[*PDomainType]
}

// POpAppMixin is `private val _typeSubstitutions = new scala.collection.mutable.ArrayDeque[PTypeSubstitution]`.
type POpAppMixin struct {
    sourceOp *sourceParserOpOwner
	typeSubstitutions_ *rt.Buffer[PTypeSubstitution]
}

func (*POpAppMixin) Is_POpApp() {}

// InitPOpApp initialises the deque.
func (m *POpAppMixin) InitPOpApp() { m.typeSubstitutions_ = rt.NewBuffer[PTypeSubstitution]() }

// TypeSubstitutions is final override def typeSubstitutions = _typeSubstitutions.
func (m *POpAppMixin) TypeSubstitutions() []PTypeSubstitution { return m.typeSubstitutions_.ToSeq() }

// POpApp_RequirePure is `def requirePure: Seq[PExp] = Nil`.
func POpApp_RequirePure(self POpApp) []PExp { return nil }

// POpApp_ExtraLocalTypeVariables is `def extraLocalTypeVariables: Set[PDomainType] = Set()`.
func POpApp_ExtraLocalTypeVariables(self POpApp) rt.Set[*PDomainType] { return rt.EmptySet[*PDomainType]() }

// POpApp_LocalScope is `def localScope: Set[PDomainType] = extraLocalTypeVariables union Set(POpApp.pRes) union args.indices.map(POpApp.pArg).toSet`.
func POpApp_LocalScope(self POpApp) rt.Set[*PDomainType] {
	s := self.ExtraLocalTypeVariables().Plus(POpAppObj.PRes())
	for i := range self.Args() {
		s = s.Plus(POpAppObj.PArg(i))
	}
	return s
}

// POpApp_ForceSubstitution is `def forceSubstitution(ts: PTypeSubstitution) = { typeSubstitutions.clear(); typeSubstitutions += ts;
// typ = typ.substitute(ts); assert(typ.isGround); args.foreach(_.forceSubstitution(ts)) }`.
func POpApp_ForceSubstitution(self POpApp, m *POpAppMixin, ts PTypeSubstitution) {
    if m.sourceOp!=nil{m.sourceOp.invalid=true} // native projection mutation, not source ring
	m.typeSubstitutions_.Clear()
	m.typeSubstitutions_.Append(ts)
	self.SetTyp(self.Typ().Substitute(ts))
	rt.Assert(self.Typ().IsGround(), nil)
	for _, a := range self.Args() {
		a.ForceSubstitution(ts)
	}
}

// PIdnUseExp is the case class PIdnUseExp(idnref: PIdnRef[PTypedVarDecl]) extends PExp with PAssignTarget.
type PIdnUseExp struct {
	PExpBase
	idnref *PIdnRef
}

func NewPIdnUseExp(idnref *PIdnRef) *PIdnUseExp {
	x := &PIdnUseExp{idnref: idnref}
	x.InitPExp(x, idnref.Pos())
    sourceInitLiteralSubstitutions(x)
	return x
}
func (*PIdnUseExp) Is_PDefineBody()           {}
func (*PIdnUseExp) Is_PAssignTarget()         {}
func (*PIdnUseExp) ProductPrefix() string     { return "PIdnUseExp" }
func (x *PIdnUseExp) ProductElements() []any  { return []any{x.idnref} }
func (x *PIdnUseExp) ConstructFrom(args []any) any { return NewPIdnUseExp(rt.As[*PIdnRef](args[0])) }
func (x *PIdnUseExp) Idnref() *PIdnRef        { return x.idnref }

// Name is def name: String = idnref.name.
func (x *PIdnUseExp) Name() string { return x.idnref.Name() }

// Decl is def decl: Option[PTypedVarDecl] = idnref.decl.
func (x *PIdnUseExp) Decl() rt.Option[PTypedVarDecl] {
    if sourceIdnUseMarked(x.idnref){v,k:=sourcePIdnUseExpDecl(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PIdnUseExp decl"})};return sourcePDelimitedProjection(v)}
	if d, ok := x.idnref.Decl().Unpack(); ok {
		if t, ok := d.(PTypedVarDecl); ok {
			return rt.Some[PTypedVarDecl](t)
		}
	}
	return rt.None[PTypedVarDecl]()
}

/* Should be set during resolving. Intended to preserve information
 * that is needed by the translator.
 */
// TypeSubstitutions is override val typeSubstitutions = List(PTypeSubstitution.id).
func (x *PIdnUseExp) TypeSubstitutions() []PTypeSubstitution { return sourceLiteralSubstitutionsProjection(x) }

// ForceSubstitution is `def forceSubstitution(ts: PTypeSubstitution) = { typ = typ.substitute(ts); assert(typ.isGround) }`.
func (x *PIdnUseExp) ForceSubstitution(ts PTypeSubstitution) {
	x.typ = x.typ.Substitute(ts)
	rt.Assert(x.typ.IsGround(), nil)
}
func (x *PIdnUseExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PIdnUseExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PIdnUseExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// POpAppObjT is the object POpApp.
type POpAppObjT struct{ _ byte }

var POpAppObj = &POpAppObjT{}

// IdPTypeSubstitution is `//type PTypeSubstitution = Map[PDomainType,PType]; val idPTypeSubstitution = Map[PDomainType, PType]()`.
// IdPTypeSubstitution is the Scala `val idPTypeSubstitution = Map[PDomainType, PType]()` of the object POpApp.
var pOpAppIdPTypeSubstitution = rt.EmptyMap[*PDomainType, PType]()

// IdPTypeSubstitution is val idPTypeSubstitution = Map[PDomainType, PType]().
func (*POpAppObjT) IdPTypeSubstitution() rt.Map[*PDomainType, PType] { return pOpAppIdPTypeSubstitution }

// PArgS is `def pArgS(n: Int) = { require(n >= 0); "#T" + n.toString }`.
func (*POpAppObjT) PArgS(n int) string {
	rt.Require(n >= 0, nil)
	return "#T" + rt.Str(n)
}

// PResS is val pResS = "#R".
func (*POpAppObjT) PResS() string { return "#R" }

// PArg is `def pArg(n: Int) = { require(n >= 0); PTypeVar(pArgS(n)) }`.
func (o *POpAppObjT) PArg(n int) *PDomainType {
	rt.Require(n >= 0, nil)
	return PTypeVar.Apply(o.PArgS(n))
}

// PRes is val pRes = PTypeVar(pResS).
func (o *POpAppObjT) PRes() *PDomainType { return PTypeVar.Apply(o.PResS()) }

// PCallLike is the trait PCallLike extends POpApp.
type PCallLike interface {
	POpApp
	Is_PCallLike()
	CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]]
}

// PCallLike_Args is `override def args = callArgs.inner.toSeq`.
func PCallLike_Args(self PCallLike) []PExp { return rt.Up[PExp](self.CallArgs().Inner().ToSeq()) }

// PCall is the case class PCall(idnref: PIdnRef[PCallable], callArgs: PDelimited.Comma[PSym.Paren, PExp],
// typeAnnotated: Option[(PSym.Colon, PType)])(val pos: (Position, Position)) extends PCallLike with PLocationAccess
// with PAccAssertion with PAssignTarget.
type PCall struct {
	PExpBase
	POpAppMixin
    sourceCall *sourcePCallOwner
    sourceCallState *sourceParserCallState
	idnref                 *PIdnRef
	callArgs               *PGrouped[*PDelimited[PExp, *PReserved]]
	typeAnnotated          rt.Option[rt.Tuple2[*PReserved, PType]]
	extraLocalTypeVariables_ rt.Set[*PDomainType]
	domainTypeRenaming     rt.Option[*PTypeRenaming]
	domainSubstitution     rt.Option[PTypeSubstitution]
}

func NewPCall(idnref *PIdnRef, callArgs *PGrouped[*PDelimited[PExp, *PReserved]], typeAnnotated rt.Option[rt.Tuple2[*PReserved, PType]], pos rt.Tuple2[Position, Position]) *PCall {
	x := &PCall{idnref: idnref, callArgs: callArgs, typeAnnotated: typeAnnotated,
		extraLocalTypeVariables_: rt.EmptySet[*PDomainType](), domainTypeRenaming: rt.None[*PTypeRenaming](), domainSubstitution: rt.None[PTypeSubstitution]()}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	return x
}
func (*PCall) Is_PDefineBody()           {}
func (*PCall) Is_POpApp()                {}
func (*PCall) Is_PCallLike()             {}
func (*PCall) Is_PLocationAccess()       {}
func (*PCall) Is_PAccAssertion()         {}
func (*PCall) Is_PAssignTarget()         {}
func (*PCall) ProductPrefix() string     { return "PCall" }
func (x *PCall) ProductElements() []any  { return []any{x.idnref, x.callArgs, x.typeAnnotated} }
func (x *PCall) ConstructFrom(args []any) any {
	return NewPCall(rt.As[*PIdnRef](args[0]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[1]),
		rt.CastOption[rt.Tuple2[*PReserved, PType]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PCall) Idnref() PIdnUse                         { return x.idnref }

// CallableIdnref is the typed accessor for the constructor field `idnref: PIdnRef[PCallable]`.
func (x *PCall) CallableIdnref() *PIdnRef { return x.idnref }
func (x *PCall) CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]]  { return x.callArgs }
func (x *PCall) TypeAnnotated() rt.Option[rt.Tuple2[*PReserved, PType]] { return x.typeAnnotated }
func (x *PCall) Args() []PExp {
    if x.sourceCall!=nil{args,known:=sourcePCallArgs(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall args"})};return args.Values()}
    return PCallLike_Args(x)
}
func (x *PCall) RequirePure() []PExp                     { return POpApp_RequirePure(x) }
func (x *PCall) LocalScope() rt.Set[*PDomainType]        { return POpApp_LocalScope(x) }
func (x *PCall) TypeSubstitutions() []PTypeSubstitution  { return x.POpAppMixin.TypeSubstitutions() }

// Loc is override def loc = this.
func (x *PCall) Loc() PLocationAccess { return x }

// Perm is override def perm = PFullPerm.implied().
func (x *PCall) Perm() PExp {
	return PFullPermObj.Implied()
}

// Signatures is override def signatures: List[PTypeSubstitution] = (funcDecl match { ... }).
func (x *PCall) Signatures() []PTypeSubstitution {
    if x.sourceCall!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall signatures"})};return v.Values()}
	fd, ok := x.FuncDecl().Unpack()
	args := x.Args()
	switch pf := fd.(type) {
	case *PFunction:
		if ok && len(pf.FormalArgs()) == len(args) {
			// List((args.indices.map(i => POpApp.pArgS(i) -> pf.formalArgs(i).typ) :+ (POpApp.pResS -> pf.typ.resultType)).toMap)
			m := rt.EmptyMap[string, PType]()
			for i := range args {
				m = m.Updated(POpAppObj.PArgS(i), pf.FormalArgs()[i].Typ())
			}
			m = m.Updated(POpAppObj.PResS(), pf.ResultType())
			return []PTypeSubstitution{NewPTypeSubstitution(m, false)}
		}
	case *PDomainFunction:
		if dtr, ok2 := x.domainTypeRenaming.Unpack(); ok && ok2 && len(pf.FormalArgs()) == len(args) {
			// List((args.indices.map(i => POpApp.pArgS(i) -> pdf.formalArgs(i).typ.substitute(domainTypeRenaming.get)) :+
			//   (POpApp.pResS -> pdf.typ.resultType.substitute(domainTypeRenaming.get))).toMap)
			m := rt.EmptyMap[string, PType]()
			for i := range args {
				m = m.Updated(POpAppObj.PArgS(i), pf.FormalArgs()[i].Typ().Substitute(dtr))
			}
			m = m.Updated(POpAppObj.PResS(), pf.ResultType().Substitute(dtr))
			return []PTypeSubstitution{NewPTypeSubstitution(m, false)}
		}
	case *PPredicate:
		if ok && len(pf.FormalArgs()) == len(args) {
			// List((args.indices.map(i => POpApp.pArgS(i) -> pp.formalArgs(i).typ) :+ (POpApp.pResS -> pp.resultType)).toMap)
			m := rt.EmptyMap[string, PType]()
			for i := range args {
				m = m.Updated(POpAppObj.PArgS(i), pf.FormalArgs()[i].Typ())
			}
			m = m.Updated(POpAppObj.PResS(), pf.ResultType())
			return []PTypeSubstitution{NewPTypeSubstitution(m, false)}
		}
	}
	// this case is handled in Resolver.scala (- method check) which generates the appropriate error message
	return nil
}

// FuncDecl is def funcDecl: Option[PAnyFunction] = idnref.decl.filter(_.isInstanceOf[PAnyFunction]).map(_.asInstanceOf[PAnyFunction]).
func (x *PCall) FuncDecl() rt.Option[PAnyFunction] {
    if x.sourceCall!=nil{v,k:=sourceParserCallFuncDecl(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall funcDecl"})};return sourcePDelimitedProjection(v)}
	if d, ok := x.CallableIdnref().Decl().Unpack(); ok {
		if f, ok := d.(PAnyFunction); ok {
			return rt.Some[PAnyFunction](f)
		}
	}
	return rt.None[PAnyFunction]()
}

// MethodDecl is def methodDecl: Option[PMethod] = idnref.decl.filter(_.isInstanceOf[PMethod]).map(_.asInstanceOf[PMethod]).
func (x *PCall) MethodDecl() rt.Option[*PMethod] {
    if x.sourceCall!=nil{v,k:=sourceParserCallMethodDecl(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall methodDecl"})};return sourcePDelimitedProjection(v)}
	if d, ok := x.CallableIdnref().Decl().Unpack(); ok {
		if m, ok := d.(*PMethod); ok {
			return rt.Some[*PMethod](m)
		}
	}
	return rt.None[*PMethod]()
}

// ExtraLocalTypeVariables is override def extraLocalTypeVariables = _extraLocalTypeVariables.
func (x *PCall) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return x.extraLocalTypeVariables_ }

// ExtraLocalTypeVariables_ is var _extraLocalTypeVariables: Set[PDomainType] = Set().
func (x *PCall) ExtraLocalTypeVariables_() rt.Set[*PDomainType] { return x.extraLocalTypeVariables_ }

// SetExtraLocalTypeVariables_ is the setter of var _extraLocalTypeVariables.
func (x *PCall) SetExtraLocalTypeVariables_(v rt.Set[*PDomainType]) { if x.sourceCallState!=nil{x.sourceCallState.invalid=true}; x.extraLocalTypeVariables_ = v }

// DomainTypeRenaming is var domainTypeRenaming: Option[PTypeRenaming] = None.
func (x *PCall) DomainTypeRenaming() rt.Option[*PTypeRenaming] { if x.sourceCall!=nil{s,k:=sourceParserCallStateFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall renaming getter"})};return sourcePDelimitedProjection(s.renaming)};return x.domainTypeRenaming }

// SetDomainTypeRenaming is the setter of var domainTypeRenaming.
func (x *PCall) SetDomainTypeRenaming(v rt.Option[*PTypeRenaming]) { if x.sourceCallState!=nil{x.sourceCallState.invalid=true}; x.domainTypeRenaming = v }

// IsDomainFunction is def isDomainFunction = domainTypeRenaming.isDefined.
func (x *PCall) IsDomainFunction() bool { if x.sourceCall!=nil{s,k:=sourceParserCallStateFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall isDomainFunction"})};return s.renaming.IsDefined()}; return x.domainTypeRenaming.IsDefined() }

// IsPredicate is def isPredicate = funcDecl.map(_.isInstanceOf[PPredicate]).getOrElse(false).
func (x *PCall) IsPredicate() bool {
    if x.sourceCall!=nil{v,k:=sourceParserCallIsPredicate(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall isPredicate"})};return v}
	if f, ok := x.FuncDecl().Unpack(); ok {
		_, isP := f.(*PPredicate)
		return isP
	}
	return false
}

// IsMethod is def isMethod = methodDecl.isDefined.
func (x *PCall) IsMethod() bool { return x.MethodDecl().IsDefined() }

// DomainSubstitution is var domainSubstitution: Option[PTypeSubstitution] = None.
func (x *PCall) DomainSubstitution() rt.Option[PTypeSubstitution] { if x.sourceCall!=nil{s,k:=sourceParserCallStateFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall domain substitution getter"})};return sourcePDelimitedProjection(s.domainSub)};return x.domainSubstitution }

// SetDomainSubstitution is the setter of var domainSubstitution.
func (x *PCall) SetDomainSubstitution(v rt.Option[PTypeSubstitution]) { if x.sourceCallState!=nil{x.sourceCallState.invalid=true}; x.domainSubstitution = v }

// ForceSubstitution is override def forceSubstitution(ots: PTypeSubstitution).
func (x *PCall) ForceSubstitution(ots PTypeSubstitution) {
    if x.sourceCall!=nil{
        if !sourceParserOpForce(x,ots){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCall forceSubstitution"})}
        return
    }
    if x.sourceCallState!=nil{x.sourceCallState.invalid=true}
	var ts PTypeSubstitution
	if dtr, ok := x.domainTypeRenaming.Unpack(); ok {
		// val s3 = PTypeSubstitution(dtr.mm.map(kv => kv._1 -> (ots.get(kv._2) match { case Some(pt) => pt; case None => PTypeSubstitution.defaultType })))
		m := rt.EmptyMap[string, PType]()
		dtr.Mm().Foreach(func(k string, v string) {
			if pt, ok := ots.Get(v).Unpack(); ok {
				m = m.Updated(k, pt)
			} else {
				m = m.Updated(k, PTypeSubstitutionObj.DefaultType())
			}
		})
		s3 := NewPTypeSubstitution(m, false)
		rt.Assert(rt.Equal(s3.M().KeySet(), dtr.Mm().KeySet()), nil)
		s3.M().Foreach(func(_ string, pt PType) { rt.Assert(pt.IsGround(), nil) })
		x.domainSubstitution = rt.Some[PTypeSubstitution](s3)
		// dtr.mm.values.foldLeft(ots)((tss, s) => if (tss.contains(s)) tss else tss.add(s, PTypeSubstitution.defaultType).getOrElse(null))
		tss := ots
		for _, s := range dtr.Mm().Values() {
			if !tss.Contains2(s) {
				if r := tss.Add2(s, PTypeSubstitutionObj.DefaultType()); r.IsRight() {
					tss = r.RightGet()
				} else {
					var zero PTypeSubstitution
					tss = zero
				}
			}
		}
		ts = tss
	} else {
		ts = ots
	}
	POpApp_ForceSubstitution(x, &x.POpAppMixin, ts)
}
func (x *PCall) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PCall) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PCall) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }
func (*PCall) Is_PHeapOpApp() {}
func (*PCall) Is_PResourceAccess() {}

// PBinExp is the class PBinExp(val left: PExp, val op: PReserved[PBinaryOp], val right: PExp)(val pos: (Position, Position))
// extends POpApp. Upstream form: extended-class.
type PBinExp interface {
	POpApp
	Is_PBinExp()
	Left() PExp
	Op() *PReserved
	Right() PExp
	CanEqual(that any) bool
	ProductElement(n int) any
	ProductArity() int
	Equals(that any) bool
	HashCode() int32
	String() string
}

// PBinExpBase holds the state and behaviour of PBinExp.
type PBinExpBase struct {
	PExpBase
	POpAppMixin
	left  PExp
	op    *PReserved
	right PExp
}

func (*PBinExpBase) Is_PBinExp()  {}
func (b *PBinExpBase) Is_POpApp() {}
func (b *PBinExpBase) Left() PExp  { return b.left }
func (b *PBinExpBase) Op() *PReserved { return b.op }
func (b *PBinExpBase) Right() PExp { return b.right }

// initPBinExp is the constructor body of PBinExp.
func (b *PBinExpBase) initPBinExp(self any, left PExp, op *PReserved, right PExp, pos rt.Tuple2[Position, Position]) {
	b.left, b.op, b.right = left, op, right
    b.InitPExp(self,pos)
    b.InitPOpApp()
    if sourceParserSupportedBinary(op.Rs()){
        actual,ok:=self.(POpApp);if !ok||!sourceBindParserOp(actual,&b.POpAppMixin,op,0,left,right){panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary args"})}
    }
}

// Args is override val args = Seq(left, right).
func (b *PBinExpBase) Args() []PExp {
    if b.sourceOp!=nil{v,k:=sourceParserOpArgs(b.sourceOp.self);if !k||b.sourceOp.mixin!=&b.POpAppMixin{panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary.args"})};return v.Values()}
    return []PExp{b.left,b.right}
}

// ExtraLocalTypeVariables is override val extraLocalTypeVariables = if (op.rs.isInstanceOf[PCollectionOp]) Set(PCollectionOp.infVar) else Set().
func (b *PBinExpBase) ExtraLocalTypeVariables() rt.Set[*PDomainType] {
    if b.sourceOp!=nil{o,k:=sourceParserOpFields(b.sourceOp.self);if !k||o.mixin!=&b.POpAppMixin{panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary.extra"})};return o.binaryExtraNative}
	if _, ok := b.op.Rs().(PCollectionOp); ok {
		return rt.SetOf[*PDomainType](rt.As[*PDomainType](PCollectionOpObj.InfVar()))
	}
	return rt.EmptySet[*PDomainType]()
}

// RequirePure is override def requirePure = if (op.rs.requirePureArgs) args else Nil.
func (b *PBinExpBase) RequirePure() []PExp {
	if rt.As[POperator](b.op.Rs()).RequirePureArgs() {
		return b.Args()
	}
	return nil
}

// Signatures is override def signatures: List[PTypeSubstitution] = op.rs.signatures.
func (b *PBinExpBase) Signatures() []PTypeSubstitution { if b.sourceOp!=nil{v,k:=sourceParserOpSignatures(b.sourceOp.self);if !k||b.sourceOp.mixin!=&b.POpAppMixin{panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary.signatures"})};return v.Values()};return rt.As[PSignaturesOp](b.op.Rs()).Signatures() }

// CanEqual is override def canEqual(that: Any): Boolean = that.isInstanceOf[PBinExp].
func (b *PBinExpBase) CanEqual(that any) bool { _, ok := that.(PBinExp); return ok }

// ProductElement is override def productElement(n: Int): Any = n match { case 0 => left; case 1 => op; case 2 => right; case _ => throw new IndexOutOfBoundsException }.
func (b *PBinExpBase) ProductElement(n int) any {
	switch n {
	case 0:
		return b.left
	case 1:
		return b.op
	case 2:
		return b.right
	}
	panic(&parseAstIndexOutOfBoundsException{})
}

// ProductArity is override def productArity: Int = 3.
func (b *PBinExpBase) ProductArity() int { return 3 }

// Equals is override def equals(that: Any): Boolean.
func (b *PBinExpBase) Equals(that any) bool {
	if !b.CanEqual(that) {
		return false
	}
	other := that.(PBinExp)
	return rt.Equal(other.Op().Rs().(POperator).Operator(), b.op.Rs().(POperator).Operator()) && rt.Equal(other.Right(), b.right) && rt.Equal(other.Left(), b.left)
}

// HashCode is override def hashCode(): Int = viper.silver.utility.Common.generateHashCode(left, op.rs.operator, right).
func (b *PBinExpBase) HashCode() int32 {
	return Common.GenerateHashCode(b.left, b.op.Rs().(POperator).Operator(), b.right)
}

// String is override def toString(): String = s"PBinExp($left,$op,$right)".
func (b *PBinExpBase) String() string {
	return "PBinExp(" + rt.Str(b.left) + "," + rt.Str(b.op) + "," + rt.Str(b.right) + ")"
}
func (*PBinExpBase) ProductPrefix() string { return "PBinExp" }
func (b *PBinExpBase) ProductElements() []any { return []any{b.left, b.op, b.right} }

// PBinExp_ReformatExp is override def reformatExp = RNode.rg(super.reformatExp).
func PBinExp_ReformatExp(self PExp, ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return RNodeObj.Rg(PExp_ReformatExp(self, ctx, f))
}

// PBinExpImpl is the concrete struct of the extended class.
type PBinExpImpl struct {
	PBinExpBase
}

// NewPBinExp is `def apply(left: PExp, op: PReserved[PBinaryOp], val right: PExp)(pos) = new PBinExp(left, op, right)(pos)`.
func NewPBinExp(left PExp, op *PReserved, right PExp, pos rt.Tuple2[Position, Position]) PBinExp {
	x := &PBinExpImpl{}
	x.initPBinExp(x, left, op, right, pos)
	return x
}
func (x *PBinExpImpl) ConstructFrom(args []any) any {
	return NewPBinExp(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[PExp](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PBinExpImpl) TypeSubstitutions() []PTypeSubstitution { return x.POpAppMixin.TypeSubstitutions() }
func (x *PBinExpImpl) LocalScope() rt.Set[*PDomainType]        { return POpApp_LocalScope(x) }
func (x *PBinExpImpl) ForceSubstitution(ts PTypeSubstitution)  { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PBinExpImpl) Is_PDefineBody()                         {}
func (x *PBinExpImpl) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PBinExpImpl) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PBinExp_ReformatExp(x, ctx, f)
}
func (x *PBinExpImpl) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PBinExpObjT is the object PBinExp.
type PBinExpObjT struct{ _ byte }

var PBinExpObj = &PBinExpObjT{}

// Apply is def apply(left: PExp, op: PReserved[PBinaryOp], right: PExp)(pos: (Position, Position)): PBinExp = new PBinExp(left, op, right)(pos).
func (*PBinExpObjT) Apply(left PExp, op *PReserved, right PExp, pos rt.Tuple2[Position, Position]) PBinExp {
	return NewPBinExp(left, op, right, pos)
}

// Unapply is def unapply(arg: PBinExp): Option[(PExp, PReserved[PBinaryOp], PExp)] = Some(arg.left, arg.op, arg.right).
func (*PBinExpObjT) Unapply(arg PBinExp) rt.Option[rt.Tuple3[PExp, *PReserved, PExp]] {
	return rt.Some[rt.Tuple3[PExp, *PReserved, PExp]](rt.T3[PExp, *PReserved, PExp](arg.Left(), arg.Op(), arg.Right()))
}

// PMagicWandExp is the case class PMagicWandExp(override val left: PExp, wand: PSymOp.Wand, override val right: PExp)
// (override val pos: (Position, Position)) extends PBinExp(left, wand, right)(pos) with PResourceAccess.
type PMagicWandExp struct {
	PBinExpBase
	wand *PReserved
}

func NewPMagicWandExp(left PExp, wand *PReserved, right PExp, pos rt.Tuple2[Position, Position]) *PMagicWandExp {
	x := &PMagicWandExp{wand: wand}
	x.initPBinExp(x, left, wand, right, pos)
	return x
}
func (*PMagicWandExp) Is_PResourceAccess()    {}
func (*PMagicWandExp) Is_PHeapOpApp()         {}
func (*PMagicWandExp) ProductPrefix() string  { return "PMagicWandExp" }
func (x *PMagicWandExp) ProductElements() []any { return []any{x.left, x.wand, x.right} }
func (x *PMagicWandExp) ConstructFrom(args []any) any {
	return NewPMagicWandExp(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[PExp](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}

// Wand is val wand: PSymOp.Wand.
func (x *PMagicWandExp) Wand() *PReserved { return x.wand }
func (x *PMagicWandExp) TypeSubstitutions() []PTypeSubstitution { return x.POpAppMixin.TypeSubstitutions() }
func (x *PMagicWandExp) LocalScope() rt.Set[*PDomainType]        { return POpApp_LocalScope(x) }
func (x *PMagicWandExp) ForceSubstitution(ts PTypeSubstitution)  { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PMagicWandExp) Is_PDefineBody()                         {}
func (x *PMagicWandExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PMagicWandExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PBinExp_ReformatExp(x, ctx, f)
}
func (x *PMagicWandExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PUnExp is the case class PUnExp(op: PReserved[PUnaryOp], exp: PExp)(val pos: (Position, Position)) extends POpApp.
type PUnExp struct {
	PExpBase
	POpAppMixin
	op  *PReserved
	exp PExp
}

func NewPUnExp(op *PReserved, exp PExp, pos rt.Tuple2[Position, Position]) *PUnExp {
    x:=&PUnExp{op:op,exp:exp}
    x.InitPExp(x,pos);x.InitPOpApp()
    if sourceParserSupportedUnary(op.Rs())&&!sourceBindParserOp(x,&x.POpAppMixin,op,1,exp){panic(SourceAnnotationInfoUnavailable{Stage:"actual source unary args/signatures"})}
    return x
}
func (*PUnExp) Is_PDefineBody()           {}
func (*PUnExp) Is_POpApp()                {}
func (*PUnExp) ProductPrefix() string     { return "PUnExp" }
func (x *PUnExp) ProductElements() []any  { return []any{x.op, x.exp} }
func (x *PUnExp) ConstructFrom(args []any) any {
	return NewPUnExp(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PUnExp) Op() *PReserved  { return x.op }
func (x *PUnExp) Exp() PExp       { return x.exp }

// Args is override val args = Seq(exp).
func (x *PUnExp) Args() []PExp {
    if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source unary.args"})};return v.Values()}
    return []PExp{x.exp}
}

// Signatures is override val signatures = op.rs.signatures.
func (x *PUnExp) Signatures() []PTypeSubstitution {
    if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source unary.signatures"})};return v.Values()}
    return rt.As[PSignaturesOp](x.op.Rs()).Signatures()
}

func (x *PUnExp) RequirePure() []PExp                     { return POpApp_RequirePure(x) }
func (x *PUnExp) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PUnExp) LocalScope() rt.Set[*PDomainType]        { return POpApp_LocalScope(x) }
func (x *PUnExp) TypeSubstitutions() []PTypeSubstitution  { return x.POpAppMixin.TypeSubstitutions() }
func (x *PUnExp) ForceSubstitution(ts PTypeSubstitution)  { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PUnExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PUnExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PUnExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PCondExp is the case class PCondExp(cond: PExp, q: PSymOp.Question, thn: PExp, c: PSymOp.Colon, els: PExp)
// (val pos: (Position, Position)) extends POpApp.
type PCondExp struct {
	PExpBase
	POpAppMixin
	cond       PExp
	q          *PReserved
	thn        PExp
	c          *PReserved
	els        PExp
	signatures []PTypeSubstitution
}

func NewPCondExp(cond PExp, q *PReserved, thn PExp, c *PReserved, els PExp, pos rt.Tuple2[Position, Position]) *PCondExp {
	x := &PCondExp{cond: cond, q: q, thn: thn, c: c, els: els}
	x.InitPExp(x, pos)
	x.InitPOpApp()
    // Actual eager args and source signatures val before returning.
    if !sourceBindParserOp(x,&x.POpAppMixin,nil,2,cond,thn,els){panic(SourceAnnotationInfoUnavailable{Stage:"actual source conditional args/signatures"})}
    x.signatures=x.sourceOp.signatures.Values()
    return x
}
func (*PCondExp) Is_PDefineBody()           {}
func (*PCondExp) Is_POpApp()                {}
func (*PCondExp) ProductPrefix() string     { return "PCondExp" }
func (x *PCondExp) ProductElements() []any  { return []any{x.cond, x.q, x.thn, x.c, x.els} }
func (x *PCondExp) ConstructFrom(args []any) any {
	return NewPCondExp(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[PExp](args[2]), rt.As[*PReserved](args[3]), rt.As[PExp](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PCondExp) Cond() PExp  { return x.cond }
func (x *PCondExp) Q() *PReserved { return x.q }
func (x *PCondExp) Thn() PExp   { return x.thn }
func (x *PCondExp) C() *PReserved { return x.c }
func (x *PCondExp) Els() PExp   { return x.els }

// Args is override val args = Seq(cond, thn, els).
func (x *PCondExp) Args() []PExp {
    if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source conditional.args"})};return v.Values()}
    return []PExp{x.cond,x.thn,x.els}
}

// Signatures is val signatures: List[PTypeSubstitution].
func (x *PCondExp) Signatures() []PTypeSubstitution {
    if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source conditional.signatures"})};return v.Values()}
    return x.signatures
}

func (x *PCondExp) RequirePure() []PExp                     { return POpApp_RequirePure(x) }
func (x *PCondExp) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PCondExp) LocalScope() rt.Set[*PDomainType]        { return POpApp_LocalScope(x) }
func (x *PCondExp) TypeSubstitutions() []PTypeSubstitution  { return x.POpAppMixin.TypeSubstitutions() }
func (x *PCondExp) ForceSubstitution(ts PTypeSubstitution)  { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PCondExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PCondExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PCondExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// parseAstIndexOutOfBoundsException is the file-local stand-in for java.lang.IndexOutOfBoundsException, which rt does not declare.
type parseAstIndexOutOfBoundsException struct{ _ byte }

func (e *parseAstIndexOutOfBoundsException) Error() string {
	return "java.lang.IndexOutOfBoundsException"
}

// PSimpleLiteral is the sealed trait PSimpleLiteral extends PExp with the final `typeSubstitutions = Seq(PTypeSubstitution.id)`
// and the empty `forceSubstitution`. Its concrete members are the package functions PSimpleLiteral_X.
type PSimpleLiteral interface {
	PExp
	Is_PSimpleLiteral()
}

// PSimpleLiteral_TypeSubstitutions is override final val typeSubstitutions = Seq(PTypeSubstitution.id).
func PSimpleLiteral_TypeSubstitutions(self PSimpleLiteral) []PTypeSubstitution {
    return sourceLiteralSubstitutionsProjection(self)
}

// PSimpleLiteral_ForceSubstitution is def forceSubstitution(ts: PTypeSubstitution) = {}.
func PSimpleLiteral_ForceSubstitution(self PSimpleLiteral, ts PTypeSubstitution) {}

// PConstantLiteral is the sealed trait PConstantLiteral extends PSimpleLiteral { val keyword: PReserved[PKeywordConstant] }.
type PConstantLiteral interface {
	PSimpleLiteral
	Is_PConstantLiteral()
	Keyword() *PReserved
}

// PIntLit is the case class PIntLit(i: BigInt)(val pos: (Position, Position)) extends PSimpleLiteral with PLeaf.
type PIntLit struct {
	PExpBase
	i *big.Int
}

func NewPIntLit(i *big.Int, pos rt.Tuple2[Position, Position]) *PIntLit {
	x := &PIntLit{i: i}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	x.typ = TypeHelper.Int()
	return x
}
func (*PIntLit) Is_PDefineBody()           {}
func (*PIntLit) Is_PSimpleLiteral()        {}
func (*PIntLit) Is_PLeaf()                 {}
func (*PIntLit) ProductPrefix() string     { return "PIntLit" }
func (x *PIntLit) ProductElements() []any  { return []any{x.i} }
func (x *PIntLit) ConstructFrom(args []any) any {
	return NewPIntLit(rt.As[*big.Int](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PIntLit) I() *big.Int { return x.i }

// Display is override def display = i.toString().
func (x *PIntLit) Display() string { return x.i.String() }
func (x *PIntLit) TypeSubstitutions() []PTypeSubstitution { return PSimpleLiteral_TypeSubstitutions(x) }
func (x *PIntLit) ForceSubstitution(ts PTypeSubstitution)  { PSimpleLiteral_ForceSubstitution(x, ts) }
// Reformat is PLeaf.reformat: PLeaf comes after PExp in the linearization.
func (x *PIntLit) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}
func (x *PIntLit) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PIntLit) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PResultLit is the case class PResultLit(result: PKw.Result)(val pos: (Position, Position)) extends PSimpleLiteral.
type PResultLit struct {
	PExpBase
	result *PReserved
}

func NewPResultLit(result *PReserved, pos rt.Tuple2[Position, Position]) *PResultLit {
	x := &PResultLit{result: result}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	return x
}
func (*PResultLit) Is_PDefineBody()           {}
func (*PResultLit) Is_PSimpleLiteral()        {}
func (*PResultLit) ProductPrefix() string     { return "PResultLit" }
func (x *PResultLit) ProductElements() []any  { return []any{x.result} }
func (x *PResultLit) ConstructFrom(args []any) any {
	return NewPResultLit(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PResultLit) Result() *PReserved { return x.result }
func (x *PResultLit) TypeSubstitutions() []PTypeSubstitution { return PSimpleLiteral_TypeSubstitutions(x) }
func (x *PResultLit) ForceSubstitution(ts PTypeSubstitution)  { PSimpleLiteral_ForceSubstitution(x, ts) }
func (x *PResultLit) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PResultLit) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PResultLit) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PBoolLit is the case class PBoolLit(keyword: PReserved[PKeywordConstant])(val pos: (Position, Position)) extends PConstantLiteral.
type PBoolLit struct {
	PExpBase
	keyword *PReserved
}

func NewPBoolLit(keyword *PReserved, pos rt.Tuple2[Position, Position]) *PBoolLit {
	x := &PBoolLit{keyword: keyword}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	x.typ = TypeHelper.Bool()
	return x
}
func (*PBoolLit) Is_PDefineBody()           {}
func (*PBoolLit) Is_PSimpleLiteral()        {}
func (*PBoolLit) Is_PConstantLiteral()      {}
func (*PBoolLit) ProductPrefix() string     { return "PBoolLit" }
func (x *PBoolLit) ProductElements() []any  { return []any{x.keyword} }
func (x *PBoolLit) ConstructFrom(args []any) any {
	return NewPBoolLit(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PBoolLit) Keyword() *PReserved { return x.keyword }

// B is def b: Boolean = keyword.rs.keyword match { case PKw.True.keyword => true; case PKw.False.keyword => false }.
func (x *PBoolLit) B() bool {
	switch rt.As[PKeyword](x.keyword.Rs()).Keyword() {
	case True.Keyword():
		return true
	case False.Keyword():
		return false
	}
	panic(rt.NewMatchError(rt.As[PKeyword](x.keyword.Rs()).Keyword()))
}
func (x *PBoolLit) TypeSubstitutions() []PTypeSubstitution { return PSimpleLiteral_TypeSubstitutions(x) }
func (x *PBoolLit) ForceSubstitution(ts PTypeSubstitution)  { PSimpleLiteral_ForceSubstitution(x, ts) }
func (x *PBoolLit) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PBoolLit) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PBoolLit) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PNullLit is the case class PNullLit(keyword: PKw.Null)(val pos: (Position, Position)) extends PConstantLiteral.
type PNullLit struct {
	PExpBase
	keyword *PReserved
}

func NewPNullLit(keyword *PReserved, pos rt.Tuple2[Position, Position]) *PNullLit {
	x := &PNullLit{keyword: keyword}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	x.typ = TypeHelper.Ref()
	return x
}
func (*PNullLit) Is_PDefineBody()           {}
func (*PNullLit) Is_PSimpleLiteral()        {}
func (*PNullLit) Is_PConstantLiteral()      {}
func (*PNullLit) ProductPrefix() string     { return "PNullLit" }
func (x *PNullLit) ProductElements() []any  { return []any{x.keyword} }
func (x *PNullLit) ConstructFrom(args []any) any {
	return NewPNullLit(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PNullLit) Keyword() *PReserved { return x.keyword }
func (x *PNullLit) TypeSubstitutions() []PTypeSubstitution { return PSimpleLiteral_TypeSubstitutions(x) }
func (x *PNullLit) ForceSubstitution(ts PTypeSubstitution)  { PSimpleLiteral_ForceSubstitution(x, ts) }
func (x *PNullLit) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PNullLit) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PNullLit) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PHeapOpApp is the sealed trait PHeapOpApp extends POpApp.
type PHeapOpApp interface {
	POpApp
	Is_PHeapOpApp()
}

// PResourceAccess is the sealed trait PResourceAccess extends PHeapOpApp.
type PResourceAccess interface {
	PHeapOpApp
	Is_PResourceAccess()
}

// PLocationAccess is the trait PLocationAccess extends PResourceAccess { def idnref: PIdnUse }.
type PLocationAccess interface {
	PResourceAccess
	Is_PLocationAccess()
	Idnref() PIdnUse
}

// PFieldAccess is the case class PFieldAccess(rcv: PExp, dot: PSymOp.Dot, idnref: PIdnRef[PFieldDecl])(val pos: (Position, Position))
// extends PLocationAccess with PAssignTarget.
type PFieldAccess struct {
	PExpBase
	POpAppMixin
	rcv    PExp
	dot    *PReserved
	idnref *PIdnRef
}

func NewPFieldAccess(rcv PExp,dot *PReserved,idnref *PIdnRef,pos rt.Tuple2[Position,Position])*PFieldAccess{
    x:=&PFieldAccess{rcv:rcv,dot:dot,idnref:idnref}
    x.InitPExp(x,pos);x.InitPOpApp()
    if !sourceBindParserOp(x,&x.POpAppMixin,dot,3,rcv){panic(SourceAnnotationInfoUnavailable{Stage:"actual source field args"})}
    return x
}
func (*PFieldAccess) Is_PDefineBody()           {}
func (*PFieldAccess) Is_POpApp()                {}
func (*PFieldAccess) Is_PHeapOpApp()            {}
func (*PFieldAccess) Is_PResourceAccess()       {}
func (*PFieldAccess) Is_PLocationAccess()       {}
func (*PFieldAccess) Is_PAssignTarget()         {}
func (*PFieldAccess) ProductPrefix() string     { return "PFieldAccess" }
func (x *PFieldAccess) ProductElements() []any  { return []any{x.rcv, x.dot, x.idnref} }
func (x *PFieldAccess) ConstructFrom(args []any) any {
	return NewPFieldAccess(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[*PIdnRef](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PFieldAccess) Rcv() PExp    { return x.rcv }
func (x *PFieldAccess) Dot() *PReserved { return x.dot }

// Idnref is def idnref: PIdnUse.
func (x *PFieldAccess) Idnref() PIdnUse { return x.idnref }

// FieldIdnref is the typed accessor for the constructor field `idnref: PIdnRef[PFieldDecl]`.
func (x *PFieldAccess) FieldIdnref() *PIdnRef { return x.idnref }

// Args is override final val args = Seq(rcv).
func (x *PFieldAccess) Args() []PExp{
    if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source field.args"})};return v.Values()}
    return []PExp{x.rcv}
}

// Signatures is override def signatures = idnref.decl match {
// case Some(f: PFieldDecl) if f.typ.isValidOrUndeclared && rcv.typ.isValidOrUndeclared => List(Map(POpApp.pArgS(0) -> Ref, POpApp.pResS -> f.typ));
// case _ => List() }.
func (x *PFieldAccess) Signatures() []PTypeSubstitution {
	if d, ok := x.idnref.Decl().Unpack(); ok {
		if f, ok := d.(*PFieldDecl); ok && f.Typ().IsValidOrUndeclared() && x.rcv.Typ().IsValidOrUndeclared() {
			return []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(
				rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.Ref()),
				rt.T2[string, PType](POpAppObj.PResS(), f.Typ()),
			))}
		}
	}
	return []PTypeSubstitution{}
}

func (x *PFieldAccess) RequirePure() []PExp                            { return POpApp_RequirePure(x) }
func (x *PFieldAccess) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PFieldAccess) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PFieldAccess) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PFieldAccess) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PFieldAccess) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PFieldAccess) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PFieldAccess) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PUnfolding is the case class PUnfolding(unfolding: PKwOp.Unfolding, acc: PAccAssertion, in: PKwOp.In, exp: PExp)
// (val pos: (Position, Position)) extends PHeapOpApp.
type PUnfolding struct {
	PExpBase
	POpAppMixin
	unfolding *PReserved
	acc       PAccAssertion
	in        *PReserved
	exp       PExp
}

func NewPUnfolding(unfolding *PReserved, acc PAccAssertion, in *PReserved, exp PExp, pos rt.Tuple2[Position, Position]) *PUnfolding {
	x := &PUnfolding{unfolding: unfolding, acc: acc, in: in, exp: exp}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	return x
}
func (*PUnfolding) Is_PDefineBody()           {}
func (*PUnfolding) Is_POpApp()                {}
func (*PUnfolding) Is_PHeapOpApp()            {}
func (*PUnfolding) ProductPrefix() string     { return "PUnfolding" }
func (x *PUnfolding) ProductElements() []any  { return []any{x.unfolding, x.acc, x.in, x.exp} }
func (x *PUnfolding) ConstructFrom(args []any) any {
	return NewPUnfolding(rt.As[*PReserved](args[0]), rt.As[PAccAssertion](args[1]), rt.As[*PReserved](args[2]), rt.As[PExp](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PUnfolding) Unfolding() *PReserved { return x.unfolding }
func (x *PUnfolding) Acc() PAccAssertion     { return x.acc }
func (x *PUnfolding) In() *PReserved         { return x.in }
func (x *PUnfolding) Exp() PExp              { return x.exp }

// Args is override val args = Seq(acc, exp).
func (x *PUnfolding) Args() []PExp { return []PExp{x.acc, x.exp} }

// Signatures is override val signatures: List[PTypeSubstitution] = List(Map(POpApp.pArgS(0) -> Predicate, POpApp.pResS -> POpApp.pArg(1))).
func (x *PUnfolding) Signatures() []PTypeSubstitution {
	return []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(
		rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.Predicate()),
		rt.T2[string, PType](POpAppObj.PResS(), POpAppObj.PArg(1)),
	))}
}
func (x *PUnfolding) RequirePure() []PExp                            { return POpApp_RequirePure(x) }
func (x *PUnfolding) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PUnfolding) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PUnfolding) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PUnfolding) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PUnfolding) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PUnfolding) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PUnfolding) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PApplying is the case class PApplying(applying: PKwOp.Applying, wand: PExp, in: PKwOp.In, exp: PExp)
// (val pos: (Position, Position)) extends PHeapOpApp.
type PApplying struct {
	PExpBase
	POpAppMixin
	applying *PReserved
	wand     PExp
	in       *PReserved
	exp      PExp
}

func NewPApplying(applying *PReserved, wand PExp, in *PReserved, exp PExp, pos rt.Tuple2[Position, Position]) *PApplying {
	x := &PApplying{applying: applying, wand: wand, in: in, exp: exp}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	return x
}
func (*PApplying) Is_PDefineBody()           {}
func (*PApplying) Is_POpApp()                {}
func (*PApplying) Is_PHeapOpApp()            {}
func (*PApplying) ProductPrefix() string     { return "PApplying" }
func (x *PApplying) ProductElements() []any  { return []any{x.applying, x.wand, x.in, x.exp} }
func (x *PApplying) ConstructFrom(args []any) any {
	return NewPApplying(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[*PReserved](args[2]), rt.As[PExp](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PApplying) Applying() *PReserved { return x.applying }
func (x *PApplying) Wand() PExp            { return x.wand }
func (x *PApplying) In() *PReserved        { return x.in }
func (x *PApplying) Exp() PExp             { return x.exp }

// Args is override val args = Seq(wand, exp).
func (x *PApplying) Args() []PExp { return []PExp{x.wand, x.exp} }

// Signatures is override val signatures: List[PTypeSubstitution] = List(Map(POpApp.pArgS(0) -> Wand, POpApp.pResS -> POpApp.pArg(1))).
func (x *PApplying) Signatures() []PTypeSubstitution {
	return []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(
		rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.Wand()),
		rt.T2[string, PType](POpAppObj.PResS(), POpAppObj.PArg(1)),
	))}
}
func (x *PApplying) RequirePure() []PExp                            { return POpApp_RequirePure(x) }
func (x *PApplying) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PApplying) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PApplying) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PApplying) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PApplying) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PApplying) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PApplying) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PAsserting is the case class PAsserting(asserting: PKwOp.Asserting, a: PExp, in: PKwOp.In, exp: PExp)
// (val pos: (Position, Position)) extends PHeapOpApp.
type PAsserting struct {
	PExpBase
	POpAppMixin
	asserting *PReserved
	a         PExp
	in        *PReserved
	exp       PExp
}

func NewPAsserting(asserting *PReserved, a PExp, in *PReserved, exp PExp, pos rt.Tuple2[Position, Position]) *PAsserting {
	x := &PAsserting{asserting: asserting, a: a, in: in, exp: exp}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	return x
}
func (*PAsserting) Is_PDefineBody()           {}
func (*PAsserting) Is_POpApp()                {}
func (*PAsserting) Is_PHeapOpApp()            {}
func (*PAsserting) ProductPrefix() string     { return "PAsserting" }
func (x *PAsserting) ProductElements() []any  { return []any{x.asserting, x.a, x.in, x.exp} }
func (x *PAsserting) ConstructFrom(args []any) any {
	return NewPAsserting(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[*PReserved](args[2]), rt.As[PExp](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PAsserting) Asserting() *PReserved { return x.asserting }
func (x *PAsserting) A() PExp                { return x.a }
func (x *PAsserting) In() *PReserved         { return x.in }
func (x *PAsserting) Exp() PExp              { return x.exp }

// Args is override val args = Seq(a, exp).
func (x *PAsserting) Args() []PExp { return []PExp{x.a, x.exp} }

// Signatures is override val signatures: List[PTypeSubstitution] = List(Map(POpApp.pArgS(0) -> Impure, POpApp.pResS -> POpApp.pArg(1))).
func (x *PAsserting) Signatures() []PTypeSubstitution {
	return []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(
		rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.Impure()),
		rt.T2[string, PType](POpAppObj.PResS(), POpAppObj.PArg(1)),
	))}
}
func (x *PAsserting) RequirePure() []PExp                            { return POpApp_RequirePure(x) }
func (x *PAsserting) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PAsserting) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PAsserting) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PAsserting) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PAsserting) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PAsserting) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PAsserting) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PBinder is the sealed trait PBinder extends PExp with PScope. Its state (`_typeSubstitutions`) is PBinderMixin
// and its concrete members are the package functions PBinder_X(self, m, ...).
type PBinder interface {
	PExp
	PScope
	Is_PBinder()
	BoundVars() []*PLogicalVarDecl
	Body() PExp
	TypeSubstitutions_() []PTypeSubstitution
	SetTypeSubstitutions_(v []PTypeSubstitution)
}

// PBinderMixin is `var _typeSubstitutions: List[PTypeSubstitution] = null`.
type PBinderMixin struct {
    sourceBinder *sourceParserBinderSubstitutions
	typeSubstitutions_ []PTypeSubstitution
	null_              bool
}

func (*PBinderMixin) Is_PBinder() {}

// InitPBinder: Scala null is the untyped nil.
func (m *PBinderMixin) InitPBinder() {
    if m.sourceBinder!=nil{m.sourceBinder.invalid=true}
    m.typeSubstitutions_=nil;m.null_=true
}

// TypeSubstitutions_ is var _typeSubstitutions: List[PTypeSubstitution] = null.
func (m *PBinderMixin) TypeSubstitutions_() []PTypeSubstitution { return m.typeSubstitutions_ }

// SetTypeSubstitutions_ is the setter of var _typeSubstitutions.
func (m *PBinderMixin) SetTypeSubstitutions_(v []PTypeSubstitution) {
    if m.sourceBinder!=nil{m.sourceBinder.invalid=true}
    m.typeSubstitutions_=v;m.null_=false
}

// PBinder_TypeSubstitutions is override def typeSubstitutions = _typeSubstitutions.
func PBinder_TypeSubstitutions(self PBinder,m *PBinderMixin) []PTypeSubstitution{
    if q,ok:=self.(PQuantifier);ok&&sourcePQuantifierMarked(q){
        actual,known:=sourceParserBinderState(q);if !known||actual!=m{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PBinder.typeSubstitutions"})}
        if actual.sourceBinder==nil{return nil} // original genuine Scala null projection
        return actual.sourceBinder.value.Values()
    }
    return m.typeSubstitutions_
}

// PBinder_ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution) = {
// _typeSubstitutions = List(ts); typ = typ.substitute(ts); body.forceSubstitution(ts) }.
func PBinder_ForceSubstitution(self PBinder, m *PBinderMixin, ts PTypeSubstitution) {
	m.SetTypeSubstitutions_([]PTypeSubstitution{ts})
	self.SetTyp(self.Typ().Substitute(ts))
	self.Body().ForceSubstitution(ts)
}

// PTrigger is the case class PTrigger(exp: PDelimited.Comma[PSym.Brace, PExp])(val pos: (Position, Position)) extends PNode.
// PDelimited.Comma[PSym.Brace, PExp] = PGrouped[PSym.Brace, PDelimited[PExp, PSym.Comma]].
type PTrigger struct {
    sourceTrigger *sourceParsedTriggerOwner
	PNodeBase
	exp *PGrouped[*PDelimited[PExp, *PReserved]]
}

func NewPTrigger(exp *PGrouped[*PDelimited[PExp, *PReserved]], pos rt.Tuple2[Position, Position]) *PTrigger {
	x := &PTrigger{exp: exp}
	x.InitPNode(x, pos)
	return x
}
func (*PTrigger) ProductPrefix() string    { return "PTrigger" }
func (x *PTrigger) ProductElements() []any { return []any{x.exp} }
func (x *PTrigger) ConstructFrom(args []any) any {
	return NewPTrigger(rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PTrigger) Exp() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.exp }

// Reformat is override def reformat = exp.l.reformatSuper ++ RNode.rs() ++ exp.inner.reformatSuper ++ RNode.rs()
// ++ exp.r.reformatSuper ++ RNode.rs().
func (x *PTrigger) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return rt.Concat(x.exp.L().ReformatSuper(ctx, f), RNodeObj.Rs(), x.exp.Inner().ReformatSuper(ctx, f), RNodeObj.Rs(), x.exp.R().ReformatSuper(ctx, f), RNodeObj.Rs())
}

// PPermTrigger is the case class PPermTrigger(accessRes: PGrouped[PSym.Bracket, PResourceAccess]) extends PNode with RLeftSpace.
type PPermTrigger struct {
	PNodeBase
	accessRes *PGrouped[PResourceAccess]
}

func NewPPermTrigger(accessRes *PGrouped[PResourceAccess]) *PPermTrigger {
	x := &PPermTrigger{accessRes: accessRes}
	x.InitPNode(x, accessRes.Pos())
	return x
}
func (*PPermTrigger) Is_RReformatPad()          {}
func (*PPermTrigger) Is_RLeftSpace()            {}
func (*PPermTrigger) ProductPrefix() string     { return "PPermTrigger" }
func (x *PPermTrigger) ProductElements() []any  { return []any{x.accessRes} }
func (x *PPermTrigger) ConstructFrom(args []any) any {
	return NewPPermTrigger(rt.As[*PGrouped[PResourceAccess]](args[0]))
}
func (x *PPermTrigger) AccessRes() *PGrouped[PResourceAccess] { return x.accessRes }
func (*PPermTrigger) LeftPad() rt.Option[RNode]  { return RLeftSpace_LeftPad() }
func (*PPermTrigger) RightNest() bool            { return RReformatPad_RightNest() }
func (*PPermTrigger) RightGroup() bool           { return RReformatPad_RightGroup() }
func (*PPermTrigger) RightPad() rt.Option[RNode] { return RReformatPad_RightPad() }

// PQuantifier is the sealed trait PQuantifier extends PBinder.
type PQuantifier interface {
	PBinder
	Is_PQuantifier()
	Keyword() *PReserved
	C() *PReserved
	Vars() *PDelimited[*PLogicalVarDecl, *PReserved]
	Triggers() []*PTrigger
}

// PQuantifier_BoundVars is override def boundVars = vars.toSeq.
func PQuantifier_BoundVars(self PQuantifier) []*PLogicalVarDecl {
 if sourcePQuantifierMarked(self){vars,known:=sourcePQuantifierVars(self);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PQuantifier boundVars"})};return vars.Values()}
 return self.Vars().ToSeq()
}

// pQuantifierInit is the shared constructor body of the quantifier case classes (PBinder's var is null).
func pQuantifierInit(b *PBinderMixin) { b.InitPBinder() }

// PExists is the case class PExists(keyword: PKw.Exists, vars: PDelimited[PLogicalVarDecl, PSym.Comma], c: PSym.ColonColon,
// triggers: Seq[PTrigger], body: PExp)(val pos: (Position, Position)) extends PQuantifier.
type PExists struct {
	PExpBase
    sourceQuantifier *sourceParsedQuantifierOwner
	PBinderMixin
	PScopeMixin
	keyword  *PReserved
	vars     *PDelimited[*PLogicalVarDecl, *PReserved]
	c        *PReserved
	triggers []*PTrigger
	body     PExp
}

func NewPExists(keyword *PReserved, vars *PDelimited[*PLogicalVarDecl, *PReserved], c *PReserved, triggers []*PTrigger, body PExp, pos rt.Tuple2[Position, Position]) *PExists {
	x := &PExists{keyword: keyword, vars: vars, c: c, triggers: triggers, body: body}
	x.InitPExp(x, pos)
	pQuantifierInit(&x.PBinderMixin)
	x.InitPScope()
	return x
}
func (*PExists) Is_PDefineBody()           {}
func (*PExists) Is_PBinder()               {}
func (*PExists) Is_PQuantifier()           {}
func (*PExists) ProductPrefix() string     { return "PExists" }
func (x *PExists) ProductElements() []any  { return []any{x.keyword, x.vars, x.c, x.triggers, x.body} }
func (x *PExists) ConstructFrom(args []any) any {
	return NewPExists(rt.As[*PReserved](args[0]), rt.As[*PDelimited[*PLogicalVarDecl, *PReserved]](args[1]), rt.As[*PReserved](args[2]), rt.CastSeq[*PTrigger](args[3]), rt.As[PExp](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PExists) Keyword() *PReserved                              { return x.keyword }
func (x *PExists) Vars() *PDelimited[*PLogicalVarDecl, *PReserved]  { return x.vars }
func (x *PExists) C() *PReserved                                    { return x.c }
func (x *PExists) Triggers() []*PTrigger                            { return x.triggers }
func (x *PExists) Body() PExp                                       { return x.body }
func (x *PExists) BoundVars() []*PLogicalVarDecl                    { return PQuantifier_BoundVars(x) }
func (x *PExists) TypeSubstitutions() []PTypeSubstitution           { return PBinder_TypeSubstitutions(x, &x.PBinderMixin) }
func (x *PExists) ForceSubstitution(ts PTypeSubstitution)           { PBinder_ForceSubstitution(x, &x.PBinderMixin, ts) }
func (x *PExists) TypeSubstitutions_() []PTypeSubstitution          { return x.PBinderMixin.TypeSubstitutions_() }
func (x *PExists) SetTypeSubstitutions_(v []PTypeSubstitution)      { x.PBinderMixin.SetTypeSubstitutions_(v) }
func (x *PExists) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PExists) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PExists) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PForall is the case class PForall(keyword: PKw.Forall, vars: PDelimited[PLogicalVarDecl, PSym.Comma], c: PSym.ColonColon,
// triggers: Seq[PTrigger], body: PExp)(val pos: (Position, Position)) extends PQuantifier.
type PForall struct {
	PExpBase
    sourceQuantifier *sourceParsedQuantifierOwner
	PBinderMixin
	PScopeMixin
	keyword  *PReserved
	vars     *PDelimited[*PLogicalVarDecl, *PReserved]
	c        *PReserved
	triggers []*PTrigger
	body     PExp
}

func NewPForall(keyword *PReserved, vars *PDelimited[*PLogicalVarDecl, *PReserved], c *PReserved, triggers []*PTrigger, body PExp, pos rt.Tuple2[Position, Position]) *PForall {
	x := &PForall{keyword: keyword, vars: vars, c: c, triggers: triggers, body: body}
	x.InitPExp(x, pos)
	pQuantifierInit(&x.PBinderMixin)
	x.InitPScope()
	return x
}
func (*PForall) Is_PDefineBody()           {}
func (*PForall) Is_PBinder()               {}
func (*PForall) Is_PQuantifier()           {}
func (*PForall) ProductPrefix() string     { return "PForall" }
func (x *PForall) ProductElements() []any  { return []any{x.keyword, x.vars, x.c, x.triggers, x.body} }
func (x *PForall) ConstructFrom(args []any) any {
	return NewPForall(rt.As[*PReserved](args[0]), rt.As[*PDelimited[*PLogicalVarDecl, *PReserved]](args[1]), rt.As[*PReserved](args[2]), rt.CastSeq[*PTrigger](args[3]), rt.As[PExp](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PForall) Keyword() *PReserved                             { return x.keyword }
func (x *PForall) Vars() *PDelimited[*PLogicalVarDecl, *PReserved] { return x.vars }
func (x *PForall) C() *PReserved                                   { return x.c }
func (x *PForall) Triggers() []*PTrigger                           { return x.triggers }
func (x *PForall) Body() PExp                                      { return x.body }
func (x *PForall) BoundVars() []*PLogicalVarDecl                   { return PQuantifier_BoundVars(x) }
func (x *PForall) TypeSubstitutions() []PTypeSubstitution          { return PBinder_TypeSubstitutions(x, &x.PBinderMixin) }
func (x *PForall) ForceSubstitution(ts PTypeSubstitution)          { PBinder_ForceSubstitution(x, &x.PBinderMixin, ts) }
func (x *PForall) TypeSubstitutions_() []PTypeSubstitution         { return x.PBinderMixin.TypeSubstitutions_() }
func (x *PForall) SetTypeSubstitutions_(v []PTypeSubstitution)     { x.PBinderMixin.SetTypeSubstitutions_(v) }
func (x *PForall) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PForall) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PForall) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PForPerm is the case class PForPerm(keyword: PKw.Forperm, vars: PDelimited[PLogicalVarDecl, PSym.Comma], trigger: PPermTrigger,
// c: PSym.ColonColon, body: PExp)(val pos: (Position, Position)) extends PQuantifier.
type PForPerm struct {
 sourceQuantifier *sourceParsedQuantifierOwner
	PExpBase
	PBinderMixin
	PScopeMixin
	keyword *PReserved
	vars    *PDelimited[*PLogicalVarDecl, *PReserved]
	trigger *PPermTrigger
	c       *PReserved
	body    PExp
}

func NewPForPerm(keyword *PReserved, vars *PDelimited[*PLogicalVarDecl, *PReserved], trigger *PPermTrigger, c *PReserved, body PExp, pos rt.Tuple2[Position, Position]) *PForPerm {
	x := &PForPerm{keyword: keyword, vars: vars, trigger: trigger, c: c, body: body}
	x.InitPExp(x, pos)
	pQuantifierInit(&x.PBinderMixin)
	x.InitPScope()
	return x
}
func (*PForPerm) Is_PDefineBody()           {}
func (*PForPerm) Is_PBinder()               {}
func (*PForPerm) Is_PQuantifier()           {}
func (*PForPerm) ProductPrefix() string     { return "PForPerm" }
func (x *PForPerm) ProductElements() []any  { return []any{x.keyword, x.vars, x.trigger, x.c, x.body} }
func (x *PForPerm) ConstructFrom(args []any) any {
	return NewPForPerm(rt.As[*PReserved](args[0]), rt.As[*PDelimited[*PLogicalVarDecl, *PReserved]](args[1]), rt.As[*PPermTrigger](args[2]), rt.As[*PReserved](args[3]), rt.As[PExp](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PForPerm) Keyword() *PReserved                             { return x.keyword }
func (x *PForPerm) Vars() *PDelimited[*PLogicalVarDecl, *PReserved] { return x.vars }
func (x *PForPerm) C() *PReserved                                   { return x.c }
func (x *PForPerm) Trigger() *PPermTrigger                          { return x.trigger }
func (x *PForPerm) Body() PExp                                      { return x.body }

// Triggers is val triggers: Seq[PTrigger] = Seq().
func (x *PForPerm) Triggers() []*PTrigger { return []*PTrigger{} }

// AccessRes is def accessRes: PResourceAccess = trigger.accessRes.inner.
func (x *PForPerm) AccessRes() PResourceAccess { return x.trigger.AccessRes().Inner() }

func (x *PForPerm) BoundVars() []*PLogicalVarDecl                 { return PQuantifier_BoundVars(x) }
func (x *PForPerm) TypeSubstitutions() []PTypeSubstitution        { return PBinder_TypeSubstitutions(x, &x.PBinderMixin) }
func (x *PForPerm) ForceSubstitution(ts PTypeSubstitution)        { PBinder_ForceSubstitution(x, &x.PBinderMixin, ts) }
func (x *PForPerm) TypeSubstitutions_() []PTypeSubstitution       { return x.PBinderMixin.TypeSubstitutions_() }
func (x *PForPerm) SetTypeSubstitutions_(v []PTypeSubstitution)   { x.PBinderMixin.SetTypeSubstitutions_(v) }
func (x *PForPerm) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PForPerm) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PForPerm) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

/* Let-expressions `let x == e1 in e2` are represented by the nested structure
 * `PLet(e1, PLetNestedScope(x, e2))`, where `PLetNestedScope <: PScope` (but
 * `PLet` isn't) in order to work with the current architecture of the resolver.
 *
 * More precisely, `NameAnalyser.run` visits a given program to ensure that all
 * used symbol are actually declared. While traversing the program, it
 * pushes/pops `PScope`s to/from the stack. If let-expressions were represented
 * by a flat `PLet(x, e1, e2) <: PScope`, then the let-bound variable `x` would
 * already be in scope while checking `e1`, which wouldn't be correct.
 */
// let variable == exp in nestedScope
// PLet is the case class PLet(l: PKwOp.Let, variable: PIdnDef, eq: PSymOp.EqEq, exp: PGrouped.Paren[PExp], in: PKwOp.In,
// nestedScope: PLetNestedScope)(val pos: (Position, Position)) extends PExp with PScope.
type PLet struct {
    sourceLet *sourcePLetOwner
	PExpBase
	PScopeMixin
	l           *PReserved
	variable    *PIdnDef
	eq          *PReserved
	exp         *PGrouped[PExp]
	in          *PReserved
	nestedScope *PLetNestedScope
}

func NewPLet(l *PReserved, variable *PIdnDef, eq *PReserved, exp *PGrouped[PExp], in *PReserved, nestedScope *PLetNestedScope, pos rt.Tuple2[Position, Position]) *PLet {
	x := &PLet{l: l, variable: variable, eq: eq, exp: exp, in: in, nestedScope: nestedScope}
	x.InitPExp(x, pos)
	x.InitPScope()
	return x
}
func (*PLet) Is_PDefineBody()           {}
func (*PLet) ProductPrefix() string     { return "PLet" }
func (x *PLet) ProductElements() []any  { return []any{x.l, x.variable, x.eq, x.exp, x.in, x.nestedScope} }
func (x *PLet) ConstructFrom(args []any) any {
	return NewPLet(rt.As[*PReserved](args[0]), rt.As[*PIdnDef](args[1]), rt.As[*PReserved](args[2]), rt.As[*PGrouped[PExp]](args[3]), rt.As[*PReserved](args[4]), rt.As[*PLetNestedScope](args[5]), rt.As[rt.Tuple2[Position, Position]](args[6]))
}
func (x *PLet) L() *PReserved                    { return x.l }
func (x *PLet) Variable() *PIdnDef               { return x.variable }
func (x *PLet) Eq() *PReserved                   { return x.eq }
func (x *PLet) Exp() *PGrouped[PExp]             { return x.exp }
func (x *PLet) In() *PReserved                   { return x.in }
func (x *PLet) NestedScope() *PLetNestedScope    { return x.nestedScope }

// Decl is def decl: PLogicalVarDecl = PLogicalVarDecl(variable, PReserved.implied(PSym.Colon), exp.inner.typ)(variable.pos).
func (x *PLet) Decl() *PLogicalVarDecl {
    if x.sourceLet!=nil{return sourcePLetDecl(x)}
	return NewPLogicalVarDecl(x.variable, PReservedObj.Implied(Colon), x.exp.Inner().Typ(), x.variable.Pos())
}

// TypeSubstitutions is override def typeSubstitutions = (for (ts1 <- nestedScope.body.typeSubstitutions;
// ts2 <- exp.inner.typeSubstitutions) yield (ts1 * ts2).toOption).flatten.toList.distinct.
func (x *PLet) TypeSubstitutions() []PTypeSubstitution {
    if x.sourceLet!=nil{v,k:=sourcePLetSubstitutions(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLet.typeSubstitutions"})};return v.Values()}
	var out []PTypeSubstitution
	for _, ts1 := range x.nestedScope.Body().TypeSubstitutions() {
		for _, ts2 := range x.exp.Inner().TypeSubstitutions() {
			r := ts1.Times(ts2)
			if r.IsRight() {
				out = append(out, r.RightGet())
			}
		}
	}
	return rt.Distinct(out)
}

// ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution) = { exp.inner.forceSubstitution(ts);
// nestedScope.body.forceSubstitution(ts); typ = nestedScope.body.typ }.
func (x *PLet) ForceSubstitution(ts PTypeSubstitution) {
    if x.sourceLet!=nil{if !sourcePLetForce(x,ts){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLet.forceSubstitution"})};return}
	x.exp.Inner().ForceSubstitution(ts)
	x.nestedScope.Body().ForceSubstitution(ts)
	x.typ = x.nestedScope.Body().Typ()
}
func (x *PLet) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PLet) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PLet) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PLetNestedScope is the case class PLetNestedScope(body: PExp)(val pos: (Position, Position)) extends PTypedVarDecl
// with PLocalDeclaration with PScopeUniqueDeclaration.
type PLetNestedScope struct {
    sourceLetScope *sourcePLetScopeOwner
	PNodeBase
	body PExp
}

func NewPLetNestedScope(body PExp, pos rt.Tuple2[Position, Position]) *PLetNestedScope {
	x := &PLetNestedScope{body: body}
	x.InitPNode(x, pos)
	return x
}
func (*PLetNestedScope) Is_PUnnamedTypedDeclaration() {}
func (*PLetNestedScope) Is_PTypedDeclaration()        {}
func (*PLetNestedScope) Is_PDeclarationInner()        {}
func (*PLetNestedScope) Is_PTypedVarDecl()            {}
func (*PLetNestedScope) Is_PDeclaration()             {}
func (*PLetNestedScope) Is_PLocalDeclaration()        {}
func (*PLetNestedScope) Is_PScopeUniqueDeclaration()  {}
func (*PLetNestedScope) ProductPrefix() string        { return "PLetNestedScope" }
func (x *PLetNestedScope) ProductElements() []any     { return []any{x.body} }
func (x *PLetNestedScope) ConstructFrom(args []any) any {
	return NewPLetNestedScope(rt.As[PExp](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PLetNestedScope) Body() PExp { return x.body }

// OuterLet is def outerLet: PLet = getAncestor[PLet].get.
func (x *PLetNestedScope) OuterLet() *PLet {if x.sourceLetScope!=nil{v,k:=sourcePLetAncestor(x);if !k||v.IsEmpty(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLetNestedScope.outerLet"})};return v.Get()};return PNode_GetAncestor[*PLet](x).Get()}

// Idndef is override def idndef: PIdnDef = outerLet.variable.
func (x *PLetNestedScope) Idndef() *PIdnDef { return x.OuterLet().Variable() }

// Typ is override def typ: PType = outerLet.exp.inner.typ.
func (x *PLetNestedScope) Typ() PType { return x.OuterLet().Exp().Inner().Typ() }
func (x *PLetNestedScope) ToIdnUse() *PIdnUseExp { return PTypedVarDecl_ToIdnUse(x) }
func (*PLetNestedScope) Is_PEntity() {}
func (*PLetNestedScope) Is_PUniqueDeclaration() {}

// [in,ex]
// PInhaleExhaleExp is the case class PInhaleExhaleExp(l: PSymOp.LBracket, in: PExp, c: PSymOp.Comma, ex: PExp, r: PSymOp.RBracket)
// (val pos: (Position, Position)) extends PHeapOpApp.
type PInhaleExhaleExp struct {
	PExpBase
	POpAppMixin
	l          *PReserved
	in         PExp
	c          *PReserved
	ex         PExp
	r          *PReserved
	signatures []PTypeSubstitution
}

func NewPInhaleExhaleExp(l *PReserved,in PExp,c *PReserved,ex PExp,r *PReserved,pos rt.Tuple2[Position,Position])*PInhaleExhaleExp{
    x:=&PInhaleExhaleExp{l:l,in:in,c:c,ex:ex,r:r}
    x.InitPExp(x,pos);x.InitPOpApp()
    if !sourceBindParserOp(x,&x.POpAppMixin,nil,5,in,ex){panic(SourceAnnotationInfoUnavailable{Stage:"actual source inhale/exhale args/signatures"})}
    x.signatures=x.sourceOp.signatures.Values()
    return x
}
func (*PInhaleExhaleExp) Is_PDefineBody()           {}
func (*PInhaleExhaleExp) Is_POpApp()                {}
func (*PInhaleExhaleExp) Is_PHeapOpApp()            {}
func (*PInhaleExhaleExp) ProductPrefix() string     { return "PInhaleExhaleExp" }
func (x *PInhaleExhaleExp) ProductElements() []any  { return []any{x.l, x.in, x.c, x.ex, x.r} }
func (x *PInhaleExhaleExp) ConstructFrom(args []any) any {
	return NewPInhaleExhaleExp(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[*PReserved](args[2]), rt.As[PExp](args[3]), rt.As[*PReserved](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PInhaleExhaleExp) L() *PReserved { return x.l }
func (x *PInhaleExhaleExp) In() PExp      { return x.in }
func (x *PInhaleExhaleExp) C() *PReserved { return x.c }
func (x *PInhaleExhaleExp) Ex() PExp      { return x.ex }
func (x *PInhaleExhaleExp) R() *PReserved { return x.r }

// Args is override val args = Seq(in, ex).
func (x *PInhaleExhaleExp) Args() []PExp{
    if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source inhale/exhale.args"})};return v.Values()}
    return []PExp{x.in,x.ex}
}

// Signatures is val signatures: List[PTypeSubstitution].
func (x *PInhaleExhaleExp) Signatures() []PTypeSubstitution{
    if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source inhale/exhale.signatures"})};return v.Values()}
    return x.signatures
}
func (x *PInhaleExhaleExp) RequirePure() []PExp                            { return POpApp_RequirePure(x) }
func (x *PInhaleExhaleExp) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PInhaleExhaleExp) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PInhaleExhaleExp) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PInhaleExhaleExp) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PInhaleExhaleExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PInhaleExhaleExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PInhaleExhaleExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }
// PNoPerm is the case class PNoPerm(keyword: PKw.None)(val pos: (Position, Position)) extends PConstantLiteral { typ = Perm }.
type PNoPerm struct {
	PExpBase
	keyword *PReserved
}

func NewPNoPerm(keyword *PReserved, pos rt.Tuple2[Position, Position]) *PNoPerm {
	x := &PNoPerm{keyword: keyword}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	x.typ = TypeHelper.Perm()
	return x
}
func (*PNoPerm) Is_PDefineBody()           {}
func (*PNoPerm) Is_PSimpleLiteral()        {}
func (*PNoPerm) Is_PConstantLiteral()      {}
func (*PNoPerm) ProductPrefix() string     { return "PNoPerm" }
func (x *PNoPerm) ProductElements() []any  { return []any{x.keyword} }
func (x *PNoPerm) ConstructFrom(args []any) any {
	return NewPNoPerm(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PNoPerm) Keyword() *PReserved { return x.keyword }
func (x *PNoPerm) TypeSubstitutions() []PTypeSubstitution { return PSimpleLiteral_TypeSubstitutions(x) }
func (x *PNoPerm) ForceSubstitution(ts PTypeSubstitution)  { PSimpleLiteral_ForceSubstitution(x, ts) }
func (x *PNoPerm) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PNoPerm) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PNoPerm) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PFullPerm is the case class PFullPerm(keyword: PKw.Write)(val pos: (Position, Position)) extends PConstantLiteral { typ = Perm }.
type PFullPerm struct {
	PExpBase
	keyword *PReserved
}

func NewPFullPerm(keyword *PReserved, pos rt.Tuple2[Position, Position]) *PFullPerm {
	x := &PFullPerm{keyword: keyword}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	x.typ = TypeHelper.Perm()
	return x
}
func (*PFullPerm) Is_PDefineBody()           {}
func (*PFullPerm) Is_PSimpleLiteral()        {}
func (*PFullPerm) Is_PConstantLiteral()      {}
func (*PFullPerm) ProductPrefix() string     { return "PFullPerm" }
func (x *PFullPerm) ProductElements() []any  { return []any{x.keyword} }
func (x *PFullPerm) ConstructFrom(args []any) any {
	return NewPFullPerm(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PFullPerm) Keyword() *PReserved { return x.keyword }
func (x *PFullPerm) TypeSubstitutions() []PTypeSubstitution { return PSimpleLiteral_TypeSubstitutions(x) }
func (x *PFullPerm) ForceSubstitution(ts PTypeSubstitution)  { PSimpleLiteral_ForceSubstitution(x, ts) }
func (x *PFullPerm) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PFullPerm) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PFullPerm) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PWildcard is the case class PWildcard(keyword: PKw.Wildcard)(val pos: (Position, Position)) extends PConstantLiteral { typ = Perm }.
type PWildcard struct {
	PExpBase
	keyword *PReserved
}

func NewPWildcard(keyword *PReserved, pos rt.Tuple2[Position, Position]) *PWildcard {
	x := &PWildcard{keyword: keyword}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	x.typ = TypeHelper.Perm()
	return x
}
func (*PWildcard) Is_PDefineBody()           {}
func (*PWildcard) Is_PSimpleLiteral()        {}
func (*PWildcard) Is_PConstantLiteral()      {}
func (*PWildcard) ProductPrefix() string     { return "PWildcard" }
func (x *PWildcard) ProductElements() []any  { return []any{x.keyword} }
func (x *PWildcard) ConstructFrom(args []any) any {
	return NewPWildcard(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PWildcard) Keyword() *PReserved { return x.keyword }
func (x *PWildcard) TypeSubstitutions() []PTypeSubstitution { return PSimpleLiteral_TypeSubstitutions(x) }
func (x *PWildcard) ForceSubstitution(ts PTypeSubstitution)  { PSimpleLiteral_ForceSubstitution(x, ts) }
func (x *PWildcard) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PWildcard) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PWildcard) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PEpsilon is the case class PEpsilon(keyword: PKw.Epsilon)(val pos: (Position, Position)) extends PConstantLiteral { typ = Perm }.
type PEpsilon struct {
	PExpBase
	keyword *PReserved
}

func NewPEpsilon(keyword *PReserved, pos rt.Tuple2[Position, Position]) *PEpsilon {
	x := &PEpsilon{keyword: keyword}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	x.typ = TypeHelper.Perm()
	return x
}
func (*PEpsilon) Is_PDefineBody()           {}
func (*PEpsilon) Is_PSimpleLiteral()        {}
func (*PEpsilon) Is_PConstantLiteral()      {}
func (*PEpsilon) ProductPrefix() string     { return "PEpsilon" }
func (x *PEpsilon) ProductElements() []any  { return []any{x.keyword} }
func (x *PEpsilon) ConstructFrom(args []any) any {
	return NewPEpsilon(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PEpsilon) Keyword() *PReserved { return x.keyword }
func (x *PEpsilon) TypeSubstitutions() []PTypeSubstitution { return PSimpleLiteral_TypeSubstitutions(x) }
func (x *PEpsilon) ForceSubstitution(ts PTypeSubstitution)  { PSimpleLiteral_ForceSubstitution(x, ts) }
func (x *PEpsilon) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PEpsilon) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PEpsilon) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PFullPermObjT is the object PFullPerm.
type PFullPermObjT struct{ _ byte }

var PFullPermObj = &PFullPermObjT{}

// Implied is def implied(): PFullPerm = PFullPerm(PReserved(PKw.Write)(NoPosition, NoPosition))(NoPosition, NoPosition).
func (*PFullPermObjT) Implied() *PFullPerm {
	return NewPFullPerm(NewPReserved(Write, rt.T2[Position, Position](NoPosition, NoPosition)), rt.T2[Position, Position](NoPosition, NoPosition))
}

// PCallKeyword is the trait PCallKeyword extends POpApp { def op: PReserved[POperatorKeyword] }.
type PCallKeyword interface {
	POpApp
	Is_PCallKeyword()
	Op() *PReserved
}

// PCurPerm is the case class PCurPerm(op: PKwOp.Perm, res: PGrouped.Paren[PResourceAccess])(val pos: (Position, Position))
// extends PCallKeyword with PHeapOpApp.
type PCurPerm struct {
	PExpBase
	POpAppMixin
	op         *PReserved
	res        *PGrouped[PResourceAccess]
	signatures []PTypeSubstitution
}

func NewPCurPerm(op *PReserved, res *PGrouped[PResourceAccess], pos rt.Tuple2[Position, Position]) *PCurPerm {
	x := &PCurPerm{op: op, res: res}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.Perm())))}
	return x
}
func (*PCurPerm) Is_PDefineBody()           {}
func (*PCurPerm) Is_POpApp()                {}
func (*PCurPerm) Is_PCallKeyword()          {}
func (*PCurPerm) Is_PHeapOpApp()            {}
func (*PCurPerm) ProductPrefix() string     { return "PCurPerm" }
func (x *PCurPerm) ProductElements() []any  { return []any{x.op, x.res} }
func (x *PCurPerm) ConstructFrom(args []any) any {
	return NewPCurPerm(rt.As[*PReserved](args[0]), rt.As[*PGrouped[PResourceAccess]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PCurPerm) Op() *PReserved                      { return x.op }
func (x *PCurPerm) Res() *PGrouped[PResourceAccess]     { return x.res }

// Args is override val args = Seq(res.inner).
func (x *PCurPerm) Args() []PExp { return []PExp{x.res.Inner()} }

// Signatures is val signatures: List[PTypeSubstitution] = List(Map(POpApp.pResS -> Perm)).
func (x *PCurPerm) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PCurPerm) RequirePure() []PExp                            { return POpApp_RequirePure(x) }
func (x *PCurPerm) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PCurPerm) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PCurPerm) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PCurPerm) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PCurPerm) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PCurPerm) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PCurPerm) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PPairArgument is the case class PPairArgument[+T, +U](first: T, c: PSym.Comma, second: U)(val pos: (Position, Position)) extends PNode.
type PPairArgument[T, U any] struct {
	PNodeBase
	first  T
	c      *PReserved
	second U
}

func NewPPairArgument[T, U any](first T, c *PReserved, second U, pos rt.Tuple2[Position, Position]) *PPairArgument[T, U] {
	x := &PPairArgument[T, U]{first: first, c: c, second: second}
	x.InitPNode(x, pos)
	return x
}
func (*PPairArgument[T, U]) ProductPrefix() string    { return "PPairArgument" }
func (x *PPairArgument[T, U]) ProductElements() []any { return []any{x.first, x.c, x.second} }
func (x *PPairArgument[T, U]) ConstructFrom(args []any) any {
	return NewPPairArgument[T, U](rt.As[T](args[0]), rt.As[*PReserved](args[1]), rt.As[U](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PPairArgument[T, U]) First() T         { return x.first }
func (x *PPairArgument[T, U]) C() *PReserved     { return x.c }
func (x *PPairArgument[T, U]) Second() U         { return x.second }

// PMaybePairArgument is the case class PMaybePairArgument[+T, +U](first: T, second: Option[(PSym.Comma, U)])(val pos: (Position, Position)) extends PNode.
type PMaybePairArgument[T, U any] struct {
    sourceMaybePair *sourceMaybePairOwner[T,U]
	PNodeBase
	first  T
	second rt.Option[rt.Tuple2[*PReserved, U]]
}

func NewPMaybePairArgument[T, U any](first T, second rt.Option[rt.Tuple2[*PReserved, U]], pos rt.Tuple2[Position, Position]) *PMaybePairArgument[T, U] {
	x := &PMaybePairArgument[T, U]{first: first, second: second}
	x.InitPNode(x, pos)
	return x
}
func (*PMaybePairArgument[T, U]) ProductPrefix() string    { return "PMaybePairArgument" }
func (x *PMaybePairArgument[T, U]) ProductElements() []any { return []any{x.first, x.second} }
func (x *PMaybePairArgument[T, U]) ConstructFrom(args []any) any {
	return NewPMaybePairArgument[T, U](rt.As[T](args[0]), rt.CastOption[rt.Tuple2[*PReserved, U]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PMaybePairArgument[T, U]) First() T                               { return x.first }
func (x *PMaybePairArgument[T, U]) Second() rt.Option[rt.Tuple2[*PReserved, U]] { return x.second }

// PAccAssertion is the sealed trait PAccAssertion extends PExp { def loc: PLocationAccess; def perm: PExp }.
type PAccAssertion interface {
	PExp
	Is_PAccAssertion()
	Loc() PLocationAccess
	Perm() PExp
}

// PAccPred is the case class PAccPred(op: PKwOp.Acc, amount: PGrouped.Paren[PMaybePairArgument[PLocationAccess, PExp]])
// (val pos: (Position, Position)) extends PCallKeyword with PAccAssertion.
type PAccPred struct {
	args []PExp
	PExpBase
	POpAppMixin
	op         *PReserved
	amount     *PGrouped[*PMaybePairArgument[PLocationAccess, PExp]]
	signatures []PTypeSubstitution
}

func NewPAccPred(op *PReserved, amount *PGrouped[*PMaybePairArgument[PLocationAccess, PExp]], pos rt.Tuple2[Position, Position]) *PAccPred {
	x := &PAccPred{op: op, amount: amount}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = []PTypeSubstitution{
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.Predicate()),
			rt.T2[string, PType](POpAppObj.PArgS(1), TypeHelper.Perm()),
			rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.Predicate()),
		)),
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(1), TypeHelper.Perm()),
			rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.Impure()),
		)),
	}
	x.args = []PExp{x.Loc(), x.Perm()}
	return x
}
func (*PAccPred) Is_PDefineBody()           {}
func (*PAccPred) Is_POpApp()                {}
func (*PAccPred) Is_PCallKeyword()          {}
func (*PAccPred) Is_PAccAssertion()         {}
func (*PAccPred) ProductPrefix() string     { return "PAccPred" }
func (x *PAccPred) ProductElements() []any  { return []any{x.op, x.amount} }
func (x *PAccPred) ConstructFrom(args []any) any {
	return NewPAccPred(rt.As[*PReserved](args[0]), rt.As[*PGrouped[*PMaybePairArgument[PLocationAccess, PExp]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PAccPred) Op() *PReserved     { return x.op }
func (x *PAccPred) Amount() *PGrouped[*PMaybePairArgument[PLocationAccess, PExp]] { return x.amount }

// Signatures is override val signatures: List[PTypeSubstitution].
func (x *PAccPred) Signatures() []PTypeSubstitution { if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred signatures"})};return v.Values()};return x.signatures }

// Loc is def loc = amount.inner.first.
func (x *PAccPred) Loc() PLocationAccess { if x.sourceOp!=nil{if _,k:=sourceParserOpFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred loc owner"})};v,k:=sourceAccPredLocation(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred loc"})};return v};return x.amount.Inner().First() }

// Perm is def perm = permExp.getOrElse(PFullPerm.implied()).
func (x *PAccPred) Perm() PExp {
    if x.sourceOp!=nil{if _,k:=sourceParserOpFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred perm owner"})};v,k:=sourceParserAccPredPerm(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred perm"})};return v}
	if p, ok := x.PermExp().Unpack(); ok {
		return p
	}
	return PFullPermObj.Implied()
}

// PermExp is def permExp: Option[PExp] = amount.inner.second.map(_._2).
func (x *PAccPred) PermExp() rt.Option[PExp] {
    if x.sourceOp!=nil{if _,k:=sourceParserOpFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred permExp owner"})};v,k:=sourceParserAccPredPermExp(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred permExp"})};return sourcePDelimitedProjection(v)}
	return x.amount.Inner().Second().Map(func(kv rt.Tuple2[*PReserved, PExp]) PExp { return kv.F2 })
}

// Args is override val args = Seq(loc, perm).
func (x *PAccPred) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred args"})};return v.Values()};return x.args }
func (x *PAccPred) RequirePure() []PExp                            { return POpApp_RequirePure(x) }
func (x *PAccPred) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PAccPred) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PAccPred) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PAccPred) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PAccPred) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PAccPred) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PAccPred) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// POldExp is the case class POldExp(op: PKwOp.Old, label: Option[PGrouped[PSym.Bracket, Either[PKw.Lhs, PIdnRef[PLabel]]]],
// e: PGrouped.Paren[PExp])(val pos: (Position, Position)) extends PCallKeyword with PHeapOpApp.
type POldExp struct {
    sourceOld *sourcePOldOwner
	PExpBase
	POpAppMixin
	op         *PReserved
	label      rt.Option[*PGrouped[rt.Either[*PReserved, *PIdnRef]]]
	e          *PGrouped[PExp]
	signatures []PTypeSubstitution
}

func NewPOldExp(op *PReserved, label rt.Option[*PGrouped[rt.Either[*PReserved, *PIdnRef]]], e *PGrouped[PExp], pos rt.Tuple2[Position, Position]) *POldExp {
	x := &POldExp{op: op, label: label, e: e}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(rt.T2[string, PType](POpAppObj.PResS(), POpAppObj.PArg(0))))}
	return x
}
func (*POldExp) Is_PDefineBody()           {}
func (*POldExp) Is_POpApp()                {}
func (*POldExp) Is_PCallKeyword()          {}
func (*POldExp) Is_PHeapOpApp()            {}
func (*POldExp) ProductPrefix() string     { return "POldExp" }
func (x *POldExp) ProductElements() []any  { return []any{x.op, x.label, x.e} }
func (x *POldExp) ConstructFrom(args []any) any {
	return NewPOldExp(rt.As[*PReserved](args[0]), rt.CastOption[*PGrouped[rt.Either[*PReserved, *PIdnRef]]](args[1]), rt.As[*PGrouped[PExp]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *POldExp) Op() *PReserved    { return x.op }
func (x *POldExp) Label() rt.Option[*PGrouped[rt.Either[*PReserved, *PIdnRef]]] { return x.label }
func (x *POldExp) E() *PGrouped[PExp] { return x.e }

// Args is override val args = Seq(e.inner).
func (x *POldExp) Args() []PExp{
    if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source old.args"})};return v.Values()}
    return []PExp{x.e.Inner()}
}

// RequirePure is override def requirePure = args.
func (x *POldExp) RequirePure() []PExp { return x.Args() }

// Signatures is override val signatures: List[PTypeSubstitution] = List(Map(POpApp.pResS -> POpApp.pArg(0))).
func (x *POldExp) Signatures() []PTypeSubstitution{
    if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source old.signatures"})};return v.Values()}
    return x.signatures
}
func (x *POldExp) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *POldExp) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *POldExp) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *POldExp) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *POldExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *POldExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *POldExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PDebugLabelledOldExp is the case class PDebugLabelledOldExp(op: PKwOp.Old, label: PVersionedIdnUseExp, e: PExp)
// (val pos: (Position, Position)) extends PCallKeyword with PHeapOpApp.
type PDebugLabelledOldExp struct {
	PExpBase
	POpAppMixin
	op         *PReserved
	label      *PVersionedIdnUseExp
	e          PExp
	signatures []PTypeSubstitution
}

func NewPDebugLabelledOldExp(op *PReserved, label *PVersionedIdnUseExp, e PExp, pos rt.Tuple2[Position, Position]) *PDebugLabelledOldExp {
	x := &PDebugLabelledOldExp{op: op, label: label, e: e}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(rt.T2[string, PType](POpAppObj.PResS(), POpAppObj.PArg(0))))}
	return x
}
func (*PDebugLabelledOldExp) Is_PDefineBody()           {}
func (*PDebugLabelledOldExp) Is_POpApp()                {}
func (*PDebugLabelledOldExp) Is_PCallKeyword()          {}
func (*PDebugLabelledOldExp) Is_PHeapOpApp()            {}
func (*PDebugLabelledOldExp) ProductPrefix() string     { return "PDebugLabelledOldExp" }
func (x *PDebugLabelledOldExp) ProductElements() []any  { return []any{x.op, x.label, x.e} }
func (x *PDebugLabelledOldExp) ConstructFrom(args []any) any {
	return NewPDebugLabelledOldExp(rt.As[*PReserved](args[0]), rt.As[*PVersionedIdnUseExp](args[1]), rt.As[PExp](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PDebugLabelledOldExp) Op() *PReserved                  { return x.op }
func (x *PDebugLabelledOldExp) Label() *PVersionedIdnUseExp     { return x.label }
func (x *PDebugLabelledOldExp) E() PExp                         { return x.e }

// Args is override val args = Seq(e).
func (x *PDebugLabelledOldExp) Args() []PExp { return []PExp{x.e} }

// RequirePure is override def requirePure = args.
func (x *PDebugLabelledOldExp) RequirePure() []PExp { return x.Args() }

// Signatures is override val signatures: List[PTypeSubstitution] = List(Map(POpApp.pResS -> POpApp.pArg(0))).
func (x *PDebugLabelledOldExp) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PDebugLabelledOldExp) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PDebugLabelledOldExp) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PDebugLabelledOldExp) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PDebugLabelledOldExp) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PDebugLabelledOldExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PDebugLabelledOldExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PDebugLabelledOldExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PCollectionLiteral is the sealed trait PCollectionLiteral extends PCallKeyword. Concrete members are
// the package functions PCollectionLiteral_X.
type PCollectionLiteral interface {
	PCallKeyword
	Is_PCollectionLiteral()
	Op() *PReserved
	CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]]
	PElementType() PType
	PCollectionType(pType PType) PType
	ExplicitType() rt.Option[PType]
}

// PCollectionLiteral_Args is override def args: Seq[PExp] = callArgs.inner.toSeq.
func PCollectionLiteral_Args(self PCollectionLiteral) []PExp { return rt.Up[PExp](self.CallArgs().Inner().ToSeq()) }

// PEmptyCollectionLiteral is the sealed trait PEmptyCollectionLiteral extends PCollectionLiteral.
type PEmptyCollectionLiteral interface {
	PCollectionLiteral
	Is_PEmptyCollectionLiteral()
	PAnnotatedType() rt.Option[*PGrouped[PType]]
}

// PEmptyCollectionLiteral_PElementType is override def pElementType = pAnnotatedType.map(_.inner).getOrElse(PTypeVar("#E")).
func PEmptyCollectionLiteral_PElementType(self PEmptyCollectionLiteral) PType {
	if a, ok := self.PAnnotatedType().Unpack(); ok {
		return a.Inner()
	}
	return PTypeVar.Apply("#E")
}

// PEmptyCollectionLiteral_ExtraLocalTypeVariables is override val extraLocalTypeVariables: Set[PDomainType] =
// pElementType match { case pdt: PDomainType if pdt.isTypeVar => Set(pdt); case _ => Set() }.
func PEmptyCollectionLiteral_ExtraLocalTypeVariables(self PEmptyCollectionLiteral) rt.Set[*PDomainType] {
	if pdt, ok := self.PElementType().(*PDomainType); ok && pdt.IsTypeVar() {
		return rt.SetOf[*PDomainType](pdt)
	}
	return rt.EmptySet[*PDomainType]()
}

// PEmptyCollectionLiteral_Signatures is override def signatures: List[PTypeSubstitution] = List(Map(POpApp.pResS -> pCollectionType(pElementType))).
func PEmptyCollectionLiteral_Signatures(self PEmptyCollectionLiteral) []PTypeSubstitution {
	return []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(rt.T2[string, PType](POpAppObj.PResS(), self.PCollectionType(self.PElementType()))))}
}

// PEmptyCollectionLiteral_ExplicitType is override def explicitType: Option[PType] = pElementType match
// { case PTypeVar("#E") => None; case tp => Some(tp) }.
func PEmptyCollectionLiteral_ExplicitType(self PEmptyCollectionLiteral) rt.Option[PType] {
	if name, ok := PTypeVar.Unapply(self.PElementType()).Unpack(); ok && name == "#E" {
		return rt.None[PType]()
	}
	return rt.Some[PType](self.PElementType())
}

// PExplicitCollectionLiteral is the sealed trait PExplicitCollectionLiteral extends PCollectionLiteral.
type PExplicitCollectionLiteral interface {
	PCollectionLiteral
	Is_PExplicitCollectionLiteral()
}

// PExplicitCollectionLiteral_Signatures is override val signatures: List[PTypeSubstitution] = List(
// ((0 until args.size) map (n => if (n == 0) POpApp.pResS -> pCollectionType(POpApp.pArg(0)) else POpApp.pArgS(n) -> POpApp.pArg(0))).toMap).
func PExplicitCollectionLiteral_Signatures(self PExplicitCollectionLiteral) []PTypeSubstitution {
	m := rt.EmptyMap[string, PType]()
	for n := range self.Args() {
		if n == 0 {
			m = m.Updated(POpAppObj.PResS(), self.PCollectionType(POpAppObj.PArg(0)))
		} else {
			m = m.Updated(POpAppObj.PArgS(n), POpAppObj.PArg(0))
		}
	}
	return []PTypeSubstitution{PTypeSubstitutionObj.Apply(m)}
}

// PExplicitCollectionLiteral_PElementType is override val pElementType = args.head.typ.
func PExplicitCollectionLiteral_PElementType(self PExplicitCollectionLiteral) PType { return rt.Head(self.Args()).Typ() }

// PExplicitCollectionLiteral_ExplicitType is override def explicitType: Option[PType] = None.
func PExplicitCollectionLiteral_ExplicitType(self PExplicitCollectionLiteral) rt.Option[PType] {
	return rt.None[PType]()
}

// PSeqLiteral is the sealed trait PSeqLiteral extends PCollectionLiteral.
type PSeqLiteral interface {
	PCollectionLiteral
	Is_PSeqLiteral()
}

// PSeqLiteral_PCollectionType is def pCollectionType(pType: PType) = if (pType.isUnknown) PUnknown() else MakeSeq(pType).
func PSeqLiteral_PCollectionType(pType PType) PType {
	if pType.IsUnknown() {
		return NewPUnknown()
	}
	return TypeHelper.MakeSeq(pType)
}

// PSetLiteral is the sealed trait PSetLiteral extends PCollectionLiteral.
type PSetLiteral interface {
	PCollectionLiteral
	Is_PSetLiteral()
}

// PSetLiteral_PCollectionType is def pCollectionType(pType: PType) = if (pType.isUnknown) PUnknown() else MakeSet(pType).
func PSetLiteral_PCollectionType(pType PType) PType {
	if pType.IsUnknown() {
		return NewPUnknown()
	}
	return TypeHelper.MakeSet(pType)
}

// PMultiSetLiteral is the sealed trait PMultiSetLiteral extends PCollectionLiteral.
type PMultiSetLiteral interface {
	PCollectionLiteral
	Is_PMultiSetLiteral()
}

// PMultiSetLiteral_PCollectionType is def pCollectionType(pType: PType) = if (pType.isUnknown) PUnknown() else MakeMultiset(pType).
func PMultiSetLiteral_PCollectionType(pType PType) PType {
	if pType.IsUnknown() {
		return NewPUnknown()
	}
	return TypeHelper.MakeMultiset(pType)
}

// PEmptySeq is the case class PEmptySeq(op: PKwOp.Seq, pAnnotatedType: Option[PGrouped[PSym.Bracket, PType]], callArgs: PDelimited.Comma[PSym.Paren, Nothing])
// (val pos: (Position, Position)) extends PSeqLiteral with PEmptyCollectionLiteral.
type PEmptySeq struct {
	extraLocalTypeVariables rt.Set[*PDomainType]
	PExpBase
	POpAppMixin
	op             *PReserved
	pAnnotatedType rt.Option[*PGrouped[PType]]
	callArgs       *PGrouped[*PDelimited[PExp, *PReserved]]
}

func NewPEmptySeq(op *PReserved, pAnnotatedType rt.Option[*PGrouped[PType]], callArgs *PGrouped[*PDelimited[PExp, *PReserved]], pos rt.Tuple2[Position, Position]) *PEmptySeq {
	x := &PEmptySeq{op: op, pAnnotatedType: pAnnotatedType, callArgs: callArgs}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.extraLocalTypeVariables = PEmptyCollectionLiteral_ExtraLocalTypeVariables(x)
	return x
}
func (*PEmptySeq) Is_PDefineBody()                 {}
func (*PEmptySeq) Is_POpApp()                      {}
func (*PEmptySeq) Is_PCallKeyword()                {}
func (*PEmptySeq) Is_PCollectionLiteral()          {}
func (*PEmptySeq) Is_PEmptyCollectionLiteral()     {}
func (*PEmptySeq) Is_PSeqLiteral()                       {}
func (*PEmptySeq) ProductPrefix() string           { return "PEmptySeq" }
func (x *PEmptySeq) ProductElements() []any        { return []any{x.op, x.pAnnotatedType, x.callArgs} }
func (x *PEmptySeq) ConstructFrom(args []any) any {
	return NewPEmptySeq(rt.As[*PReserved](args[0]), rt.CastOption[*PGrouped[PType]](args[1]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PEmptySeq) Op() *PReserved                                  { return x.op }
func (x *PEmptySeq) PAnnotatedType() rt.Option[*PGrouped[PType]] { return x.pAnnotatedType }
func (x *PEmptySeq) CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.callArgs }
func (x *PEmptySeq) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySeq Args"})};return v.Values()};return PCollectionLiteral_Args(x) }
func (x *PEmptySeq) RequirePure() []PExp                             { return POpApp_RequirePure(x) }
func (x *PEmptySeq) PElementType() PType { if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySeq owner"})};v,k:=sourceParserEmptyLiteralElement(o.collectionLiteral.annotation);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySeq PElementType"})};return v};return PEmptyCollectionLiteral_PElementType(x) }
func (x *PEmptySeq) PCollectionType(pType PType) PType               { return PSeqLiteral_PCollectionType(pType) }
func (x *PEmptySeq) ExplicitType() rt.Option[PType] { if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySeq owner"})};v,k:=sourceParserEmptyLiteralExplicit(o.collectionLiteral.annotation);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySeq ExplicitType"})};return sourcePDelimitedProjection(v)};return PEmptyCollectionLiteral_ExplicitType(x) }
func (x *PEmptySeq) ExtraLocalTypeVariables() rt.Set[*PDomainType]   { return x.extraLocalTypeVariables }
func (x *PEmptySeq) LocalScope() rt.Set[*PDomainType]                { return POpApp_LocalScope(x) }
func (x *PEmptySeq) Signatures() []PTypeSubstitution { if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySeq Signatures"})};return v.Values()};return PEmptyCollectionLiteral_Signatures(x) }
func (x *PEmptySeq) TypeSubstitutions() []PTypeSubstitution          { return x.POpAppMixin.TypeSubstitutions() }
func (x *PEmptySeq) ForceSubstitution(ts PTypeSubstitution)          { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PEmptySeq) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PEmptySeq) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PEmptySeq) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PExplicitSeq is the case class PExplicitSeq(op: PKwOp.Seq, callArgs: PDelimited.Comma[PSym.Paren, PExp])(val pos: (Position, Position))
// extends PSeqLiteral with PExplicitCollectionLiteral.
type PExplicitSeq struct {
	signatures []PTypeSubstitution
	pElementType PType
	PExpBase
	POpAppMixin
	op       *PReserved
	callArgs *PGrouped[*PDelimited[PExp, *PReserved]]
}

func NewPExplicitSeq(op *PReserved, callArgs *PGrouped[*PDelimited[PExp, *PReserved]], pos rt.Tuple2[Position, Position]) *PExplicitSeq {
	x := &PExplicitSeq{op: op, callArgs: callArgs}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = PExplicitCollectionLiteral_Signatures(x)
	x.pElementType = PExplicitCollectionLiteral_PElementType(x)
	return x
}
func (*PExplicitSeq) Is_PDefineBody()                   {}
func (*PExplicitSeq) Is_POpApp()                        {}
func (*PExplicitSeq) Is_PCallKeyword()                  {}
func (*PExplicitSeq) Is_PCollectionLiteral()            {}
func (*PExplicitSeq) Is_PExplicitCollectionLiteral()    {}
func (*PExplicitSeq) Is_PSeqLiteral()                         {}
func (*PExplicitSeq) ProductPrefix() string             { return "PExplicitSeq" }
func (x *PExplicitSeq) ProductElements() []any          { return []any{x.op, x.callArgs} }
func (x *PExplicitSeq) ConstructFrom(args []any) any {
	return NewPExplicitSeq(rt.As[*PReserved](args[0]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PExplicitSeq) Op() *PReserved            { return x.op }
func (x *PExplicitSeq) CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.callArgs }
func (x *PExplicitSeq) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitSeq Args"})};return v.Values()};return PCollectionLiteral_Args(x) }
func (x *PExplicitSeq) RequirePure() []PExp       { return POpApp_RequirePure(x) }
func (x *PExplicitSeq) PElementType() PType       { return x.pElementType }
func (x *PExplicitSeq) PCollectionType(pType PType) PType { return PSeqLiteral_PCollectionType(pType) }
func (x *PExplicitSeq) ExplicitType() rt.Option[PType]    { return PExplicitCollectionLiteral_ExplicitType(x) }
func (x *PExplicitSeq) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PExplicitSeq) LocalScope() rt.Set[*PDomainType]  { return POpApp_LocalScope(x) }
func (x *PExplicitSeq) Signatures() []PTypeSubstitution { if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitSeq Signatures"})};return v.Values()};return x.signatures }
func (x *PExplicitSeq) TypeSubstitutions() []PTypeSubstitution { return x.POpAppMixin.TypeSubstitutions() }
func (x *PExplicitSeq) ForceSubstitution(ts PTypeSubstitution) { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PExplicitSeq) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PExplicitSeq) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PExplicitSeq) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PEmptySet is the case class PEmptySet(op: PKwOp.Set, pAnnotatedType: Option[PGrouped[PSym.Bracket, PType]], callArgs: PDelimited.Comma[PSym.Paren, Nothing])
// (val pos: (Position, Position)) extends PSetLiteral with PEmptyCollectionLiteral.
type PEmptySet struct {
	extraLocalTypeVariables rt.Set[*PDomainType]
	PExpBase
	POpAppMixin
	op             *PReserved
	pAnnotatedType rt.Option[*PGrouped[PType]]
	callArgs       *PGrouped[*PDelimited[PExp, *PReserved]]
}

func NewPEmptySet(op *PReserved, pAnnotatedType rt.Option[*PGrouped[PType]], callArgs *PGrouped[*PDelimited[PExp, *PReserved]], pos rt.Tuple2[Position, Position]) *PEmptySet {
	x := &PEmptySet{op: op, pAnnotatedType: pAnnotatedType, callArgs: callArgs}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.extraLocalTypeVariables = PEmptyCollectionLiteral_ExtraLocalTypeVariables(x)
	return x
}
func (*PEmptySet) Is_PDefineBody()                 {}
func (*PEmptySet) Is_POpApp()                      {}
func (*PEmptySet) Is_PCallKeyword()                {}
func (*PEmptySet) Is_PCollectionLiteral()          {}
func (*PEmptySet) Is_PEmptyCollectionLiteral()     {}
func (*PEmptySet) Is_PSetLiteral()                       {}
func (*PEmptySet) ProductPrefix() string           { return "PEmptySet" }
func (x *PEmptySet) ProductElements() []any        { return []any{x.op, x.pAnnotatedType, x.callArgs} }
func (x *PEmptySet) ConstructFrom(args []any) any {
	return NewPEmptySet(rt.As[*PReserved](args[0]), rt.CastOption[*PGrouped[PType]](args[1]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PEmptySet) Op() *PReserved                                  { return x.op }
func (x *PEmptySet) PAnnotatedType() rt.Option[*PGrouped[PType]] { return x.pAnnotatedType }
func (x *PEmptySet) CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.callArgs }
func (x *PEmptySet) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySet Args"})};return v.Values()};return PCollectionLiteral_Args(x) }
func (x *PEmptySet) RequirePure() []PExp                             { return POpApp_RequirePure(x) }
func (x *PEmptySet) PElementType() PType { if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySet owner"})};v,k:=sourceParserEmptyLiteralElement(o.collectionLiteral.annotation);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySet PElementType"})};return v};return PEmptyCollectionLiteral_PElementType(x) }
func (x *PEmptySet) PCollectionType(pType PType) PType               { return PSetLiteral_PCollectionType(pType) }
func (x *PEmptySet) ExplicitType() rt.Option[PType] { if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySet owner"})};v,k:=sourceParserEmptyLiteralExplicit(o.collectionLiteral.annotation);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySet ExplicitType"})};return sourcePDelimitedProjection(v)};return PEmptyCollectionLiteral_ExplicitType(x) }
func (x *PEmptySet) ExtraLocalTypeVariables() rt.Set[*PDomainType]   { return x.extraLocalTypeVariables }
func (x *PEmptySet) LocalScope() rt.Set[*PDomainType]                { return POpApp_LocalScope(x) }
func (x *PEmptySet) Signatures() []PTypeSubstitution { if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySet Signatures"})};return v.Values()};return PEmptyCollectionLiteral_Signatures(x) }
func (x *PEmptySet) TypeSubstitutions() []PTypeSubstitution          { return x.POpAppMixin.TypeSubstitutions() }
func (x *PEmptySet) ForceSubstitution(ts PTypeSubstitution)          { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PEmptySet) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PEmptySet) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PEmptySet) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PExplicitSet is the case class PExplicitSet(op: PKwOp.Set, callArgs: PDelimited.Comma[PSym.Paren, PExp])(val pos: (Position, Position))
// extends PSetLiteral with PExplicitCollectionLiteral.
type PExplicitSet struct {
	signatures []PTypeSubstitution
	pElementType PType
	PExpBase
	POpAppMixin
	op       *PReserved
	callArgs *PGrouped[*PDelimited[PExp, *PReserved]]
}

func NewPExplicitSet(op *PReserved, callArgs *PGrouped[*PDelimited[PExp, *PReserved]], pos rt.Tuple2[Position, Position]) *PExplicitSet {
	x := &PExplicitSet{op: op, callArgs: callArgs}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = PExplicitCollectionLiteral_Signatures(x)
	x.pElementType = PExplicitCollectionLiteral_PElementType(x)
	return x
}
func (*PExplicitSet) Is_PDefineBody()                   {}
func (*PExplicitSet) Is_POpApp()                        {}
func (*PExplicitSet) Is_PCallKeyword()                  {}
func (*PExplicitSet) Is_PCollectionLiteral()            {}
func (*PExplicitSet) Is_PExplicitCollectionLiteral()    {}
func (*PExplicitSet) Is_PSetLiteral()                         {}
func (*PExplicitSet) ProductPrefix() string             { return "PExplicitSet" }
func (x *PExplicitSet) ProductElements() []any          { return []any{x.op, x.callArgs} }
func (x *PExplicitSet) ConstructFrom(args []any) any {
	return NewPExplicitSet(rt.As[*PReserved](args[0]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PExplicitSet) Op() *PReserved            { return x.op }
func (x *PExplicitSet) CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.callArgs }
func (x *PExplicitSet) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitSet Args"})};return v.Values()};return PCollectionLiteral_Args(x) }
func (x *PExplicitSet) RequirePure() []PExp       { return POpApp_RequirePure(x) }
func (x *PExplicitSet) PElementType() PType       { return x.pElementType }
func (x *PExplicitSet) PCollectionType(pType PType) PType { return PSetLiteral_PCollectionType(pType) }
func (x *PExplicitSet) ExplicitType() rt.Option[PType]    { return PExplicitCollectionLiteral_ExplicitType(x) }
func (x *PExplicitSet) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PExplicitSet) LocalScope() rt.Set[*PDomainType]  { return POpApp_LocalScope(x) }
func (x *PExplicitSet) Signatures() []PTypeSubstitution { if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitSet Signatures"})};return v.Values()};return x.signatures }
func (x *PExplicitSet) TypeSubstitutions() []PTypeSubstitution { return x.POpAppMixin.TypeSubstitutions() }
func (x *PExplicitSet) ForceSubstitution(ts PTypeSubstitution) { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PExplicitSet) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PExplicitSet) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PExplicitSet) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PEmptyMultiset is the case class PEmptyMultiset(op: PKwOp.Multiset, pAnnotatedType: Option[PGrouped[PSym.Bracket, PType]], callArgs: PDelimited.Comma[PSym.Paren, Nothing])
// (val pos: (Position, Position)) extends PMultiSetLiteral with PEmptyCollectionLiteral.
type PEmptyMultiset struct {
	extraLocalTypeVariables rt.Set[*PDomainType]
	PExpBase
	POpAppMixin
	op             *PReserved
	pAnnotatedType rt.Option[*PGrouped[PType]]
	callArgs       *PGrouped[*PDelimited[PExp, *PReserved]]
}

func NewPEmptyMultiset(op *PReserved, pAnnotatedType rt.Option[*PGrouped[PType]], callArgs *PGrouped[*PDelimited[PExp, *PReserved]], pos rt.Tuple2[Position, Position]) *PEmptyMultiset {
	x := &PEmptyMultiset{op: op, pAnnotatedType: pAnnotatedType, callArgs: callArgs}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.extraLocalTypeVariables = PEmptyCollectionLiteral_ExtraLocalTypeVariables(x)
	return x
}
func (*PEmptyMultiset) Is_PDefineBody()                 {}
func (*PEmptyMultiset) Is_POpApp()                      {}
func (*PEmptyMultiset) Is_PCallKeyword()                {}
func (*PEmptyMultiset) Is_PCollectionLiteral()          {}
func (*PEmptyMultiset) Is_PEmptyCollectionLiteral()     {}
func (*PEmptyMultiset) Is_PMultiSetLiteral()                       {}
func (*PEmptyMultiset) ProductPrefix() string           { return "PEmptyMultiset" }
func (x *PEmptyMultiset) ProductElements() []any        { return []any{x.op, x.pAnnotatedType, x.callArgs} }
func (x *PEmptyMultiset) ConstructFrom(args []any) any {
	return NewPEmptyMultiset(rt.As[*PReserved](args[0]), rt.CastOption[*PGrouped[PType]](args[1]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PEmptyMultiset) Op() *PReserved                                  { return x.op }
func (x *PEmptyMultiset) PAnnotatedType() rt.Option[*PGrouped[PType]] { return x.pAnnotatedType }
func (x *PEmptyMultiset) CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.callArgs }
func (x *PEmptyMultiset) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptyMultiset Args"})};return v.Values()};return PCollectionLiteral_Args(x) }
func (x *PEmptyMultiset) RequirePure() []PExp                             { return POpApp_RequirePure(x) }
func (x *PEmptyMultiset) PElementType() PType { if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptyMultiset owner"})};v,k:=sourceParserEmptyLiteralElement(o.collectionLiteral.annotation);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptyMultiset PElementType"})};return v};return PEmptyCollectionLiteral_PElementType(x) }
func (x *PEmptyMultiset) PCollectionType(pType PType) PType               { return PMultiSetLiteral_PCollectionType(pType) }
func (x *PEmptyMultiset) ExplicitType() rt.Option[PType] { if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptyMultiset owner"})};v,k:=sourceParserEmptyLiteralExplicit(o.collectionLiteral.annotation);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptyMultiset ExplicitType"})};return sourcePDelimitedProjection(v)};return PEmptyCollectionLiteral_ExplicitType(x) }
func (x *PEmptyMultiset) ExtraLocalTypeVariables() rt.Set[*PDomainType]   { return x.extraLocalTypeVariables }
func (x *PEmptyMultiset) LocalScope() rt.Set[*PDomainType]                { return POpApp_LocalScope(x) }
func (x *PEmptyMultiset) Signatures() []PTypeSubstitution { if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptyMultiset Signatures"})};return v.Values()};return PEmptyCollectionLiteral_Signatures(x) }
func (x *PEmptyMultiset) TypeSubstitutions() []PTypeSubstitution          { return x.POpAppMixin.TypeSubstitutions() }
func (x *PEmptyMultiset) ForceSubstitution(ts PTypeSubstitution)          { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PEmptyMultiset) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PEmptyMultiset) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PEmptyMultiset) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PExplicitMultiset is the case class PExplicitMultiset(op: PKwOp.Multiset, callArgs: PDelimited.Comma[PSym.Paren, PExp])(val pos: (Position, Position))
// extends PMultiSetLiteral with PExplicitCollectionLiteral.
type PExplicitMultiset struct {
	signatures []PTypeSubstitution
	pElementType PType
	PExpBase
	POpAppMixin
	op       *PReserved
	callArgs *PGrouped[*PDelimited[PExp, *PReserved]]
}

func NewPExplicitMultiset(op *PReserved, callArgs *PGrouped[*PDelimited[PExp, *PReserved]], pos rt.Tuple2[Position, Position]) *PExplicitMultiset {
	x := &PExplicitMultiset{op: op, callArgs: callArgs}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = PExplicitCollectionLiteral_Signatures(x)
	x.pElementType = PExplicitCollectionLiteral_PElementType(x)
	return x
}
func (*PExplicitMultiset) Is_PDefineBody()                   {}
func (*PExplicitMultiset) Is_POpApp()                        {}
func (*PExplicitMultiset) Is_PCallKeyword()                  {}
func (*PExplicitMultiset) Is_PCollectionLiteral()            {}
func (*PExplicitMultiset) Is_PExplicitCollectionLiteral()    {}
func (*PExplicitMultiset) Is_PMultiSetLiteral()                         {}
func (*PExplicitMultiset) ProductPrefix() string             { return "PExplicitMultiset" }
func (x *PExplicitMultiset) ProductElements() []any          { return []any{x.op, x.callArgs} }
func (x *PExplicitMultiset) ConstructFrom(args []any) any {
	return NewPExplicitMultiset(rt.As[*PReserved](args[0]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PExplicitMultiset) Op() *PReserved            { return x.op }
func (x *PExplicitMultiset) CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.callArgs }
func (x *PExplicitMultiset) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitMultiset Args"})};return v.Values()};return PCollectionLiteral_Args(x) }
func (x *PExplicitMultiset) RequirePure() []PExp       { return POpApp_RequirePure(x) }
func (x *PExplicitMultiset) PElementType() PType       { return x.pElementType }
func (x *PExplicitMultiset) PCollectionType(pType PType) PType { return PMultiSetLiteral_PCollectionType(pType) }
func (x *PExplicitMultiset) ExplicitType() rt.Option[PType]    { return PExplicitCollectionLiteral_ExplicitType(x) }
func (x *PExplicitMultiset) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PExplicitMultiset) LocalScope() rt.Set[*PDomainType]  { return POpApp_LocalScope(x) }
func (x *PExplicitMultiset) Signatures() []PTypeSubstitution { if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitMultiset Signatures"})};return v.Values()};return x.signatures }
func (x *PExplicitMultiset) TypeSubstitutions() []PTypeSubstitution { return x.POpAppMixin.TypeSubstitutions() }
func (x *PExplicitMultiset) ForceSubstitution(ts PTypeSubstitution) { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PExplicitMultiset) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PExplicitMultiset) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PExplicitMultiset) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// [low..high)
// PRangeSeq is the case class PRangeSeq(l: PSymOp.LBracket, low: PExp, ds: PSymOp.DotDot, high: PExp, r: PSymOp.RParen)
// (val pos: (Position, Position)) extends POpApp.
type PRangeSeq struct {
	PExpBase
	POpAppMixin
	l          *PReserved
	low        PExp
	ds         *PReserved
	high       PExp
	r          *PReserved
	signatures []PTypeSubstitution
}

func NewPRangeSeq(l *PReserved, low PExp, ds *PReserved, high PExp, r *PReserved, pos rt.Tuple2[Position, Position]) *PRangeSeq {
	x := &PRangeSeq{l: l, low: low, ds: ds, high: high, r: r}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(
		rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.Int()),
		rt.T2[string, PType](POpAppObj.PArgS(1), TypeHelper.Int()),
		rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.MakeSeq(TypeHelper.Int())),
	))}
	return x
}
func (*PRangeSeq) Is_PDefineBody()           {}
func (*PRangeSeq) Is_POpApp()                {}
func (*PRangeSeq) ProductPrefix() string     { return "PRangeSeq" }
func (x *PRangeSeq) ProductElements() []any  { return []any{x.l, x.low, x.ds, x.high, x.r} }
func (x *PRangeSeq) ConstructFrom(args []any) any {
	return NewPRangeSeq(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[*PReserved](args[2]), rt.As[PExp](args[3]), rt.As[*PReserved](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PRangeSeq) L() *PReserved  { return x.l }
func (x *PRangeSeq) Low() PExp      { return x.low }
func (x *PRangeSeq) Ds() *PReserved { return x.ds }
func (x *PRangeSeq) High() PExp     { return x.high }
func (x *PRangeSeq) R() *PReserved  { return x.r }

// Args is override val args = Seq(low, high).
func (x *PRangeSeq) Args() []PExp { return []PExp{x.low, x.high} }

// Signatures is override val signatures: List[PTypeSubstitution].
func (x *PRangeSeq) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PRangeSeq) RequirePure() []PExp                            { return POpApp_RequirePure(x) }
func (x *PRangeSeq) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PRangeSeq) LocalScope() rt.Set[*PDomainType]               { return POpApp_LocalScope(x) }
func (x *PRangeSeq) TypeSubstitutions() []PTypeSubstitution         { return x.POpAppMixin.TypeSubstitutions() }
func (x *PRangeSeq) ForceSubstitution(ts PTypeSubstitution)         { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PRangeSeq) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PRangeSeq) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PRangeSeq) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PLookup is the case class PLookup(base: PExp, l: PSymOp.LBracket, idx: PExp, r: PSymOp.RBracket)(val pos: (Position, Position)) extends POpApp.
type PLookup struct {
	PExpBase
	POpAppMixin
	base     PExp
	l        *PReserved
	idx      PExp
	r        *PReserved
	keyType  *PDomainType
	signatures []PTypeSubstitution
}

func NewPLookup(base PExp, l *PReserved, idx PExp, r *PReserved, pos rt.Tuple2[Position, Position]) *PLookup {
	x := &PLookup{base: base, l: l, idx: idx, r: r}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.keyType = POpAppObj.PArg(1)
	x.signatures = []PTypeSubstitution{
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeSeq(POpAppObj.PRes())),
			rt.T2[string, PType](POpAppObj.PArgS(1), TypeHelper.Int()),
		)),
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeMap(x.keyType, POpAppObj.PRes())),
		)),
	}
	return x
}
func (*PLookup) Is_PDefineBody()           {}
func (*PLookup) Is_POpApp()                {}
func (*PLookup) ProductPrefix() string     { return "PLookup" }
func (x *PLookup) ProductElements() []any  { return []any{x.base, x.l, x.idx, x.r} }
func (x *PLookup) ConstructFrom(args []any) any {
	return NewPLookup(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[PExp](args[2]), rt.As[*PReserved](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PLookup) Base() PExp      { return x.base }
func (x *PLookup) L() *PReserved   { return x.l }
func (x *PLookup) Idx() PExp       { return x.idx }
func (x *PLookup) R() *PReserved   { return x.r }

// KeyType is val keyType: PDomainType = POpApp.pArg(1).
func (x *PLookup) KeyType() *PDomainType { return x.keyType }

// Args is override val args = Seq(base, idx).
func (x *PLookup) Args() []PExp { return []PExp{x.base, x.idx} }

// ExtraLocalTypeVariables is override val extraLocalTypeVariables: Set[PDomainType] = Set(keyType).
func (x *PLookup) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return rt.SetOf[*PDomainType](x.keyType) }

// Signatures is override val signatures: List[PTypeSubstitution].
func (x *PLookup) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PLookup) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PLookup) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PLookup) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PLookup) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PLookup) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PLookup) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PLookup) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PSeqSlice is the case class PSeqSlice(seq: PExp, l: PSymOp.LBracket, s: Option[PExp], d: PSymOp.DotDot, e: Option[PExp],
// r: PSymOp.RBracket)(val pos: (Position, Position)) extends POpApp.
type PSeqSlice struct {
	PExpBase
	POpAppMixin
	seq         PExp
	l           *PReserved
	s           rt.Option[PExp]
	d           *PReserved
	e           rt.Option[PExp]
	r           *PReserved
	elementType *PDomainType
	signatures  []PTypeSubstitution
}

func NewPSeqSlice(seq PExp, l *PReserved, s rt.Option[PExp], d *PReserved, e rt.Option[PExp], r *PReserved, pos rt.Tuple2[Position, Position]) *PSeqSlice {
	x := &PSeqSlice{seq: seq, l: l, s: s, d: d, e: e, r: r}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.elementType = PTypeVar.Apply("#E")
	// List(Map(POpApp.pArgS(0) -> MakeSeq(elementType), POpApp.pResS -> MakeSeq(elementType)) ++ ((s, e) match {
	//   case (Some(_), Some(_)) => Map(POpApp.pArgS(1) -> Int, POpApp.pArgS(2) -> Int)
	//   case (Some(_), None) | (None, Some(_)) => Map(POpApp.pArgS(1) -> Int)
	//   case (None, None) => Map()
	// }))
	m := rt.MapOf(
		rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeSeq(x.elementType)),
		rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.MakeSeq(x.elementType)),
	)
	sSome, eSome := s.IsDefined(), e.IsDefined()
	switch {
	case sSome && eSome:
		m = m.Updated(POpAppObj.PArgS(1), TypeHelper.Int()).Updated(POpAppObj.PArgS(2), TypeHelper.Int())
	case sSome || eSome:
		m = m.Updated(POpAppObj.PArgS(1), TypeHelper.Int())
	}
	x.signatures = []PTypeSubstitution{PTypeSubstitutionObj.Apply(m)}
	return x
}
func (*PSeqSlice) Is_PDefineBody()           {}
func (*PSeqSlice) Is_POpApp()                {}
func (*PSeqSlice) ProductPrefix() string     { return "PSeqSlice" }
func (x *PSeqSlice) ProductElements() []any  { return []any{x.seq, x.l, x.s, x.d, x.e, x.r} }
func (x *PSeqSlice) ConstructFrom(args []any) any {
	return NewPSeqSlice(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.CastOption[PExp](args[2]), rt.As[*PReserved](args[3]), rt.CastOption[PExp](args[4]), rt.As[*PReserved](args[5]), rt.As[rt.Tuple2[Position, Position]](args[6]))
}
func (x *PSeqSlice) Seq() PExp             { return x.seq }
func (x *PSeqSlice) L() *PReserved         { return x.l }
func (x *PSeqSlice) S() rt.Option[PExp]    { return x.s }
func (x *PSeqSlice) D() *PReserved         { return x.d }
func (x *PSeqSlice) E() rt.Option[PExp]    { return x.e }
func (x *PSeqSlice) R() *PReserved         { return x.r }

// ElementType is val elementType = PTypeVar("#E").
func (x *PSeqSlice) ElementType() *PDomainType { return x.elementType }

// ExtraLocalTypeVariables is override val extraLocalTypeVariables = Set(elementType).
func (x *PSeqSlice) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return rt.SetOf[*PDomainType](x.elementType) }

// Args is override val args = seq +: (s.toSeq ++ e.toSeq).
func (x *PSeqSlice) Args() []PExp { return rt.Prepend(x.seq, rt.Concat(x.s.ToSeq(), x.e.ToSeq())) }

// Signatures is override val signatures: List[PTypeSubstitution].
func (x *PSeqSlice) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PSeqSlice) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PSeqSlice) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PSeqSlice) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PSeqSlice) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PSeqSlice) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PSeqSlice) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PSeqSlice) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PUpdate is the case class PUpdate(base: PExp, l: PSymOp.LBracket, key: PExp, a: PSymOp.Assign, value: PExp, r: PSymOp.RBracket)
// (val pos: (Position, Position)) extends POpApp.
type PUpdate struct {
	PExpBase
	POpAppMixin
	base        PExp
	l           *PReserved
	key         PExp
	a           *PReserved
	value       PExp
	r           *PReserved
	keyType     *PDomainType
	elementType *PDomainType
	signatures  []PTypeSubstitution
}

func NewPUpdate(base PExp, l *PReserved, key PExp, a *PReserved, value PExp, r *PReserved, pos rt.Tuple2[Position, Position]) *PUpdate {
	x := &PUpdate{base: base, l: l, key: key, a: a, value: value, r: r}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.keyType = POpAppObj.PArg(1)
	x.elementType = POpAppObj.PArg(2)
	x.signatures = []PTypeSubstitution{
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeSeq(x.elementType)),
			rt.T2[string, PType](POpAppObj.PArgS(1), TypeHelper.Int()),
			rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.MakeSeq(x.elementType)),
		)),
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeMap(x.keyType, x.elementType)),
			rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.MakeMap(x.keyType, x.elementType)),
		)),
	}
	return x
}
func (*PUpdate) Is_PDefineBody()           {}
func (*PUpdate) Is_POpApp()                {}
func (*PUpdate) ProductPrefix() string     { return "PUpdate" }
func (x *PUpdate) ProductElements() []any  { return []any{x.base, x.l, x.key, x.a, x.value, x.r} }
func (x *PUpdate) ConstructFrom(args []any) any {
	return NewPUpdate(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[PExp](args[2]), rt.As[*PReserved](args[3]), rt.As[PExp](args[4]), rt.As[*PReserved](args[5]), rt.As[rt.Tuple2[Position, Position]](args[6]))
}
func (x *PUpdate) Base() PExp      { return x.base }
func (x *PUpdate) L() *PReserved   { return x.l }
func (x *PUpdate) Key() PExp       { return x.key }
func (x *PUpdate) A() *PReserved   { return x.a }
func (x *PUpdate) Value() PExp     { return x.value }
func (x *PUpdate) R() *PReserved   { return x.r }

// KeyType is val keyType: PDomainType = POpApp.pArg(1).
func (x *PUpdate) KeyType() *PDomainType { return x.keyType }

// ElementType is val elementType: PDomainType = POpApp.pArg(2).
func (x *PUpdate) ElementType() *PDomainType { return x.elementType }

// Args is override val args = Seq(base, key, value).
func (x *PUpdate) Args() []PExp { return []PExp{x.base, x.key, x.value} }

// ExtraLocalTypeVariables is override val extraLocalTypeVariables: Set[PDomainType] = Set(keyType, elementType).
func (x *PUpdate) ExtraLocalTypeVariables() rt.Set[*PDomainType] {
	return rt.SetOf[*PDomainType](x.keyType, x.elementType)
}

// Signatures is override val signatures: List[PTypeSubstitution].
func (x *PUpdate) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PUpdate) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PUpdate) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PUpdate) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PUpdate) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PUpdate) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PUpdate) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PUpdate) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PSize is the case class PSize(l: PSymOp.Or, seq: PExp, r: PSymOp.Or)(val pos: (Position, Position)) extends POpApp.
type PSize struct {
	PExpBase
	POpAppMixin
	l           *PReserved
	seq         PExp
	r           *PReserved
	keyType     *PDomainType
	elementType *PDomainType
	signatures  []PTypeSubstitution
}

func NewPSize(l *PReserved, seq PExp, r *PReserved, pos rt.Tuple2[Position, Position]) *PSize {
	x := &PSize{l: l, seq: seq, r: r}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.keyType = PTypeVar.Apply("#K")
	x.elementType = PTypeVar.Apply("#E")
	x.signatures = []PTypeSubstitution{
		// Maps:
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeSeq(x.elementType)),
			rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.Int()),
		)),
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeSet(x.elementType)),
			rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.Int()),
		)),
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeMultiset(x.elementType)),
			rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.Int()),
		)),
		PTypeSubstitutionObj.Apply(rt.MapOf(
			rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeMap(x.keyType, x.elementType)),
			rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.Int()),
		)),
	}
	return x
}
func (*PSize) Is_PDefineBody()           {}
func (*PSize) Is_POpApp()                {}
func (*PSize) ProductPrefix() string     { return "PSize" }
func (x *PSize) ProductElements() []any  { return []any{x.l, x.seq, x.r} }
func (x *PSize) ConstructFrom(args []any) any {
	return NewPSize(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[*PReserved](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PSize) L() *PReserved   { return x.l }
func (x *PSize) Seq() PExp       { return x.seq }
func (x *PSize) R() *PReserved   { return x.r }

// KeyType is val keyType: PDomainType = PTypeVar("#K").
func (x *PSize) KeyType() *PDomainType { return x.keyType }

// ElementType is val elementType: PDomainType = PTypeVar("#E").
func (x *PSize) ElementType() *PDomainType { return x.elementType }

// ExtraLocalTypeVariables is override val extraLocalTypeVariables: Set[PDomainType] = Set(keyType, elementType).
func (x *PSize) ExtraLocalTypeVariables() rt.Set[*PDomainType] {
	return rt.SetOf[*PDomainType](x.keyType, x.elementType)
}

// Args is override val args = Seq(seq).
func (x *PSize) Args() []PExp { return []PExp{x.seq} }

// Signatures is override val signatures: List[PTypeSubstitution].
func (x *PSize) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PSize) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PSize) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PSize) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PSize) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PSize) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PSize) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PSize) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

/* ** Maps */
// PMapLiteral is the sealed trait PMapLiteral extends POpApp.
type PMapLiteral interface {
	POpApp
	Is_PMapLiteral()
	CallArgs() *PGrouped[*PDelimited[*PMaplet, *PReserved]]
	PKeyType() PType
	PValueType() PType
	PMapType(keyType PType, valueType PType) PType
}

// PMapLiteral_Args is override def args: Seq[PExp] = callArgs.inner.toSeq.
func PMapLiteral_Args(self PMapLiteral) []PExp { return rt.Up[PExp](self.CallArgs().Inner().ToSeq()) }

// PMapLiteral_PMapType is def pMapType(keyType: PType, valueType: PType): PType =
// if (keyType.isUnknown || valueType.isUnknown) PUnknown() else MakeMap(keyType, valueType).
func PMapLiteral_PMapType(keyType PType, valueType PType) PType {
	if keyType.IsUnknown() || valueType.IsUnknown() {
		return NewPUnknown()
	}
	return TypeHelper.MakeMap(keyType, valueType)
}

// PEmptyMap is the case class PEmptyMap(op: PKwOp.Map, pAnnotatedType: Option[PGrouped[PSym.Bracket, PPairArgument[PType, PType]]],
// callArgs: PDelimited.Comma[PSym.Paren, Nothing])(val pos: (Position, Position)) extends PMapLiteral.
type PEmptyMap struct {
	extraLocalTypeVariables rt.Set[*PDomainType]
	PExpBase
	POpAppMixin
	op             *PReserved
	pAnnotatedType rt.Option[*PGrouped[*PPairArgument[PType, PType]]]
	callArgs       *PGrouped[*PDelimited[*PMaplet, *PReserved]]
}

func NewPEmptyMap(op *PReserved, pAnnotatedType rt.Option[*PGrouped[*PPairArgument[PType, PType]]], callArgs *PGrouped[*PDelimited[*PMaplet, *PReserved]], pos rt.Tuple2[Position, Position]) *PEmptyMap {
	x := &PEmptyMap{op: op, pAnnotatedType: pAnnotatedType, callArgs: callArgs}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.extraLocalTypeVariables = x.collectExtraLocalTypeVariables()
	return x
}
func (*PEmptyMap) Is_PDefineBody()           {}
func (*PEmptyMap) Is_POpApp()                {}
func (*PEmptyMap) Is_PMapLiteral()           {}
func (*PEmptyMap) ProductPrefix() string     { return "PEmptyMap" }
func (x *PEmptyMap) ProductElements() []any  { return []any{x.op, x.pAnnotatedType, x.callArgs} }
func (x *PEmptyMap) ConstructFrom(args []any) any {
	return NewPEmptyMap(rt.As[*PReserved](args[0]), rt.CastOption[*PGrouped[*PPairArgument[PType, PType]]](args[1]), rt.As[*PGrouped[*PDelimited[*PMaplet, *PReserved]]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PEmptyMap) Op() *PReserved     { return x.op }
func (x *PEmptyMap) PAnnotatedType() rt.Option[*PGrouped[*PPairArgument[PType, PType]]] { return x.pAnnotatedType }
func (x *PEmptyMap) CallArgs() *PGrouped[*PDelimited[*PMaplet, *PReserved]] { return x.callArgs }

// Args is override val args = Seq().
func (x *PEmptyMap) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map args"})};return v.Values()};return []PExp{} }

// PKeyType is override def pKeyType = pAnnotatedType.map(_.inner.first).getOrElse(PTypeVar("#K")).
func (x *PEmptyMap) PKeyType() PType {
    if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map owner"})};v,k:=sourceParserEmptyMapComponent(o.mapLiteral.annotation,true);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map component"})};return v}
	if a, ok := x.pAnnotatedType.Unpack(); ok {
		return a.Inner().First()
	}
	return PTypeVar.Apply("#K")
}

// PValueType is override def pValueType = pAnnotatedType.map(_.inner.second).getOrElse(PTypeVar("#E")).
func (x *PEmptyMap) PValueType() PType {
    if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map owner"})};v,k:=sourceParserEmptyMapComponent(o.mapLiteral.annotation,false);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map component"})};return v}
	if a, ok := x.pAnnotatedType.Unpack(); ok {
		return a.Inner().Second()
	}
	return PTypeVar.Apply("#E")
}

// ExtraLocalTypeVariables is override val extraLocalTypeVariables: Set[PDomainType] = Set(pKeyType, pValueType) collect
// { case t: PDomainType if t.isTypeVar => t }.
func (x *PEmptyMap) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return x.extraLocalTypeVariables }

func (x *PEmptyMap) collectExtraLocalTypeVariables() rt.Set[*PDomainType] {
	out := rt.EmptySet[*PDomainType]()
	for _, t := range []PType{x.PKeyType(), x.PValueType()} {
		if pdt, ok := t.(*PDomainType); ok && pdt.IsTypeVar() {
			out = out.Plus(pdt)
		}
	}
	return out
}

// Signatures is override val signatures: List[PTypeSubstitution] = List(Map(POpApp.pResS -> pMapType(pKeyType, pValueType))).
func (x *PEmptyMap) Signatures() []PTypeSubstitution {
    if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Empty Map signatures"})};return v.Values()}
	return []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(rt.T2[string, PType](POpAppObj.PResS(), x.PMapType(x.PKeyType(), x.PValueType()))))}
}

// PMapType is the trait member pMapType.
func (x *PEmptyMap) PMapType(keyType PType, valueType PType) PType { return PMapLiteral_PMapType(keyType, valueType) }

// ExplicitType is def explicitType: Option[(PType, PType)] = pAnnotatedType.map(t => (t.inner.first, t.inner.second)).
func (x *PEmptyMap) ExplicitType() rt.Option[rt.Tuple2[PType, PType]] {
    if x.sourceOp!=nil{
        o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map owner"})}
        v,k:=sourceParserEmptyMapExplicit(o.mapLiteral.annotation);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty Map explicit type"})}
        if v.IsEmpty(){return rt.None[rt.Tuple2[PType,PType]]()}
        pair:=v.Get();return rt.Some(rt.T2(pair.first,pair.second))
    }
	return x.pAnnotatedType.Map(func(t *PGrouped[*PPairArgument[PType, PType]]) rt.Tuple2[PType, PType] {
		return rt.T2[PType, PType](t.Inner().First(), t.Inner().Second())
	})
}
func (x *PEmptyMap) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PEmptyMap) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PEmptyMap) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PEmptyMap) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PEmptyMap) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PEmptyMap) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PEmptyMap) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PExplicitMap is the case class PExplicitMap(op: PKwOp.Map, callArgs: PDelimited.Comma[PSym.Paren, PMaplet])(val pos: (Position, Position))
// extends PMapLiteral.
type PExplicitMap struct {
	PExpBase
	POpAppMixin
	op       *PReserved
	callArgs *PGrouped[*PDelimited[*PMaplet, *PReserved]]
}

func NewPExplicitMap(op *PReserved, callArgs *PGrouped[*PDelimited[*PMaplet, *PReserved]], pos rt.Tuple2[Position, Position]) *PExplicitMap {
	x := &PExplicitMap{op: op, callArgs: callArgs}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	return x
}
func (*PExplicitMap) Is_PDefineBody()           {}
func (*PExplicitMap) Is_POpApp()                {}
func (*PExplicitMap) Is_PMapLiteral()           {}
func (*PExplicitMap) ProductPrefix() string     { return "PExplicitMap" }
func (x *PExplicitMap) ProductElements() []any  { return []any{x.op, x.callArgs} }
func (x *PExplicitMap) ConstructFrom(args []any) any {
	return NewPExplicitMap(rt.As[*PReserved](args[0]), rt.As[*PGrouped[*PDelimited[*PMaplet, *PReserved]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PExplicitMap) Op() *PReserved     { return x.op }
func (x *PExplicitMap) CallArgs() *PGrouped[*PDelimited[*PMaplet, *PReserved]] { return x.callArgs }
func (x *PExplicitMap) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Map args"})};return v.Values()};return PMapLiteral_Args(x) }

// PKeyType is override def pKeyType: PType = callArgs.inner.head.key.typ.
func (x *PExplicitMap) PKeyType() PType { if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Map owner"})};v,k:=sourceParserExplicitMapComponent(o.mapLiteral.group,true);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Map component"})};return v};return x.callArgs.Inner().Head().Key().Typ() }

// PValueType is override def pValueType: PType = callArgs.inner.head.value.typ.
func (x *PExplicitMap) PValueType() PType { if x.sourceOp!=nil{o,k:=sourceParserOpFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Map owner"})};v,k:=sourceParserExplicitMapComponent(o.mapLiteral.group,false);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit Map component"})};return v};return x.callArgs.Inner().Head().Value().Typ() }

// Signatures is override def signatures: List[PTypeSubstitution] = List((0 until callArgs.inner.length).map {
// case 0 => POpApp.pResS -> POpApp.pArg(0); case n => POpApp.pArgS(n) -> POpApp.pArg(0) }.toMap).
func (x *PExplicitMap) Signatures() []PTypeSubstitution {
    if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Explicit Map signatures"})};return v.Values()}
	m := rt.EmptyMap[string, PType]()
	n := x.callArgs.Inner().ToSeq()
	for i := range n {
		if i == 0 {
			m = m.Updated(POpAppObj.PResS(), POpAppObj.PArg(0))
		} else {
			m = m.Updated(POpAppObj.PArgS(i), POpAppObj.PArg(0))
		}
	}
	return []PTypeSubstitution{PTypeSubstitutionObj.Apply(m)}
}

// PMapType is the trait member pMapType.
func (x *PExplicitMap) PMapType(keyType PType, valueType PType) PType { return PMapLiteral_PMapType(keyType, valueType) }
func (x *PExplicitMap) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PExplicitMap) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PExplicitMap) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PExplicitMap) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PExplicitMap) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PExplicitMap) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PExplicitMap) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PExplicitMap) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

/**
 * A key-value pair (i.e., an entry of an `PExplicitMap`) is
 * considered to be a singleton map literal itself.
 */
// PMaplet is the case class PMaplet(key: PExp, a: PSymOp.Assign, value: PExp)(val pos: (Position, Position)) extends POpApp.
type PMaplet struct {
	PExpBase
	POpAppMixin
	key        PExp
	a          *PReserved
	value      PExp
	signatures []PTypeSubstitution
}

func NewPMaplet(key PExp, a *PReserved, value PExp, pos rt.Tuple2[Position, Position]) *PMaplet {
	x := &PMaplet{key: key, a: a, value: value}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.signatures = []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.MakeMap(POpAppObj.PArg(0), POpAppObj.PArg(1)))))}
	return x
}
func (*PMaplet) Is_PDefineBody()           {}
func (*PMaplet) Is_POpApp()                {}
func (*PMaplet) ProductPrefix() string     { return "PMaplet" }
func (x *PMaplet) ProductElements() []any  { return []any{x.key, x.a, x.value} }
func (x *PMaplet) ConstructFrom(args []any) any {
	return NewPMaplet(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[PExp](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PMaplet) Key() PExp     { return x.key }
func (x *PMaplet) A() *PReserved { return x.a }
func (x *PMaplet) Value() PExp   { return x.value }

// Args is override def args: Seq[PExp] = Seq(key, value).
func (x *PMaplet) Args() []PExp { if x.sourceOp!=nil{v,k:=sourceParserOpArgs(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Maplet args"})};return v.Values()};return []PExp{x.key, x.value} }

// Signatures is override def signatures: List[PTypeSubstitution] = List(Map(POpApp.pResS -> MakeMap(POpApp.pArg(0), POpApp.pArg(1)))).
func (x *PMaplet) Signatures() []PTypeSubstitution { if x.sourceOp!=nil{v,k:=sourceParserOpSignatures(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Maplet signatures"})};return v.Values()};return x.signatures }
func (x *PMaplet) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PMaplet) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return POpApp_ExtraLocalTypeVariables(x) }
func (x *PMaplet) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PMaplet) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PMaplet) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PMaplet) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PMaplet) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PMaplet) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PStmt is the trait PStmt extends PNode.
type PStmt interface {
	PNode
	Is_PStmt()
}


// PAnnotatedStmt is the case class PAnnotatedStmt(annotation: PAnnotation, stmt: PStmt)(val pos: (Position, Position)) extends PStmt.
type PAnnotatedStmt struct {
	annotation *PAnnotation
	stmt PStmt
	PNodeBase
}

func NewPAnnotatedStmt(annotation *PAnnotation, stmt PStmt, pos rt.Tuple2[Position, Position]) *PAnnotatedStmt {
	x := &PAnnotatedStmt{	annotation: annotation,
	stmt: stmt,}
	x.InitPNode(x, pos)
	return x
}
func (*PAnnotatedStmt) Is_PStmt() {}
func (*PAnnotatedStmt) ProductPrefix() string     { return "PAnnotatedStmt" }
func (x *PAnnotatedStmt) ProductElements() []any { return []any{x.annotation, x.stmt} }
func (x *PAnnotatedStmt) ConstructFrom(args []any) any {
	return NewPAnnotatedStmt(rt.As[*PAnnotation](args[0]), rt.As[PStmt](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PAnnotatedStmt) Annotation() *PAnnotation { return x.annotation }
func (x *PAnnotatedStmt) Stmt() PStmt { return x.stmt }

// PSeqn is the case class PSeqn(ss: PDelimited.Block[PStmt])(val pos: (Position, Position)) extends PStmt with PScope with PDefineBody with RLeftSpace.
// PDelimited.Block[T] = PGrouped[PSym.Brace, PDelimited[T, PSym.OptionSemi]].
type PSeqn struct {
	PNodeBase
	PScopeMixin
	ss *PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]]
    sourceSeqn *sourcePSeqnOwner
}

func NewPSeqn(ss *PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]], pos rt.Tuple2[Position, Position]) *PSeqn {
	x := &PSeqn{ss: ss}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PSeqn) Is_PStmt()               {}
func (*PSeqn) Is_PDefineBody()         {}
func (*PSeqn) Is_RReformatPad()        {}
func (*PSeqn) Is_RLeftSpace()          {}
func (*PSeqn) ProductPrefix() string   { return "PSeqn" }
func (x *PSeqn) ProductElements() []any { return []any{x.ss} }
func (x *PSeqn) ConstructFrom(args []any) any {
	return NewPSeqn(rt.As[*PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]]](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PSeqn) Ss() *PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]] { return x.ss }
func (*PSeqn) LeftPad() rt.Option[RNode]  { return RLeftSpace_LeftPad() }
func (*PSeqn) RightNest() bool            { return RReformatPad_RightNest() }
func (*PSeqn) RightGroup() bool           { return RReformatPad_RightGroup() }
func (*PSeqn) RightPad() rt.Option[RNode] { return RReformatPad_RightPad() }


// PMacroSeqn is // PSeqn representing the expanded body of a statement macro.
// Unlike a normal PSeqn, it does not represent its own scope.
// Is created only temporarily during macro expansion and eliminated (i.e., expanded into the surrounding scope)
// before translation.
  // the case class PMacroSeqn(ss: PDelimited.Block[PStmt])(val pos: (Position, Position)) extends PStmt.
type PMacroSeqn struct {
	ss *PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]]
	PNodeBase
}

func NewPMacroSeqn(ss *PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]], pos rt.Tuple2[Position, Position]) *PMacroSeqn {
	x := &PMacroSeqn{	ss: ss,}
	x.InitPNode(x, pos)
	return x
}
func (*PMacroSeqn) Is_PStmt() {}
func (*PMacroSeqn) ProductPrefix() string     { return "PMacroSeqn" }
func (x *PMacroSeqn) ProductElements() []any { return []any{x.ss} }
func (x *PMacroSeqn) ConstructFrom(args []any) any {
	return NewPMacroSeqn(rt.As[*PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]]](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PMacroSeqn) Ss() *PGrouped[*PDelimited[PStmt, *ND[rt.Option[*PReserved]]]] { return x.ss }

// PFold is the case class PFold(fold: PKw.Fold, e: PExp)(val pos: (Position, Position)) extends PStmt.
type PFold struct {
	fold *PReserved
	e PExp
	PNodeBase
}

func NewPFold(fold *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PFold {
	x := &PFold{	fold: fold,
	e: e,}
	x.InitPNode(x, pos)
	return x
}
func (*PFold) Is_PStmt() {}
func (*PFold) ProductPrefix() string     { return "PFold" }
func (x *PFold) ProductElements() []any { return []any{x.fold, x.e} }
func (x *PFold) ConstructFrom(args []any) any {
	return NewPFold(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PFold) Fold() *PReserved { return x.fold }
func (x *PFold) E() PExp { return x.e }

// PUnfold is the case class PUnfold(unfold: PKw.Unfold, e: PExp)(val pos: (Position, Position)) extends PStmt.
type PUnfold struct {
	unfold *PReserved
	e PExp
	PNodeBase
}

func NewPUnfold(unfold *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PUnfold {
	x := &PUnfold{	unfold: unfold,
	e: e,}
	x.InitPNode(x, pos)
	return x
}
func (*PUnfold) Is_PStmt() {}
func (*PUnfold) ProductPrefix() string     { return "PUnfold" }
func (x *PUnfold) ProductElements() []any { return []any{x.unfold, x.e} }
func (x *PUnfold) ConstructFrom(args []any) any {
	return NewPUnfold(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PUnfold) Unfold() *PReserved { return x.unfold }
func (x *PUnfold) E() PExp { return x.e }

// PExhale is the case class PExhale(exhale: PKw.Exhale, e: PExp)(val pos: (Position, Position)) extends PStmt.
type PExhale struct {
	exhale *PReserved
	e PExp
	PNodeBase
}

func NewPExhale(exhale *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PExhale {
	x := &PExhale{	exhale: exhale,
	e: e,}
	x.InitPNode(x, pos)
	return x
}
func (*PExhale) Is_PStmt() {}
func (*PExhale) ProductPrefix() string     { return "PExhale" }
func (x *PExhale) ProductElements() []any { return []any{x.exhale, x.e} }
func (x *PExhale) ConstructFrom(args []any) any {
	return NewPExhale(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PExhale) Exhale() *PReserved { return x.exhale }
func (x *PExhale) E() PExp { return x.e }

// PAssert is the case class PAssert(assert: PKw.Assert, e: PExp)(val pos: (Position, Position)) extends PStmt.
type PAssert struct {
	assert *PReserved
	e PExp
	PNodeBase
}

func NewPAssert(assert *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PAssert {
	x := &PAssert{	assert: assert,
	e: e,}
	x.InitPNode(x, pos)
	return x
}
func (*PAssert) Is_PStmt() {}
func (*PAssert) ProductPrefix() string     { return "PAssert" }
func (x *PAssert) ProductElements() []any { return []any{x.assert, x.e} }
func (x *PAssert) ConstructFrom(args []any) any {
	return NewPAssert(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PAssert) Assert() *PReserved { return x.assert }
func (x *PAssert) E() PExp { return x.e }

// PAssume is the case class PAssume(assume: PKw.Assume, e: PExp)(val pos: (Position, Position)) extends PStmt.
type PAssume struct {
	assume *PReserved
	e PExp
	PNodeBase
}

func NewPAssume(assume *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PAssume {
	x := &PAssume{	assume: assume,
	e: e,}
	x.InitPNode(x, pos)
	return x
}
func (*PAssume) Is_PStmt() {}
func (*PAssume) ProductPrefix() string     { return "PAssume" }
func (x *PAssume) ProductElements() []any { return []any{x.assume, x.e} }
func (x *PAssume) ConstructFrom(args []any) any {
	return NewPAssume(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PAssume) Assume() *PReserved { return x.assume }
func (x *PAssume) E() PExp { return x.e }

// PInhale is the case class PInhale(inhale: PKw.Inhale, e: PExp)(val pos: (Position, Position)) extends PStmt.
type PInhale struct {
	inhale *PReserved
	e PExp
	PNodeBase
}

func NewPInhale(inhale *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PInhale {
	x := &PInhale{	inhale: inhale,
	e: e,}
	x.InitPNode(x, pos)
	return x
}
func (*PInhale) Is_PStmt() {}
func (*PInhale) ProductPrefix() string     { return "PInhale" }
func (x *PInhale) ProductElements() []any { return []any{x.inhale, x.e} }
func (x *PInhale) ConstructFrom(args []any) any {
	return NewPInhale(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PInhale) Inhale() *PReserved { return x.inhale }
func (x *PInhale) E() PExp { return x.e }

// PPackageWand is the case class PPackageWand(pckg: PKw.Package, e: PExp, proofScript: Option[PSeqn])(val pos: (Position, Position)) extends PStmt.
type PPackageWand struct {
    sourcePackage *sourcePPackageWandOwner
	pckg *PReserved
	e PExp
	proofScript rt.Option[*PSeqn]
	PNodeBase
}

func NewPPackageWand(pckg *PReserved, e PExp, proofScript rt.Option[*PSeqn], pos rt.Tuple2[Position, Position]) *PPackageWand {
	x := &PPackageWand{	pckg: pckg,
	e: e,
	proofScript: proofScript,}
	x.InitPNode(x, pos)
	return x
}
func (*PPackageWand) Is_PStmt() {}
func (*PPackageWand) ProductPrefix() string     { return "PPackageWand" }
func (x *PPackageWand) ProductElements() []any { return []any{x.pckg, x.e, x.proofScript} }
func (x *PPackageWand) ConstructFrom(args []any) any {
	return NewPPackageWand(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.CastOption[*PSeqn](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PPackageWand) Pckg() *PReserved { return x.pckg }
func (x *PPackageWand) E() PExp { return x.e }
func (x *PPackageWand) ProofScript() rt.Option[*PSeqn] { return x.proofScript }

// PApplyWand is the case class PApplyWand(apply: PKw.Apply, e: PExp)(val pos: (Position, Position)) extends PStmt.
type PApplyWand struct {
	apply_ *PReserved
	e PExp
	PNodeBase
}

func NewPApplyWand(apply_ *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PApplyWand {
	x := &PApplyWand{	apply_: apply_,
	e: e,}
	x.InitPNode(x, pos)
	return x
}
func (*PApplyWand) Is_PStmt() {}
func (*PApplyWand) ProductPrefix() string     { return "PApplyWand" }
func (x *PApplyWand) ProductElements() []any { return []any{x.apply_, x.e} }
func (x *PApplyWand) ConstructFrom(args []any) any {
	return NewPApplyWand(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PApplyWand) E() PExp { return x.e }
func (x *PApplyWand) Apply() *PReserved { return x.apply_ }

/** Can also represent a method call or statement macro with no `:=` when `targets` is empty. */
// PAssign is the case class PAssign(targets: PDelimited[PExp with PAssignTarget, PSym.Comma], op: Option[PSymOp.Assign], rhs: PExp)
// (val pos: (Position, Position)) extends PStmt.
type PAssign struct {
	PNodeBase
	targets *PDelimited[PAssignTarget, *PReserved]
	op      rt.Option[*PReserved]
	rhs     PExp
    sourceAssignment *sourcePAssignmentOwner
}

func NewPAssign(targets *PDelimited[PAssignTarget, *PReserved], op rt.Option[*PReserved], rhs PExp, pos rt.Tuple2[Position, Position]) *PAssign {
	x := &PAssign{targets: targets, op: op, rhs: rhs}
	x.InitPNode(x, pos)
	return x
}
func (*PAssign) Is_PStmt()                {}
func (*PAssign) ProductPrefix() string    { return "PAssign" }
func (x *PAssign) ProductElements() []any { return []any{x.targets, x.op, x.rhs} }
func (x *PAssign) ConstructFrom(args []any) any {
	return NewPAssign(rt.As[*PDelimited[PAssignTarget, *PReserved]](args[0]), rt.CastOption[*PReserved](args[1]), rt.As[PExp](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PAssign) Targets() *PDelimited[PAssignTarget, *PReserved] { return x.targets }
func (x *PAssign) Op() rt.Option[*PReserved]                         { return x.op }
func (x *PAssign) Rhs() PExp                                         { return x.rhs }

// PIfContinuation is the sealed trait PIfContinuation extends PStmt.
type PIfContinuation interface {
	PStmt
	Is_PIfContinuation()
}


// PIf is the case class PIf(keyword: PReserved[PKeywordIf], cond: PGrouped.Paren[PExp], thn: PSeqn, els: Option[PIfContinuation])(val pos: (Position, Position)) extends PStmt with PIfContinuation.
type PIf struct {
    sourceIf *sourcePIfOwner
	keyword *PReserved
	cond *PGrouped[PExp]
	thn *PSeqn
	els rt.Option[PIfContinuation]
	PNodeBase
}

func NewPIf(keyword *PReserved, cond *PGrouped[PExp], thn *PSeqn, els rt.Option[PIfContinuation], pos rt.Tuple2[Position, Position]) *PIf {
	x := &PIf{	keyword: keyword,
	cond: cond,
	thn: thn,
	els: els,}
	x.InitPNode(x, pos)
	return x
}
func (*PIf) Is_PStmt() {}
func (*PIf) Is_PIfContinuation() {}
func (*PIf) ProductPrefix() string     { return "PIf" }
func (x *PIf) ProductElements() []any { return []any{x.keyword, x.cond, x.thn, x.els} }
func (x *PIf) ConstructFrom(args []any) any {
	return NewPIf(rt.As[*PReserved](args[0]), rt.As[*PGrouped[PExp]](args[1]), rt.As[*PSeqn](args[2]), rt.CastOption[PIfContinuation](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PIf) Keyword() *PReserved { return x.keyword }
func (x *PIf) Cond() *PGrouped[PExp] { return x.cond }
func (x *PIf) Thn() *PSeqn { return x.thn }
func (x *PIf) Els() rt.Option[PIfContinuation] { return x.els }

// PElse is the case class PElse(k: PKw.Else, els: PSeqn)(val pos: (Position, Position)) extends PStmt with PIfContinuation.
type PElse struct {
	k *PReserved
	els *PSeqn
	PNodeBase
}

func NewPElse(k *PReserved, els *PSeqn, pos rt.Tuple2[Position, Position]) *PElse {
	x := &PElse{	k: k,
	els: els,}
	x.InitPNode(x, pos)
	return x
}
func (*PElse) Is_PStmt() {}
func (*PElse) Is_PIfContinuation() {}
func (*PElse) ProductPrefix() string     { return "PElse" }
func (x *PElse) ProductElements() []any { return []any{x.k, x.els} }
func (x *PElse) ConstructFrom(args []any) any {
	return NewPElse(rt.As[*PReserved](args[0]), rt.As[*PSeqn](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PElse) K() *PReserved { return x.k }
func (x *PElse) Els() *PSeqn { return x.els }

// PWhile is the case class PWhile(keyword: PKw.While, cond: PGrouped.Paren[PExp], invs: PSpecs[PKw.InvSpec], body: PSeqn)(val pos: (Position, Position)) extends PStmt.
type PWhile struct {
	keyword *PReserved
	cond *PGrouped[PExp]
	invs *PSpecs
	body *PSeqn
	PNodeBase
}

func NewPWhile(keyword *PReserved, cond *PGrouped[PExp], invs *PSpecs, body *PSeqn, pos rt.Tuple2[Position, Position]) *PWhile {
	x := &PWhile{	keyword: keyword,
	cond: cond,
	invs: invs,
	body: body,}
	x.InitPNode(x, pos)
	return x
}
func (*PWhile) Is_PStmt() {}
func (*PWhile) ProductPrefix() string     { return "PWhile" }
func (x *PWhile) ProductElements() []any { return []any{x.keyword, x.cond, x.invs, x.body} }
func (x *PWhile) ConstructFrom(args []any) any {
	return NewPWhile(rt.As[*PReserved](args[0]), rt.As[*PGrouped[PExp]](args[1]), rt.As[*PSpecs](args[2]), rt.As[*PSeqn](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PWhile) Keyword() *PReserved { return x.keyword }
func (x *PWhile) Cond() *PGrouped[PExp] { return x.cond }
func (x *PWhile) Invs() *PSpecs { return x.invs }
func (x *PWhile) Body() *PSeqn { return x.body }

// PVars is the case class PVars(keyword: PKw.Var, vars: PDelimited[PLocalVarDecl, PSym.Comma], init: Option[(PSymOp.Assign, PExp)])
// (val pos: (Position, Position)) extends PStmt.
type PVars struct {
	PNodeBase
	keyword *PReserved
	vars    *PDelimited[*PLocalVarDecl, *PReserved]
	init    rt.Option[rt.Tuple2[*PReserved, PExp]]
    sourceVars *sourcePVarsOwner
}

func NewPVars(keyword *PReserved, vars *PDelimited[*PLocalVarDecl, *PReserved], init rt.Option[rt.Tuple2[*PReserved, PExp]], pos rt.Tuple2[Position, Position]) *PVars {
	x := &PVars{keyword: keyword, vars: vars, init: init}
	x.InitPNode(x, pos)
	return x
}
func (*PVars) Is_PStmt()                  {}
func (*PVars) ProductPrefix() string      { return "PVars" }
func (x *PVars) ProductElements() []any   { return []any{x.keyword, x.vars, x.init} }
func (x *PVars) ConstructFrom(args []any) any {
	return NewPVars(rt.As[*PReserved](args[0]), rt.As[*PDelimited[*PLocalVarDecl, *PReserved]](args[1]), rt.CastOption[rt.Tuple2[*PReserved, PExp]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PVars) Keyword() *PReserved                             { return x.keyword }
func (x *PVars) Vars() *PDelimited[*PLocalVarDecl, *PReserved]    { return x.vars }
func (x *PVars) Init() rt.Option[rt.Tuple2[*PReserved, PExp]]     { return x.init }

// Assign is def assign: Option[PAssign] = init map (i => PAssign(vars.update(vars.toSeq.map(_.toIdnUse)), Some(i._1), i._2)(pos)).
func (x *PVars) Assign() rt.Option[*PAssign] {
    if x.sourceVars!=nil{v,known:=sourcePVarsAssign(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PVars.assign"})};return sourcePDelimitedProjection(v)}
	return x.init.Map(func(i rt.Tuple2[*PReserved, PExp]) *PAssign {
		var uses []PAssignTarget
		for _, d := range x.vars.ToSeq() {
			uses = append(uses, rt.As[PAssignTarget](d.ToIdnUse()))
		}
		return NewPAssign(x.vars.Update(uses), rt.Some[*PReserved](i.F1), i.F2, x.Pos())
	})
}


// PLabel is the case class PLabel(label: PKw.Label, idndef: PIdnDef, invs: PDelimited[PSpecification[PKw.InvSpec], PSym.OptionSemi])(val pos: (Position, Position)) extends PStmt with PMemberDeclaration with PBackwardDeclaration.
type PLabel struct {
	label *PReserved
	idndef *PIdnDef
	invs *PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]]
	PNodeBase
    sourceLabel *sourcePLabelOwner
}

func NewPLabel(label *PReserved, idndef *PIdnDef, invs *PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]], pos rt.Tuple2[Position, Position]) *PLabel {
	x := &PLabel{	label: label,
	idndef: idndef,
	invs: invs,}
	x.InitPNode(x, pos)
	return x
}
func (*PLabel) Is_PStmt() {}
func (*PLabel) Is_PDeclaration() {}
func (*PLabel) Is_PMemberDeclaration() {}
func (*PLabel) Is_PBackwardDeclaration() {}
func (*PLabel) ProductPrefix() string     { return "PLabel" }
func (x *PLabel) ProductElements() []any { return []any{x.label, x.idndef, x.invs} }
func (x *PLabel) ConstructFrom(args []any) any {
	return NewPLabel(rt.As[*PReserved](args[0]), rt.As[*PIdnDef](args[1]), rt.As[*PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PLabel) Label() *PReserved { return x.label }
func (x *PLabel) Idndef() *PIdnDef { return x.idndef }
func (x *PLabel) Invs() *PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]] { return x.invs }
func (*PLabel) Is_PDeclarationInner() {}
func (*PLabel) Is_PEntity() {}

// PGoto is the case class PGoto(goto: PKw.Goto, target: PIdnRef[PLabel])(val pos: (Position, Position)) extends PStmt.
type PGoto struct {
	goto_ *PReserved
	target *PIdnRef
	PNodeBase
}

func NewPGoto(goto_ *PReserved, target *PIdnRef, pos rt.Tuple2[Position, Position]) *PGoto {
	x := &PGoto{	goto_: goto_,
	target: target,}
	x.InitPNode(x, pos)
	return x
}
func (*PGoto) Is_PStmt() {}
func (*PGoto) ProductPrefix() string     { return "PGoto" }
func (x *PGoto) ProductElements() []any { return []any{x.goto_, x.target} }
func (x *PGoto) ConstructFrom(args []any) any {
	return NewPGoto(rt.As[*PReserved](args[0]), rt.As[*PIdnRef](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PGoto) Target() *PIdnRef { return x.target }
func (x *PGoto) Goto() *PReserved { return x.goto_ }

// Should this be sealed?
// PTypeDeclaration is the sealed trait PTypeDeclaration extends PDeclarationInner.
type PTypeDeclaration interface {
	PDeclarationInner
	Is_PTypeDeclaration()
}


// PTypeVarDecl is the case class PTypeVarDecl(idndef: PIdnDef)(val pos: (Position, Position)) extends PMemberDeclaration with PTypeDeclaration.
type PTypeVarDecl struct {
	idndef *PIdnDef
	PNodeBase
}

func NewPTypeVarDecl(idndef *PIdnDef, pos rt.Tuple2[Position, Position]) *PTypeVarDecl {
	x := &PTypeVarDecl{	idndef: idndef,}
	x.InitPNode(x, pos)
	return x
}
func (*PTypeVarDecl) Is_PDeclaration() {}
func (*PTypeVarDecl) Is_PMemberDeclaration() {}
func (*PTypeVarDecl) Is_PTypeDeclaration() {}
func (*PTypeVarDecl) ProductPrefix() string     { return "PTypeVarDecl" }
func (x *PTypeVarDecl) ProductElements() []any { return []any{x.idndef} }
func (x *PTypeVarDecl) ConstructFrom(args []any) any {
	return NewPTypeVarDecl(rt.As[*PIdnDef](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PTypeVarDecl) Idndef() *PIdnDef { return x.idndef }
func (*PTypeVarDecl) Is_PDeclarationInner() {}
func (*PTypeVarDecl) Is_PEntity() {}

// PSkip is the case class PSkip()(val pos: (Position, Position)) extends PStmt.
type PSkip struct {

	PNodeBase
}

func NewPSkip(pos rt.Tuple2[Position, Position]) *PSkip {
	x := &PSkip{}
	x.InitPNode(x, pos)
	return x
}
func (*PSkip) Is_PStmt() {}
func (*PSkip) ProductPrefix() string     { return "PSkip" }
func (x *PSkip) ProductElements() []any { return nil }
func (x *PSkip) ConstructFrom(args []any) any {
	return NewPSkip(rt.As[rt.Tuple2[Position, Position]](args[0]))
}


// PQuasihavoc is the case class PQuasihavoc(quasihavoc: PKw.Quasihavoc, lhs: Option[(PExp, PSymOp.Implies)], e: PExp)(val pos: (Position, Position)) extends PStmt.
type PQuasihavoc struct {
    sourceHavoc *sourceParserHavocOwner
	quasihavoc *PReserved
	lhs rt.Option[rt.Tuple2[PExp, *PReserved]]
	e PExp
	PNodeBase
}

func NewPQuasihavoc(quasihavoc *PReserved, lhs rt.Option[rt.Tuple2[PExp, *PReserved]], e PExp, pos rt.Tuple2[Position, Position]) *PQuasihavoc {
	x := &PQuasihavoc{	quasihavoc: quasihavoc,
	lhs: lhs,
	e: e,}
	x.InitPNode(x, pos)
	return x
}
func (*PQuasihavoc) Is_PStmt() {}
func (*PQuasihavoc) ProductPrefix() string     { return "PQuasihavoc" }
func (x *PQuasihavoc) ProductElements() []any { return []any{x.quasihavoc, x.lhs, x.e} }
func (x *PQuasihavoc) ConstructFrom(args []any) any {
	return NewPQuasihavoc(rt.As[*PReserved](args[0]), rt.CastOption[rt.Tuple2[PExp, *PReserved]](args[1]), rt.As[PExp](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PQuasihavoc) Quasihavoc() *PReserved { return x.quasihavoc }
func (x *PQuasihavoc) Lhs() rt.Option[rt.Tuple2[PExp, *PReserved]] { return x.lhs }
func (x *PQuasihavoc) E() PExp { return x.e }

// PQuasihavocall is the case class PQuasihavocall(quasihavocall: PKw.Quasihavocall, vars: PDelimited[PLogicalVarDecl, PSym.Comma], colons: PSym.ColonColon,
// lhs: Option[(PExp, PSymOp.Implies)], e: PExp)(val pos: (Position, Position)) extends PStmt with PScope.
type PQuasihavocall struct {
    sourceHavoc *sourceParserHavocOwner
	PNodeBase
	PScopeMixin
	quasihavocall *PReserved
	vars          *PDelimited[*PLogicalVarDecl, *PReserved]
	colons        *PReserved
	lhs           rt.Option[rt.Tuple2[PExp, *PReserved]]
	e             PExp
}

func NewPQuasihavocall(quasihavocall *PReserved, vars *PDelimited[*PLogicalVarDecl, *PReserved], colons *PReserved, lhs rt.Option[rt.Tuple2[PExp, *PReserved]], e PExp, pos rt.Tuple2[Position, Position]) *PQuasihavocall {
	x := &PQuasihavocall{quasihavocall: quasihavocall, vars: vars, colons: colons, lhs: lhs, e: e}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PQuasihavocall) Is_PStmt()                  {}
func (*PQuasihavocall) ProductPrefix() string      { return "PQuasihavocall" }
func (x *PQuasihavocall) ProductElements() []any   { return []any{x.quasihavocall, x.vars, x.colons, x.lhs, x.e} }
func (x *PQuasihavocall) ConstructFrom(args []any) any {
	return NewPQuasihavocall(rt.As[*PReserved](args[0]), rt.As[*PDelimited[*PLogicalVarDecl, *PReserved]](args[1]), rt.As[*PReserved](args[2]), rt.CastOption[rt.Tuple2[PExp, *PReserved]](args[3]), rt.As[PExp](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PQuasihavocall) Quasihavocall() *PReserved                               { return x.quasihavocall }
func (x *PQuasihavocall) Vars() *PDelimited[*PLogicalVarDecl, *PReserved]          { return x.vars }
func (x *PQuasihavocall) Colons() *PReserved                                       { return x.colons }
func (x *PQuasihavocall) Lhs() rt.Option[rt.Tuple2[PExp, *PReserved]]              { return x.lhs }
func (x *PQuasihavocall) E() PExp                                                  { return x.e }


/* new(f1, ..., fn) or new(*) */
// PNewExp is the case class PNewExp(keyword: PKw.New, fields: PGrouped.Paren[Either[PSym.Star, PDelimited[PIdnRef[PFieldDecl], PSym.Comma]]])
// (val pos: (Position, Position)) extends PExp.
type PNewExp struct {
 sourceNewExp *sourcePNewExpOwner
	PExpBase
	keyword *PReserved
	fields  *PGrouped[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]]
}

func NewPNewExp(keyword *PReserved, fields *PGrouped[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]], pos rt.Tuple2[Position, Position]) *PNewExp {
	x := &PNewExp{keyword: keyword, fields: fields}
	x.InitPExp(x, pos)
    sourceInitLiteralSubstitutions(x)
	return x
}
func (*PNewExp) Is_PDefineBody()           {}
func (*PNewExp) ProductPrefix() string     { return "PNewExp" }
func (x *PNewExp) ProductElements() []any  { return []any{x.keyword, x.fields} }
func (x *PNewExp) ConstructFrom(args []any) any {
	return NewPNewExp(rt.As[*PReserved](args[0]), rt.As[*PGrouped[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PNewExp) Keyword() *PReserved    { return x.keyword }
func (x *PNewExp) Fields() *PGrouped[rt.Either[*PReserved, *PDelimited[*PIdnRef, *PReserved]]] { return x.fields }

// TypeSubstitutions is override final val typeSubstitutions = Seq(PTypeSubstitution.id).
func (x *PNewExp) TypeSubstitutions() []PTypeSubstitution { return sourceLiteralSubstitutionsProjection(x) }

// ForceSubstitution is def forceSubstitution(ts: PTypeSubstitution) = {}.
func (x *PNewExp) ForceSubstitution(ts PTypeSubstitution) {}
func (x *PNewExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PNewExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PNewExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PScope is the sealed trait PScope extends PNode { val scopeId = PScope.uniqueId() }. The val is PScopeMixin.
type PScope interface {
	PNode
	Is_PScope()
	ScopeId() int64
}

// PScopeMixin is `val scopeId = PScope.uniqueId()`.
type PScopeMixin struct {
	scopeId int64
}

func (*PScopeMixin) Is_PScope() {}

// InitPScope computes `val scopeId = PScope.uniqueId()`.
func (m *PScopeMixin) InitPScope() { m.scopeId = pScopeUniqueId() }

func (m *PScopeMixin) ScopeId() int64 { return m.scopeId }

// PScopeObjT is the object PScope.
type PScopeObjT struct{ _ byte }

var PScopeObj = &PScopeObjT{}

// PScope_Id is the type alias `type Id = Long`.
type PScope_Id = int64

// pScopeCounter is the Scala `private[this] val counter = new AtomicLong(0)` of the object PScope.
var pScopeCounter atomic.Int64

// Counter is `private[this] val counter = new AtomicLong(0)` (the table lists it as Counter).
func (*PScopeObjT) Counter() *atomic.Int64 { return &pScopeCounter }

// pScopeUniqueId is private def uniqueId() = { val id = counter.getAndIncrement(); id }.
func pScopeUniqueId() int64 { return pScopeCounter.Add(1) - 1 }

// Annotations
// PAnnotated is the trait PAnnotated extends PNode { def annotations: Seq[PAnnotation] }.
type PAnnotated interface {
	PNode
	Is_PAnnotated()
	Annotations() []*PAnnotation
}

// Assignments
// PAssignTarget is the sealed trait PAssignTarget.
type PAssignTarget interface {
	Is_PAssignTarget()
}

// Declarations
/** An entity is a declaration (named) or an error node */
// PEntity is the sealed trait PEntity.
type PEntity interface {
	Is_PEntity()
}

// PDeclarationInner is the trait PDeclarationInner extends PNode { def idndef: PIdnDef }.
type PDeclarationInner interface {
	PNode
	Is_PDeclarationInner()
	Idndef() *PIdnDef
}

// PDeclaration is the sealed trait PDeclaration extends PDeclarationInner with PEntity.
type PDeclaration interface {
	PDeclarationInner
	PEntity
	Is_PDeclaration()
}

// PUniqueDeclaration is the sealed trait PUniqueDeclaration.
type PUniqueDeclaration interface {
	Is_PUniqueDeclaration()
}

// Unique within contained `PProgram`, can only be attached to `PGlobalDeclaration`
// PGlobalUniqueDeclaration is the trait PGlobalUniqueDeclaration extends PUniqueDeclaration.
type PGlobalUniqueDeclaration interface {
	PUniqueDeclaration
	Is_PGlobalUniqueDeclaration()
}

// Unique within contained `PMember`
// PMemberUniqueDeclaration is the trait PMemberUniqueDeclaration extends PUniqueDeclaration.
type PMemberUniqueDeclaration interface {
	PUniqueDeclaration
	Is_PMemberUniqueDeclaration()
}

// Unique within contained `PScope` (but not necessarily parent or child scopes)
// PScopeUniqueDeclaration is the trait PScopeUniqueDeclaration extends PUniqueDeclaration.
type PScopeUniqueDeclaration interface {
	PUniqueDeclaration
	Is_PScopeUniqueDeclaration()
}

// Can be referenced before declaration
// PBackwardDeclaration is the trait PBackwardDeclaration.
type PBackwardDeclaration interface {
	Is_PBackwardDeclaration()
}

// A declaration which shadows any previous declarations with the same name
// POverridesDeclaration is the trait POverridesDeclaration.
type POverridesDeclaration interface {
	Is_POverridesDeclaration()
}

// PUnnamedTypedDeclaration is the sealed trait PUnnamedTypedDeclaration extends PNode { def typ: PType }.
type PUnnamedTypedDeclaration interface {
	PNode
	Is_PUnnamedTypedDeclaration()
	Typ() PType
}

// Can be referenced from anywhere within the `PProgram` (needs `PBackwardDeclaration` since PProgram reorders declarations)
// PGlobalDeclaration is the trait PGlobalDeclaration extends PDeclaration with PBackwardDeclaration with PAnnotated.
type PGlobalDeclaration interface {
	PDeclaration
	PBackwardDeclaration
	PAnnotated
	Is_PGlobalDeclaration()
}

// Can be referenced from anywhere within the containing `PMember`
// PMemberDeclaration is the trait PMemberDeclaration extends PDeclaration.
type PMemberDeclaration interface {
	PDeclaration
	Is_PMemberDeclaration()
}

// Can be referenced from anywhere within the containing `PScope`
// PLocalDeclaration is the trait PLocalDeclaration extends PDeclaration.
type PLocalDeclaration interface {
	PDeclaration
	Is_PLocalDeclaration()
}

// PTypedDeclaration is the trait PTypedDeclaration extends PUnnamedTypedDeclaration.
type PTypedDeclaration interface {
	PUnnamedTypedDeclaration
	Is_PTypedDeclaration()
}

// PBracedExp is the case class PBracedExp(e: PGrouped[PSym.Brace, PExp])(val pos: (Position, Position)) extends PNode with RLeftSpace.
type PBracedExp struct {
	PNodeBase
	e *PGrouped[PExp]
}

func NewPBracedExp(e *PGrouped[PExp], pos rt.Tuple2[Position, Position]) *PBracedExp {
	x := &PBracedExp{e: e}
	x.InitPNode(x, pos)
	return x
}
func (*PBracedExp) Is_RReformatPad()          {}
func (*PBracedExp) Is_RLeftSpace()            {}
func (*PBracedExp) ProductPrefix() string     { return "PBracedExp" }
func (x *PBracedExp) ProductElements() []any  { return []any{x.e} }
func (x *PBracedExp) ConstructFrom(args []any) any {
	return NewPBracedExp(rt.As[*PGrouped[PExp]](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PBracedExp) E() *PGrouped[PExp] { return x.e }
func (*PBracedExp) LeftPad() rt.Option[RNode]  { return RLeftSpace_LeftPad() }
func (*PBracedExp) RightNest() bool            { return RReformatPad_RightNest() }
func (*PBracedExp) RightGroup() bool           { return RReformatPad_RightGroup() }
func (*PBracedExp) RightPad() rt.Option[RNode] { return RReformatPad_RightPad() }

// PCallable is the trait PCallable extends PDeclarationInner.
type PCallable interface {
	PDeclarationInner
	Is_PCallable()
	Keyword() *PReserved
	Idndef() *PIdnDef
	Args() *PGrouped[*PDelimited[PAnyFormalArgDecl, *PReserved]]
	ReturnNodes() []PNode
	Pres() *PSpecs
	Posts() *PSpecs
	Body() rt.Option[PNode]
	FormalArgs() []PAnyFormalArgDecl
}

// PCallable_FormalArgs is def formalArgs: Seq[PAnyFormalArgDecl] = args.inner.toSeq.
func PCallable_FormalArgs(self PCallable) []PAnyFormalArgDecl {
	return self.Args().Inner().ToSeq()
}

// pCallableArgs is the covariance of PDelimited.Comma[PSym.Paren, +T]: `args` seen as Comma[PSym.Paren, PAnyFormalArgDecl].
func pCallableArgs[T PAnyFormalArgDecl](args *PGrouped[*PDelimited[T, *PReserved]]) *PGrouped[*PDelimited[PAnyFormalArgDecl, *PReserved]] {
	return args.Update(args.Inner().Update(rt.Up[PAnyFormalArgDecl](args.Inner().ToSeq())))
}

// PGlobalCallable is the trait PGlobalCallable extends PCallable with PGlobalDeclaration.
type PGlobalCallable interface {
	PCallable
	PGlobalDeclaration
	Is_PGlobalCallable()
}

// PGlobalCallableNamedArgs is the trait PGlobalCallableNamedArgs extends PGlobalCallable.
type PGlobalCallableNamedArgs interface {
	PGlobalCallable
	Is_PGlobalCallableNamedArgs()
}

// PErrorEntity is the abstract class PErrorEntity extends PEntity { def name: String }.
type PErrorEntity interface {
	PEntity
	Is_PErrorEntity()
	Name() string
}

// a member (like method or axiom) that is its own name scope
// PMember is the trait PMember extends PScope with PAnnotated with REndLineBreak { def declares: Seq[PGlobalDeclaration] }.
type PMember interface {
	PScope
	PAnnotated
	REndLineBreak
	Is_PMember()
	Declares() []PGlobalDeclaration
}

/** Anything that is a PMember and declares only a single thing (itself) */
// PSingleMember is the trait PSingleMember extends PMember with PGlobalDeclaration with PGlobalUniqueDeclaration.
type PSingleMember interface {
	PMember
	PGlobalDeclaration
	PGlobalUniqueDeclaration
	Is_PSingleMember()
}

// PSingleMember_Declares is override def declares = Seq(this).
func PSingleMember_Declares(self PSingleMember) []PGlobalDeclaration { return []PGlobalDeclaration{self} }

// PAnyFunction is the trait PAnyFunction extends PScope with PTypedDeclaration with PGlobalCallable.
type PAnyFunction interface {
	PScope
	PTypedDeclaration
	PGlobalCallable
	Is_PAnyFunction()
	C() *PReserved
	ResultType() PType
}

// PAnyFunction_Typ is override def typ: PFunctionType = PFunctionType(formalArgs.map(_.typ), resultType).
func PAnyFunction_Typ(self PAnyFunction) *PFunctionType {
    if sourceParsedCallableMarked(self){v,k:=sourceParsedCallableType(self);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed callable typ"})};return v}
	return NewPFunctionType(rt.Map1(self.FormalArgs(), func(a PAnyFormalArgDecl) PType { return a.Typ() }), self.ResultType())
}

// PAnyFunction_ReturnNodes is override def returnNodes: Seq[PNode] = Seq(c, resultType).
func PAnyFunction_ReturnNodes(self PAnyFunction) []PNode { return []PNode{self.C(), self.ResultType()} }

// PNoSpecsFunction is the trait PNoSpecsFunction extends PAnyFunction.
type PNoSpecsFunction interface {
	PAnyFunction
	Is_PNoSpecsFunction()
}

// PNoSpecsFunction_Pres is override def pres = PSpecs.empty.
func PNoSpecsFunction_Pres(self PNoSpecsFunction) *PSpecs { return PSpecsObj.Empty() }

// PNoSpecsFunction_Posts is override def posts = PSpecs.empty.
func PNoSpecsFunction_Posts(self PNoSpecsFunction) *PSpecs { return PSpecsObj.Empty() }

///////////////////////////////////////////////////////////////////////////
// Program Members

// PProgram is the case class PProgram(imported: Seq[PProgram], members: Seq[PMember])(val pos: (Position, Position),
// val localErrors: Seq[ParseReport], var offsets: Seq[Int], var rawProgram: String) extends PNode.
type PProgram struct {
    sourcePProgram *sourcePProgramOwner
	PNodeBase
	imported     []*PProgram
	members      []PMember
	localErrors  []ParseReport
	offsets      []int
	rawProgram   string
	imports      []*PImport
	macros       []*PDefine
	domains      []*PDomain
	fields       []*PFields
	functions    []*PFunction
	predicates   []*PPredicate
	methods      []*PMethod
	extensions   []PExtender
	errors       []ParseReport
}

func NewPProgram(imported []*PProgram, members []PMember, pos rt.Tuple2[Position, Position], localErrors []ParseReport, offsets []int, rawProgram string) *PProgram {
	x := &PProgram{imported: imported, members: members, localErrors: localErrors, offsets: offsets, rawProgram: rawProgram}
	x.InitPNode(x, pos)
	// val imports: Seq[PImport] = members.collect { case i: PImport => i } ++ imported.flatMap(_.imports)
	x.imports = rt.Concat(pProgramCollect[*PImport, PMember](members), pProgramFlatMap(imported, func(p *PProgram) []*PImport { return p.imports }))
	x.macros = rt.Concat(pProgramCollect[*PDefine, PMember](members), pProgramFlatMap(imported, func(p *PProgram) []*PDefine { return p.macros }))
	x.domains = rt.Concat(pProgramCollect[*PDomain, PMember](members), pProgramFlatMap(imported, func(p *PProgram) []*PDomain { return p.domains }))
	x.fields = rt.Concat(pProgramCollect[*PFields, PMember](members), pProgramFlatMap(imported, func(p *PProgram) []*PFields { return p.fields }))
	x.functions = rt.Concat(pProgramCollect[*PFunction, PMember](members), pProgramFlatMap(imported, func(p *PProgram) []*PFunction { return p.functions }))
	x.predicates = rt.Concat(pProgramCollect[*PPredicate, PMember](members), pProgramFlatMap(imported, func(p *PProgram) []*PPredicate { return p.predicates }))
	x.methods = rt.Concat(pProgramCollect[*PMethod, PMember](members), pProgramFlatMap(imported, func(p *PProgram) []*PMethod { return p.methods }))
	x.extensions = rt.Concat(pProgramCollect[PExtender, PMember](members), pProgramFlatMap(imported, func(p *PProgram) []PExtender { return p.extensions }))
	// val errors: Seq[ParseReport] = localErrors ++ imported.flatMap(_.errors)
	x.errors = rt.Concat(localErrors, pProgramFlatMap(imported, func(p *PProgram) []ParseReport { return p.errors }))
	return x
}
func (*PProgram) ProductPrefix() string    { return "PProgram" }
func (x *PProgram) ProductElements() []any { return []any{x.imported, x.members} }
func (x *PProgram) ConstructFrom(args []any) any {
    if sourcePProgramMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram generic recreation held"})}
	return NewPProgram(rt.CastSeq[*PProgram](args[0]), rt.CastSeq[PMember](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]), rt.CastSeq[ParseReport](args[3]), rt.CastSeq[int](args[4]), args[5].(string))
}

// pProgramCollect is `members.collect { case t: T => t }`.
func pProgramCollect[T any, U any](members []U) []T {
	var out []T
	for _, m := range members {
		if t, ok := any(m).(T); ok {
			out = append(out, t)
		}
	}
	return out
}

// pProgramFlatMap is `imported.flatMap(f)`.
func pProgramFlatMap[T any](imported []*PProgram, f func(*PProgram) []T) []T { return rt.FlatMap(imported, f) }

func (x *PProgram) Imported() []*PProgram   { return x.imported }
func (x *PProgram) Members() []PMember      { return x.members }
func (x *PProgram) LocalErrors() []ParseReport { return x.localErrors }
func (x *PProgram) Offsets() []int          { return x.offsets }
func (x *PProgram) RawProgram() string      { return x.rawProgram }

// SetOffsets is the setter of var offsets.
func (x *PProgram) SetOffsets(v []int) { if x.sourcePProgram!=nil{x.sourcePProgram.sourceOffsets=nil};x.offsets = v }

// SetRawProgram is the setter of var rawProgram.
func (x *PProgram) SetRawProgram(v string) { x.rawProgram = v }
func (x *PProgram) Imports() []*PImport    { return x.imports }
func (x *PProgram) Macros() []*PDefine     { return x.macros }
func (x *PProgram) Domains() []*PDomain    { return x.domains }
func (x *PProgram) Fields() []*PFields     { return x.fields }
func (x *PProgram) Functions() []*PFunction { return x.functions }
func (x *PProgram) Predicates() []*PPredicate { return x.predicates }
func (x *PProgram) Methods() []*PMethod    { return x.methods }
func (x *PProgram) Extensions() []PExtender { return x.extensions }
func (x *PProgram) Errors() []ParseReport  { return x.errors }

// Reformat is override def reformat = RNode.rn() ++ ReformatPrettyPrinter.reformatSubnodes(members.iterator).
func (x *PProgram) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return rt.Concat(RNodeObj.Rn(), ReformatPrettyPrinter.ReformatSubnodes(rt.Up[PNode](x.members), false, ctx, f))
}

// PrettyOrdered is `def prettyOrdered: String`: pretty print members in a specific order.
//
//	val all = Seq(imports, macros, domains, fields, functions, predicates, methods, extensions).filter(_.length > 0)
//	all.map(_.map(_.pretty).mkString("\n")).mkString("\n")
func (x *PProgram) PrettyOrdered() string {
	groups := [][]PMember{rt.Up[PMember](x.imports), rt.Up[PMember](x.macros), rt.Up[PMember](x.domains), rt.Up[PMember](x.fields),
		rt.Up[PMember](x.functions), rt.Up[PMember](x.predicates), rt.Up[PMember](x.methods), rt.Up[PMember](x.extensions)}
	var parts []string
	for _, g := range groups {
		if len(g) > 0 {
			parts = append(parts, rt.MkString(rt.Map1(g, func(m PMember) string { return m.Pretty(rt.EmptyPF[PNode, string]()) }), "", "\n", ""))
		}
	}
	return strings.Join(parts, "\n")
}

// GetExtraVals is override def getExtraVals: Seq[Any] = Seq(pos, localErrors, offsets, rawProgram).
func (x *PProgram) GetExtraVals() []any { return []any{x.Pos(), x.localErrors, x.offsets, x.rawProgram} }

// FilterMembers is def filterMembers(f: PMember => Boolean): PProgram = PProgram(imported.map(_.filterMembers(f)), members.filter(f))(pos, localErrors, offsets, rawProgram).
func (x *PProgram) FilterMembers(f func(PMember) bool) *PProgram {
    if sourcePProgramMarked(x){return sourcePProgramFilter(x,f)}
	return NewPProgram(rt.Map1(x.imported, func(p *PProgram) *PProgram { return p.FilterMembers(f) }), rt.Filter(x.members, f), x.Pos(), x.localErrors, x.offsets, x.rawProgram)
}

// NewImported is def newImported(newImported: Seq[PProgram]): PProgram = if (newImported.isEmpty) this else PProgram(imported ++ newImported, members)(pos, localErrors, offsets, rawProgram).
func (x *PProgram) NewImported(newImported []*PProgram) *PProgram {
    if sourcePProgramMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram imported List witness"})}
	if len(newImported) == 0 {
		return x
	}
	return NewPProgram(rt.Concat(x.imported, newImported), x.members, x.Pos(), x.localErrors, x.offsets, x.rawProgram)
}

// PProgramObjT is the object PProgram.
type PProgramObjT struct{ _ byte }

var PProgramObj = &PProgramObjT{}

// Error is def error(error: ParseReport): PProgram = PProgram(Nil, Nil)((error.pos, error.pos), Seq(error), Nil, "").
func (*PProgramObjT) Error(err ParseReport) *PProgram {
	return NewPProgram(nil, nil, rt.T2[Position, Position](err.Pos(), err.Pos()), []ParseReport{err}, nil, "")
}

// PImport is the case class PImport(annotations: Seq[PAnnotation], imprt: PKw.Import, file: PStringLiteral)
// (val pos: (FilePosition, FilePosition)) extends PMember.
type PImport struct {
    sourceImport *sourcePImportState
	PNodeBase
	PScopeMixin
	annotations []*PAnnotation
	imprt       *PReserved
	file        *PStringLiteral
	local       bool
	resolved    rt.Option[*rt.Path]
}

func NewPImport(annotations []*PAnnotation, imprt *PReserved, file *PStringLiteral, pos rt.Tuple2[Position, Position]) *PImport {
	x := &PImport{annotations: annotations, imprt: imprt, file: file, local: true, resolved: rt.None[*rt.Path]()}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PImport) Is_PScope()                 {}
func (*PImport) Is_PAnnotated()             {}
func (*PImport) Is_REndLineBreak()          {}
func (*PImport) Is_PMember()                {}
func (*PImport) ProductPrefix() string      { return "PImport" }
func (x *PImport) ProductElements() []any   { return []any{x.annotations, x.imprt, x.file} }
func (x *PImport) ConstructFrom(args []any) any {
	return NewPImport(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.As[*PStringLiteral](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PImport) Annotations() []*PAnnotation { return x.annotations }
func (x *PImport) Imprt() *PReserved           { return x.imprt }
func (x *PImport) File() *PStringLiteral       { return x.file }

// Local is var local: Boolean = true.
func (x *PImport) Local() bool { if x.sourceImport!=nil{if _,known:=sourcePImportFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PImport local"})}};return x.local }

// SetLocal is the setter of var local.
func (x *PImport) SetLocal(v bool) { if x.sourceImport!=nil{o,known:=sourcePImportFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PImport local setter"})};o.local=v};x.local=v }

// Resolved is var resolved: Option[Path] = None.
func (x *PImport) Resolved() rt.Option[*rt.Path] { if x.sourceImport!=nil{if _,known:=sourcePImportFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PImport resolved"})}};return x.resolved }

// SetResolved is the setter of var resolved.
func (x *PImport) SetResolved(v rt.Option[*rt.Path]) { if x.sourceImport!=nil{x.sourceImport.invalid=true};x.resolved=v }

// Declares is def declares = Nil.
func (x *PImport) Declares() []PGlobalDeclaration { return nil }

// EndLinebreak is the trait REndLineBreak's `def endLinebreak: Boolean = true`.
func (*PImport) EndLinebreak() bool { return REndLineBreak_EndLinebreak() }

// PDefineParam is the case class PDefineParam(idndef: PIdnDef)(val pos: (Position, Position)) extends PNode with PLocalDeclaration.
type PDefineParam struct {
	PNodeBase
	idndef *PIdnDef
}

func NewPDefineParam(idndef *PIdnDef, pos rt.Tuple2[Position, Position]) *PDefineParam {
	x := &PDefineParam{idndef: idndef}
	x.InitPNode(x, pos)
	return x
}
func (*PDefineParam) Is_PDeclarationInner()   {}
func (*PDefineParam) Is_PEntity()             {}
func (*PDefineParam) Is_PDeclaration()        {}
func (*PDefineParam) Is_PLocalDeclaration()   {}
func (*PDefineParam) ProductPrefix() string   { return "PDefineParam" }
func (x *PDefineParam) ProductElements() []any { return []any{x.idndef} }
func (x *PDefineParam) ConstructFrom(args []any) any {
	return NewPDefineParam(rt.As[*PIdnDef](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PDefineParam) Idndef() *PIdnDef { return x.idndef }

// PDefineBody is the trait PDefineBody extends PNode.
type PDefineBody interface {
	PNode
	Is_PDefineBody()
}

// PDefineInner is the case class PDefineInner(seqnOrExp: PDefineBody) extends PNode with RLeftSpace.
type PDefineInner struct {
	PNodeBase
	seqnOrExp PDefineBody
}

func NewPDefineInner(seqnOrExp PDefineBody) *PDefineInner {
	x := &PDefineInner{seqnOrExp: seqnOrExp}
	x.InitPNode(x, seqnOrExp.Pos())
	return x
}
func (*PDefineInner) Is_RReformatPad()          {}
func (*PDefineInner) Is_RLeftSpace()            {}
func (*PDefineInner) ProductPrefix() string     { return "PDefineInner" }
func (x *PDefineInner) ProductElements() []any  { return []any{x.seqnOrExp} }
func (x *PDefineInner) ConstructFrom(args []any) any {
	return NewPDefineInner(rt.As[PDefineBody](args[0]))
}
func (x *PDefineInner) SeqnOrExp() PDefineBody { return x.seqnOrExp }
func (*PDefineInner) LeftPad() rt.Option[RNode]  { return RLeftSpace_LeftPad() }
func (*PDefineInner) RightNest() bool            { return RReformatPad_RightNest() }
func (*PDefineInner) RightGroup() bool           { return RReformatPad_RightGroup() }
func (*PDefineInner) RightPad() rt.Option[RNode] { return RReformatPad_RightPad() }

// PDefine is the case class PDefine(annotations: Seq[PAnnotation], define: PKw.Define, idndef: PIdnDef,
// parameters: Option[PDelimited.Comma[PSym.Paren, PDefineParam]], inner: PDefineInner)(val pos: (FilePosition, FilePosition))
// extends PSingleMember with PStmt with PNameAnalyserOpaque.
type PDefine struct {
	PNodeBase
	PScopeMixin
	annotations []*PAnnotation
	define      *PReserved
	idndef      *PIdnDef
	parameters  rt.Option[*PGrouped[*PDelimited[*PDefineParam, *PReserved]]]
	inner       *PDefineInner
}

func NewPDefine(annotations []*PAnnotation, define *PReserved, idndef *PIdnDef, parameters rt.Option[*PGrouped[*PDelimited[*PDefineParam, *PReserved]]], inner *PDefineInner, pos rt.Tuple2[Position, Position]) *PDefine {
	x := &PDefine{annotations: annotations, define: define, idndef: idndef, parameters: parameters, inner: inner}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PDefine) Is_PScope()                   {}
func (*PDefine) Is_PAnnotated()               {}
func (*PDefine) Is_REndLineBreak()            {}
func (*PDefine) Is_PMember()                  {}
func (*PDefine) Is_PGlobalDeclaration()       {}
func (*PDefine) Is_PGlobalUniqueDeclaration()  {}
func (*PDefine) Is_PUniqueDeclaration()        {}
func (*PDefine) Is_PSingleMember()            {}
func (*PDefine) Is_PDeclarationInner()         {}
func (*PDefine) Is_PEntity()                   {}
func (*PDefine) Is_PDeclaration()              {}
func (*PDefine) Is_PBackwardDeclaration()      {}
func (*PDefine) Is_PStmt()                     {}
func (*PDefine) Is_PNameAnalyserOpaque()       {}
func (*PDefine) ProductPrefix() string        { return "PDefine" }
func (x *PDefine) ProductElements() []any     { return []any{x.annotations, x.define, x.idndef, x.parameters, x.inner} }
func (x *PDefine) ConstructFrom(args []any) any {
	return NewPDefine(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.As[*PIdnDef](args[2]), rt.CastOption[*PGrouped[*PDelimited[*PDefineParam, *PReserved]]](args[3]), rt.As[*PDefineInner](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PDefine) Annotations() []*PAnnotation { return x.annotations }
func (x *PDefine) Define() *PReserved          { return x.define }
func (x *PDefine) Idndef() *PIdnDef            { return x.idndef }
func (x *PDefine) Parameters() rt.Option[*PGrouped[*PDelimited[*PDefineParam, *PReserved]]] { return x.parameters }
func (x *PDefine) Inner() *PDefineInner        { return x.inner }
func (x *PDefine) Declares() []PGlobalDeclaration { return PSingleMember_Declares(x) }
func (*PDefine) EndLinebreak() bool { return REndLineBreak_EndLinebreak() }

// PDomain is the case class PDomain(annotations: Seq[PAnnotation], domain: PKw.Domain, idndef: PIdnDef,
// typVars: Option[PDelimited.Comma[PSym.Bracket, PTypeVarDecl]], interpretations: Option[PDomainInterpretations],
// members: PDelimited.Block[PDomainMember])(val pos: (Position, Position)) extends PSingleMember with PTypeDeclaration.
type PDomain struct {
	PNodeBase
	PScopeMixin
	annotations    []*PAnnotation
	domain         *PReserved
	idndef         *PIdnDef
	typVars        rt.Option[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]]
	interpretations rt.Option[*PDomainInterpretations]
	members        *PGrouped[*PDelimited[PDomainMember, *ND[rt.Option[*PReserved]]]]
    sourceDomain *sourcePDomainOwner
}

func NewPDomain(annotations []*PAnnotation, domain *PReserved, idndef *PIdnDef, typVars rt.Option[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]], interpretations rt.Option[*PDomainInterpretations], members *PGrouped[*PDelimited[PDomainMember, *ND[rt.Option[*PReserved]]]], pos rt.Tuple2[Position, Position]) *PDomain {
	x := &PDomain{annotations: annotations, domain: domain, idndef: idndef, typVars: typVars, interpretations: interpretations, members: members}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PDomain) Is_PScope()                   {}
func (*PDomain) Is_PAnnotated()               {}
func (*PDomain) Is_REndLineBreak()            {}
func (*PDomain) Is_PMember()                  {}
func (*PDomain) Is_PGlobalDeclaration()       {}
func (*PDomain) Is_PGlobalUniqueDeclaration()  {}
func (*PDomain) Is_PUniqueDeclaration()        {}
func (*PDomain) Is_PSingleMember()            {}
func (*PDomain) Is_PDeclarationInner()         {}
func (*PDomain) Is_PEntity()                   {}
func (*PDomain) Is_PDeclaration()              {}
func (*PDomain) Is_PBackwardDeclaration()      {}
func (*PDomain) Is_PTypeDeclaration()          {}
func (*PDomain) ProductPrefix() string        { return "PDomain" }
func (x *PDomain) ProductElements() []any     { return []any{x.annotations, x.domain, x.idndef, x.typVars, x.interpretations, x.members} }
func (x *PDomain) ConstructFrom(args []any) any {
	return NewPDomain(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.As[*PIdnDef](args[2]), rt.CastOption[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]](args[3]), rt.CastOption[*PDomainInterpretations](args[4]), rt.As[*PGrouped[*PDelimited[PDomainMember, *ND[rt.Option[*PReserved]]]]](args[5]), rt.As[rt.Tuple2[Position, Position]](args[6]))
}
func (x *PDomain) Annotations() []*PAnnotation { return x.annotations }
func (x *PDomain) Domain() *PReserved          { return x.domain }
func (x *PDomain) Idndef() *PIdnDef            { return x.idndef }
func (x *PDomain) TypVars() rt.Option[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]] { return x.typVars }
func (x *PDomain) Interpretations() rt.Option[*PDomainInterpretations] { return x.interpretations }
func (x *PDomain) Members() *PGrouped[*PDelimited[PDomainMember, *ND[rt.Option[*PReserved]]]] { return x.members }
func (x *PDomain) Declares() []PGlobalDeclaration { return PSingleMember_Declares(x) }
func (*PDomain) EndLinebreak() bool { return REndLineBreak_EndLinebreak() }

// TypVarsSeq is def typVarsSeq: Seq[PTypeVarDecl] = typVars.map(_.inner.toSeq).getOrElse(Nil).
func (x *PDomain) TypVarsSeq() []*PTypeVarDecl {
    if x.sourceDomain!=nil{v,known:=sourcePDomainTypVars(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PDomain typVarsSeq"})};return v.Values()}
	if t, ok := x.typVars.Unpack(); ok {
		return t.Inner().ToSeq()
	}
	return nil
}

// Funcs is def funcs: Seq[PDomainFunction] = members.inner.toSeq.collect { case f: PDomainFunction => f }.
func (x *PDomain) Funcs() []*PDomainFunction {
    if x.sourceDomain!=nil{v,known:=sourcePDomainFuncs(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PDomain funcs"})};return v.Values()}
	var out []*PDomainFunction
	for _, m := range x.members.Inner().ToSeq() {
		if f, ok := m.(*PDomainFunction); ok {
			out = append(out, f)
		}
	}
	return out
}

// Axioms is def axioms: Seq[PAxiom] = members.inner.toSeq.collect { case a: PAxiom => a }.
func (x *PDomain) Axioms() []*PAxiom {
    if x.sourceDomain!=nil{v,known:=sourcePDomainAxioms(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PDomain axioms"})};return v.Values()}
	var out []*PAxiom
	for _, m := range x.members.Inner().ToSeq() {
		if a, ok := m.(*PAxiom); ok {
			out = append(out, a)
		}
	}
	return out
}

// PDomainFunctionInterpretation is the case class PDomainFunctionInterpretation(k: PKw.Interpretation, i: PStringLiteral)
// (val pos: (Position, Position)) extends PNode.
type PDomainFunctionInterpretation struct {
	PNodeBase
	k *PReserved
	i *PStringLiteral
}

func NewPDomainFunctionInterpretation(k *PReserved, i *PStringLiteral, pos rt.Tuple2[Position, Position]) *PDomainFunctionInterpretation {
	x := &PDomainFunctionInterpretation{k: k, i: i}
	x.InitPNode(x, pos)
	return x
}
func (*PDomainFunctionInterpretation) ProductPrefix() string    { return "PDomainFunctionInterpretation" }
func (x *PDomainFunctionInterpretation) ProductElements() []any { return []any{x.k, x.i} }
func (x *PDomainFunctionInterpretation) ConstructFrom(args []any) any {
	return NewPDomainFunctionInterpretation(rt.As[*PReserved](args[0]), rt.As[*PStringLiteral](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PDomainFunctionInterpretation) K() *PReserved          { return x.k }
func (x *PDomainFunctionInterpretation) I() *PStringLiteral     { return x.i }

// PDomainMember is the trait PDomainMember extends PScope { def domain: PDomain = getAncestor[PDomain].get }.
type PDomainMember interface {
	PScope
	Is_PDomainMember()
	Domain() *PDomain
}

// PDomainFunction is the case class PDomainFunction(annotations: Seq[PAnnotation], unique: Option[PKw.Unique], keyword: PKw.FunctionD,
// idndef: PIdnDef, args: PDelimited.Comma[PSym.Paren, PDomainFunctionArg], c: PSym.Colon, resultType: PType,
// interpretation: Option[PDomainFunctionInterpretation])(val pos: (Position, Position)) extends PSingleMember with PNoSpecsFunction with PDomainMember.
type PDomainFunction struct {
	PNodeBase
	PScopeMixin
	annotations   []*PAnnotation
	unique        rt.Option[*PReserved]
	keyword       *PReserved
	idndef        *PIdnDef
	args          *PGrouped[*PDelimited[*PDomainFunctionArg, *PReserved]]
	c             *PReserved
	resultType    PType
	interpretation rt.Option[*PDomainFunctionInterpretation]
    sourceDomainFunction *sourcePDomainFunctionOwner
}

func NewPDomainFunction(annotations []*PAnnotation, unique rt.Option[*PReserved], keyword *PReserved, idndef *PIdnDef, args *PGrouped[*PDelimited[*PDomainFunctionArg, *PReserved]], c *PReserved, resultType PType, interpretation rt.Option[*PDomainFunctionInterpretation], pos rt.Tuple2[Position, Position]) *PDomainFunction {
	x := &PDomainFunction{annotations: annotations, unique: unique, keyword: keyword, idndef: idndef, args: args, c: c, resultType: resultType, interpretation: interpretation}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PDomainFunction) Is_PScope()                   {}
func (*PDomainFunction) Is_PAnnotated()               {}
func (*PDomainFunction) Is_REndLineBreak()            {}
func (*PDomainFunction) Is_PMember()                  {}
func (*PDomainFunction) Is_PGlobalDeclaration()       {}
func (*PDomainFunction) Is_PGlobalUniqueDeclaration()  {}
func (*PDomainFunction) Is_PUniqueDeclaration()        {}
func (*PDomainFunction) Is_PSingleMember()            {}
func (*PDomainFunction) Is_PDeclarationInner()         {}
func (*PDomainFunction) Is_PEntity()                   {}
func (*PDomainFunction) Is_PDeclaration()              {}
func (*PDomainFunction) Is_PBackwardDeclaration()      {}
func (*PDomainFunction) Is_PUnnamedTypedDeclaration()  {}
func (*PDomainFunction) Is_PTypedDeclaration()         {}
func (*PDomainFunction) Is_PCallable()                 {}
func (*PDomainFunction) Is_PGlobalCallable()           {}
func (*PDomainFunction) Is_PAnyFunction()              {}
func (*PDomainFunction) Is_PNoSpecsFunction()          {}
func (*PDomainFunction) Is_PDomainMember()             {}
func (*PDomainFunction) ProductPrefix() string        { return "PDomainFunction" }
func (x *PDomainFunction) ProductElements() []any     { return []any{x.annotations, x.unique, x.keyword, x.idndef, x.args, x.c, x.resultType, x.interpretation} }
func (x *PDomainFunction) ConstructFrom(args []any) any {
	return NewPDomainFunction(rt.CastSeq[*PAnnotation](args[0]), rt.CastOption[*PReserved](args[1]), rt.As[*PReserved](args[2]), rt.As[*PIdnDef](args[3]), rt.As[*PGrouped[*PDelimited[*PDomainFunctionArg, *PReserved]]](args[4]), rt.As[*PReserved](args[5]), rt.As[PType](args[6]), rt.CastOption[*PDomainFunctionInterpretation](args[7]), rt.As[rt.Tuple2[Position, Position]](args[8]))
}
func (x *PDomainFunction) Annotations() []*PAnnotation { return x.annotations }
func (x *PDomainFunction) Unique() rt.Option[*PReserved] { return x.unique }
func (x *PDomainFunction) Keyword() *PReserved         { return x.keyword }
func (x *PDomainFunction) Idndef() *PIdnDef             { return x.idndef }
func (x *PDomainFunction) Args() *PGrouped[*PDelimited[PAnyFormalArgDecl, *PReserved]] {
	return pCallableArgs(x.args)
}

// DomainFunctionArgs is the typed accessor for the constructor field `args: PDelimited.Comma[PSym.Paren, PDomainFunctionArg]`.
func (x *PDomainFunction) DomainFunctionArgs() *PGrouped[*PDelimited[*PDomainFunctionArg, *PReserved]] { return x.args }
func (x *PDomainFunction) C() *PReserved                { return x.c }
func (x *PDomainFunction) ResultType() PType            { return x.resultType }
func (x *PDomainFunction) Interpretation() rt.Option[*PDomainFunctionInterpretation] { return x.interpretation }
func (x *PDomainFunction) Declares() []PGlobalDeclaration { return PSingleMember_Declares(x) }

// Body is override def body = None.
func (x *PDomainFunction) Body() rt.Option[PNode] { return rt.None[PNode]() }

// EndLinebreak: The linebreak comes from the Semi delimitation.
func (*PDomainFunction) EndLinebreak() bool { return false }
func (x *PDomainFunction) Typ() PType { return PAnyFunction_Typ(x) }
func (x *PDomainFunction) ReturnNodes() []PNode { return PAnyFunction_ReturnNodes(x) }
func (x *PDomainFunction) FormalArgs() []PAnyFormalArgDecl {
    if x.sourceDomainFunction!=nil{v,known:=sourcePDomainFunctionArgs(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed DomainFunction formalArgs"})};return v.Values()}
    return PCallable_FormalArgs(x)
}
func (x *PDomainFunction) Pres() *PSpecs { return PNoSpecsFunction_Pres(x) }
func (x *PDomainFunction) Posts() *PSpecs { return PNoSpecsFunction_Posts(x) }

// Domain is def domain: PDomain = getAncestor[PDomain].get.
func (x *PDomainFunction) Domain() *PDomain { return PNode_GetAncestor[*PDomain](x).Get() }

// PAxiom is the case class PAxiom(annotations: Seq[PAnnotation], axiom: PKw.Axiom, idndef: Option[PIdnDef], exp: PBracedExp)
// (val pos: (Position, Position)) extends PDomainMember.
type PAxiom struct {
    sourceAxiom *sourcePAxiomOwner
	PNodeBase
	PScopeMixin
	annotations []*PAnnotation
	axiom       *PReserved
	idndef      rt.Option[*PIdnDef]
	exp         *PBracedExp
}

func NewPAxiom(annotations []*PAnnotation, axiom *PReserved, idndef rt.Option[*PIdnDef], exp *PBracedExp, pos rt.Tuple2[Position, Position]) *PAxiom {
	x := &PAxiom{annotations: annotations, axiom: axiom, idndef: idndef, exp: exp}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PAxiom) Is_PDomainMember()         {}
func (*PAxiom) ProductPrefix() string     { return "PAxiom" }
func (x *PAxiom) ProductElements() []any  { return []any{x.annotations, x.axiom, x.idndef, x.exp} }
func (x *PAxiom) ConstructFrom(args []any) any {
	return NewPAxiom(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.CastOption[*PIdnDef](args[2]), rt.As[*PBracedExp](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PAxiom) Annotations() []*PAnnotation { return x.annotations }
func (x *PAxiom) Axiom() *PReserved           { return x.axiom }
func (x *PAxiom) Idndef() rt.Option[*PIdnDef] { return x.idndef }
func (x *PAxiom) Exp() *PBracedExp            { return x.exp }

// Domain is def domain: PDomain = getAncestor[PDomain].get.
func (x *PAxiom) Domain() *PDomain { return PNode_GetAncestor[*PDomain](x).Get() }

// PDomainInterpretation is the case class PDomainInterpretation(name: PRawString, c: PSym.Colon, lit: PStringLiteral)
// (val pos: (Position, Position)) extends PNode.
type PDomainInterpretation struct {
	PNodeBase
	name *PRawString
	c    *PReserved
	lit  *PStringLiteral
}

func NewPDomainInterpretation(name *PRawString, c *PReserved, lit *PStringLiteral, pos rt.Tuple2[Position, Position]) *PDomainInterpretation {
	x := &PDomainInterpretation{name: name, c: c, lit: lit}
	x.InitPNode(x, pos)
	return x
}
func (*PDomainInterpretation) ProductPrefix() string    { return "PDomainInterpretation" }
func (x *PDomainInterpretation) ProductElements() []any { return []any{x.name, x.c, x.lit} }
func (x *PDomainInterpretation) ConstructFrom(args []any) any {
	return NewPDomainInterpretation(rt.As[*PRawString](args[0]), rt.As[*PReserved](args[1]), rt.As[*PStringLiteral](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PDomainInterpretation) Name() *PRawString      { return x.name }
func (x *PDomainInterpretation) C() *PReserved          { return x.c }
func (x *PDomainInterpretation) Lit() *PStringLiteral   { return x.lit }

// PDomainInterpretations is the case class PDomainInterpretations(k: PReserved[PKeywordLang], m: PDelimited.Comma[PSym.Paren, PDomainInterpretation])
// (val pos: (Position, Position)) extends PNode.
type PDomainInterpretations struct {
	PNodeBase
    sourceInterpretations *sourcePDomainInterpretationsOwner
	k *PReserved
	m *PGrouped[*PDelimited[*PDomainInterpretation, *PReserved]]
}

func NewPDomainInterpretations(k *PReserved, m *PGrouped[*PDelimited[*PDomainInterpretation, *PReserved]], pos rt.Tuple2[Position, Position]) *PDomainInterpretations {
	x := &PDomainInterpretations{k: k, m: m}
	x.InitPNode(x, pos)
	return x
}
func (*PDomainInterpretations) ProductPrefix() string    { return "PDomainInterpretations" }
func (x *PDomainInterpretations) ProductElements() []any { return []any{x.k, x.m} }
func (x *PDomainInterpretations) ConstructFrom(args []any) any {
	return NewPDomainInterpretations(rt.As[*PReserved](args[0]), rt.As[*PGrouped[*PDelimited[*PDomainInterpretation, *PReserved]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PDomainInterpretations) K() *PReserved { return x.k }
func (x *PDomainInterpretations) M() *PGrouped[*PDelimited[*PDomainInterpretation, *PReserved]] { return x.m }

// Interps is def interps: Map[String, String] = m.inner.toSeq.map(i => i.name.str -> i.lit.str).toMap.
func (x *PDomainInterpretations) Interps() rt.Map[string, string] {
    if x.sourceInterpretations!=nil{m,k:=sourcePDomainInterpretationMap(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainInterpretations.map"})};return m.native}
	var m rt.Map[string, string]
	for _, i := range x.m.Inner().ToSeq() {
		m = m.Updated(i.Name().Str(), i.Lit().Str())
	}
	return m
}

// Reformat is override def reformat = RNode.rne(RNode.rlb() ++ super.reformat) ++ RNode.rlb().
func (x *PDomainInterpretations) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return rt.Concat(RNodeObj.Rne(rt.Concat(RNodeObj.Rlb(), x.PNodeBase.Reformat(ctx, f))), RNodeObj.Rlb())
}

// PFields is the case class PFields(annotations: Seq[PAnnotation], field: PKw.Field, fields: PDelimited[PFieldDecl, PSym.Comma],
// s: Option[PSym.Semi])(val pos: (Position, Position)) extends PMember.
type PFields struct {
	PNodeBase
	PScopeMixin
	annotations []*PAnnotation
	field       *PReserved
	fields      *PDelimited[*PFieldDecl, *PReserved]
	s           rt.Option[*PReserved]
    sourceFields *sourcePFieldsOwner
}

func NewPFields(annotations []*PAnnotation, field *PReserved, fields *PDelimited[*PFieldDecl, *PReserved], s rt.Option[*PReserved], pos rt.Tuple2[Position, Position]) *PFields {
	x := &PFields{annotations: annotations, field: field, fields: fields, s: s}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PFields) Is_PScope()                 {}
func (*PFields) Is_PAnnotated()             {}
func (*PFields) Is_REndLineBreak()          {}
func (*PFields) Is_PMember()                {}
func (*PFields) ProductPrefix() string      { return "PFields" }
func (x *PFields) ProductElements() []any   { return []any{x.annotations, x.field, x.fields, x.s} }
func (x *PFields) ConstructFrom(args []any) any {
	return NewPFields(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.As[*PDelimited[*PFieldDecl, *PReserved]](args[2]), rt.CastOption[*PReserved](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PFields) Annotations() []*PAnnotation            { return x.annotations }
func (x *PFields) Field() *PReserved                       { return x.field }
func (x *PFields) Fields() *PDelimited[*PFieldDecl, *PReserved] { return x.fields }
func (x *PFields) S() rt.Option[*PReserved]                { return x.s }
func (*PFields) EndLinebreak() bool { return REndLineBreak_EndLinebreak() }

// Declares is override def declares: Seq[PGlobalDeclaration] = fields.toSeq.
func (x *PFields) Declares() []PGlobalDeclaration {
    if x.sourceFields!=nil{v,known:=sourcePFieldsDeclares(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Fields declares"})};return v.Values()}
    return rt.Up[PGlobalDeclaration](x.fields.ToSeq())
}

// PSpecs is the case class PSpecs[+T <: PKw.Spec](specs: PDelimited[PSpecification[T], PSym.OptionSemi])(val pos: (Position, Position)) extends PNode.
type PSpecs struct {
	PNodeBase
	specs *PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]]
    sourceSpecs *sourcePSpecsOwner
}

func NewPSpecs(specs *PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]], pos rt.Tuple2[Position, Position]) *PSpecs {
	x := &PSpecs{specs: specs}
	x.InitPNode(x, pos)
	return x
}
func (*PSpecs) ProductPrefix() string    { return "PSpecs" }
func (x *PSpecs) ProductElements() []any { return []any{x.specs} }
func (x *PSpecs) ConstructFrom(args []any) any {
	return NewPSpecs(rt.As[*PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]]](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PSpecs) Specs() *PDelimited[*PSpecification, *ND[rt.Option[*PReserved]]] { return x.specs }

// ToSeq is def toSeq: Seq[PSpecification[T]] = specs.toSeq.
func (x *PSpecs) ToSeq() []*PSpecification {
    if x.sourceSpecs!=nil{v,known:=sourcePSpecsToSeq(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PSpecs.toSeq"})};return v.Values()}
    return x.specs.ToSeq()
}

// Reformat is override def reformat = if (specs.isEmpty) RNode.rn() else RNode.rne(RNode.rl() ++ specs.reformatSuper) ++ RNode.rlb().
func (x *PSpecs) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	if x.specs.IsEmpty() {
		return RNodeObj.Rn()
	}
	return rt.Concat(RNodeObj.Rne(rt.Concat(RNodeObj.Rl(), x.specs.ReformatSuper(ctx, f))), RNodeObj.Rlb())
}

// PSpecsObjT is the object PSpecs.
type PSpecsObjT struct{ _ byte }

var PSpecsObj = &PSpecsObjT{}

// Empty is def empty[T <: PKw.Spec]: PSpecs[T] = PSpecs(PDelimited.empty)(NoPosition, NoPosition).
func (*PSpecsObjT) Empty() *PSpecs {
	return NewPSpecs(PDelimitedObj.Empty[*PSpecification, *ND[rt.Option[*PReserved]]](), rt.T2[Position, Position](NoPosition, NoPosition))
}

// PSpecification is the case class PSpecification[+T <: PKw.Spec](k: PReserved[PKw.Spec], e: PExp)(val pos: (Position, Position)) extends PNode.
type PSpecification struct {
	PNodeBase
	k *PReserved
	e PExp
}

func NewPSpecification(k *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PSpecification {
	x := &PSpecification{k: k, e: e}
	x.InitPNode(x, pos)
	return x
}
func (*PSpecification) ProductPrefix() string    { return "PSpecification" }
func (x *PSpecification) ProductElements() []any { return []any{x.k, x.e} }
func (x *PSpecification) ConstructFrom(args []any) any {
	return NewPSpecification(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PSpecification) K() *PReserved { return x.k }
func (x *PSpecification) E() PExp       { return x.e }

// PFunction is the case class PFunction(annotations: Seq[PAnnotation], keyword: PKw.Function, idndef: PIdnDef, args: PDelimited.Comma[PSym.Paren, PFormalArgDecl],
// c: PSym.Colon, resultType: PType, pres: PSpecs[PKw.PreSpec], posts: PSpecs[PKw.PostSpec], body: Option[PBracedExp])
// (val pos: (Position, Position)) extends PSingleMember with PAnyFunction with PGlobalCallableNamedArgs.
type PFunction struct {
	PNodeBase
	PScopeMixin
	annotations []*PAnnotation
	keyword     *PReserved
	idndef      *PIdnDef
	args        *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]]
	c           *PReserved
	resultType  PType
	pres        *PSpecs
	posts       *PSpecs
	body        rt.Option[*PBracedExp]
    sourceFunction *sourcePFunctionOwner
}

func NewPFunction(annotations []*PAnnotation, keyword *PReserved, idndef *PIdnDef, args *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]], c *PReserved, resultType PType, pres *PSpecs, posts *PSpecs, body rt.Option[*PBracedExp], pos rt.Tuple2[Position, Position]) *PFunction {
	x := &PFunction{annotations: annotations, keyword: keyword, idndef: idndef, args: args, c: c, resultType: resultType, pres: pres, posts: posts, body: body}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PFunction) Is_PScope()                    {}
func (*PFunction) Is_PAnnotated()                {}
func (*PFunction) Is_REndLineBreak()             {}
func (*PFunction) Is_PMember()                   {}
func (*PFunction) Is_PGlobalDeclaration()        {}
func (*PFunction) Is_PGlobalUniqueDeclaration()  {}
func (*PFunction) Is_PUniqueDeclaration()         {}
func (*PFunction) Is_PSingleMember()             {}
func (*PFunction) Is_PDeclarationInner()          {}
func (*PFunction) Is_PEntity()                    {}
func (*PFunction) Is_PDeclaration()               {}
func (*PFunction) Is_PBackwardDeclaration()       {}
func (*PFunction) Is_PUnnamedTypedDeclaration()   {}
func (*PFunction) Is_PTypedDeclaration()          {}
func (*PFunction) Is_PCallable()                  {}
func (*PFunction) Is_PGlobalCallable()            {}
func (*PFunction) Is_PAnyFunction()               {}
func (*PFunction) Is_PGlobalCallableNamedArgs()   {}
func (*PFunction) ProductPrefix() string          { return "PFunction" }
func (x *PFunction) ProductElements() []any       { return []any{x.annotations, x.keyword, x.idndef, x.args, x.c, x.resultType, x.pres, x.posts, x.body} }
func (x *PFunction) ConstructFrom(args []any) any {
	return NewPFunction(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.As[*PIdnDef](args[2]), rt.As[*PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]]](args[3]), rt.As[*PReserved](args[4]), rt.As[PType](args[5]), rt.As[*PSpecs](args[6]), rt.As[*PSpecs](args[7]), rt.CastOption[*PBracedExp](args[8]), rt.As[rt.Tuple2[Position, Position]](args[9]))
}
func (x *PFunction) Annotations() []*PAnnotation { return x.annotations }
func (x *PFunction) Keyword() *PReserved          { return x.keyword }
func (x *PFunction) Idndef() *PIdnDef             { return x.idndef }
func (x *PFunction) Args() *PGrouped[*PDelimited[PAnyFormalArgDecl, *PReserved]] {
	return pCallableArgs(x.args)
}
func (x *PFunction) TypedArgs() *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]] { return x.args }
func (x *PFunction) C() *PReserved                { return x.c }
func (x *PFunction) ResultType() PType            { return x.resultType }
func (x *PFunction) Pres() *PSpecs                { return x.pres }
func (x *PFunction) Posts() *PSpecs               { return x.posts }
func (x *PFunction) Body() rt.Option[PNode] {
	return x.body.Map(func(b *PBracedExp) PNode { return b })
}
func (x *PFunction) Declares() []PGlobalDeclaration { return PSingleMember_Declares(x) }
func (*PFunction) EndLinebreak() bool { return REndLineBreak_EndLinebreak() }
func (x *PFunction) Typ() PType { return PAnyFunction_Typ(x) }
func (x *PFunction) ReturnNodes() []PNode { return PAnyFunction_ReturnNodes(x) }
func (x *PFunction) FormalArgs() []PAnyFormalArgDecl {
    if x.sourceFunction!=nil{
        o,known:=sourcePFunctionFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PFunction formalArgs"})}
        v,known:=sourceParsedFormalArgs(o.args);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PFunction formalArgs List"})};w,known:=sourcewriterlist.CovariantView[*PFormalArgDecl,PAnyFormalArgDecl](v);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PFunction formalArgs covariance"})};return w.Values()
    }
    return rt.Up[PAnyFormalArgDecl](x.args.Inner().ToSeq())
}

// PPredicate is the case class PPredicate(annotations: Seq[PAnnotation], keyword: PKw.Predicate, idndef: PIdnDef, args: PDelimited.Comma[PSym.Paren, PFormalArgDecl],
// body: Option[PBracedExp])(val pos: (Position, Position)) extends PSingleMember with PNoSpecsFunction with PGlobalCallableNamedArgs.
type PPredicate struct {
	PNodeBase
	PScopeMixin
	annotations []*PAnnotation
	keyword     *PReserved
	idndef      *PIdnDef
	args        *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]]
	body        rt.Option[*PBracedExp]
    sourcePredicate *sourcePPredicateOwner
}

func NewPPredicate(annotations []*PAnnotation, keyword *PReserved, idndef *PIdnDef, args *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]], body rt.Option[*PBracedExp], pos rt.Tuple2[Position, Position]) *PPredicate {
	x := &PPredicate{annotations: annotations, keyword: keyword, idndef: idndef, args: args, body: body}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PPredicate) Is_PScope()                    {}
func (*PPredicate) Is_PAnnotated()                {}
func (*PPredicate) Is_REndLineBreak()             {}
func (*PPredicate) Is_PMember()                   {}
func (*PPredicate) Is_PGlobalDeclaration()        {}
func (*PPredicate) Is_PGlobalUniqueDeclaration()  {}
func (*PPredicate) Is_PUniqueDeclaration()         {}
func (*PPredicate) Is_PSingleMember()             {}
func (*PPredicate) Is_PDeclarationInner()          {}
func (*PPredicate) Is_PEntity()                    {}
func (*PPredicate) Is_PDeclaration()               {}
func (*PPredicate) Is_PBackwardDeclaration()       {}
func (*PPredicate) Is_PUnnamedTypedDeclaration()   {}
func (*PPredicate) Is_PTypedDeclaration()          {}
func (*PPredicate) Is_PCallable()                  {}
func (*PPredicate) Is_PGlobalCallable()            {}
func (*PPredicate) Is_PAnyFunction()               {}
func (*PPredicate) Is_PNoSpecsFunction()           {}
func (*PPredicate) Is_PGlobalCallableNamedArgs()   {}
func (*PPredicate) ProductPrefix() string          { return "PPredicate" }
func (x *PPredicate) ProductElements() []any       { return []any{x.annotations, x.keyword, x.idndef, x.args, x.body} }
func (x *PPredicate) ConstructFrom(args []any) any {
	return NewPPredicate(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.As[*PIdnDef](args[2]), rt.As[*PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]]](args[3]), rt.CastOption[*PBracedExp](args[4]), rt.As[rt.Tuple2[Position, Position]](args[5]))
}
func (x *PPredicate) Annotations() []*PAnnotation { return x.annotations }
func (x *PPredicate) Keyword() *PReserved          { return x.keyword }
func (x *PPredicate) Idndef() *PIdnDef             { return x.idndef }
func (x *PPredicate) Args() *PGrouped[*PDelimited[PAnyFormalArgDecl, *PReserved]] {
	return pCallableArgs(x.args)
}
func (x *PPredicate) TypedArgs() *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]] { return x.args }
func (x *PPredicate) Body() rt.Option[PNode] {
	return x.body.Map(func(b *PBracedExp) PNode { return b })
}
func (x *PPredicate) Declares() []PGlobalDeclaration { return PSingleMember_Declares(x) }
func (*PPredicate) EndLinebreak() bool { return REndLineBreak_EndLinebreak() }

// C is override def c = PReserved.implied(PSym.Colon).
func (x *PPredicate) C() *PReserved { return PReservedObj.Implied(Colon) }

// ResultType is override def resultType = Predicate.
func (x *PPredicate) ResultType() PType { return TypeHelper.Predicate() }

func (x *PPredicate) Typ() PType { return PAnyFunction_Typ(x) }
func (x *PPredicate) ReturnNodes() []PNode { return PAnyFunction_ReturnNodes(x) }
func (x *PPredicate) FormalArgs() []PAnyFormalArgDecl {
    if x.sourcePredicate!=nil{
        o,known:=sourcePPredicateFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PPredicate formalArgs"})}
        v,known:=sourceParsedFormalArgs(o.args);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PPredicate formalArgs List"})};w,known:=sourcewriterlist.CovariantView[*PFormalArgDecl,PAnyFormalArgDecl](v);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PPredicate formalArgs covariance"})};return w.Values()
    }
    return rt.Up[PAnyFormalArgDecl](x.args.Inner().ToSeq())
}
func (x *PPredicate) Pres() *PSpecs { return PNoSpecsFunction_Pres(x) }
func (x *PPredicate) Posts() *PSpecs { return PNoSpecsFunction_Posts(x) }

// PMethod is the case class PMethod(annotations: Seq[PAnnotation], keyword: PKw.Method, idndef: PIdnDef, args: PDelimited.Comma[PSym.Paren, PFormalArgDecl],
// returns: Option[PMethodReturns], pres: PSpecs[PKw.PreSpec], posts: PSpecs[PKw.PostSpec], body: Option[PSeqn])
// (val pos: (Position, Position)) extends PSingleMember with PGlobalCallableNamedArgs.
type PMethod struct {
	PNodeBase
	PScopeMixin
	annotations []*PAnnotation
	keyword     *PReserved
	idndef      *PIdnDef
	args        *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]]
	returns     rt.Option[*PMethodReturns]
	pres        *PSpecs
	posts       *PSpecs
	body        rt.Option[*PSeqn]
    sourceMethod *sourcePMethodOwner
}

func NewPMethod(annotations []*PAnnotation, keyword *PReserved, idndef *PIdnDef, args *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]], returns rt.Option[*PMethodReturns], pres *PSpecs, posts *PSpecs, body rt.Option[*PSeqn], pos rt.Tuple2[Position, Position]) *PMethod {
	x := &PMethod{annotations: annotations, keyword: keyword, idndef: idndef, args: args, returns: returns, pres: pres, posts: posts, body: body}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PMethod) Is_PScope()                    {}
func (*PMethod) Is_PAnnotated()                {}
func (*PMethod) Is_REndLineBreak()             {}
func (*PMethod) Is_PMember()                   {}
func (*PMethod) Is_PGlobalDeclaration()        {}
func (*PMethod) Is_PGlobalUniqueDeclaration()  {}
func (*PMethod) Is_PUniqueDeclaration()         {}
func (*PMethod) Is_PSingleMember()             {}
func (*PMethod) Is_PDeclarationInner()          {}
func (*PMethod) Is_PEntity()                    {}
func (*PMethod) Is_PDeclaration()               {}
func (*PMethod) Is_PBackwardDeclaration()       {}
func (*PMethod) Is_PCallable()                  {}
func (*PMethod) Is_PGlobalCallable()            {}
func (*PMethod) Is_PGlobalCallableNamedArgs()   {}
func (*PMethod) ProductPrefix() string          { return "PMethod" }
func (x *PMethod) ProductElements() []any       { return []any{x.annotations, x.keyword, x.idndef, x.args, x.returns, x.pres, x.posts, x.body} }
func (x *PMethod) ConstructFrom(args []any) any {
	return NewPMethod(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.As[*PIdnDef](args[2]), rt.As[*PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]]](args[3]), rt.CastOption[*PMethodReturns](args[4]), rt.As[*PSpecs](args[5]), rt.As[*PSpecs](args[6]), rt.CastOption[*PSeqn](args[7]), rt.As[rt.Tuple2[Position, Position]](args[8]))
}
func (x *PMethod) Annotations() []*PAnnotation { return x.annotations }
func (x *PMethod) Keyword() *PReserved          { return x.keyword }
func (x *PMethod) Idndef() *PIdnDef             { return x.idndef }
func (x *PMethod) Args() *PGrouped[*PDelimited[PAnyFormalArgDecl, *PReserved]] {
	return pCallableArgs(x.args)
}
func (x *PMethod) TypedArgs() *PGrouped[*PDelimited[*PFormalArgDecl, *PReserved]] { return x.args }
func (x *PMethod) Returns() rt.Option[*PMethodReturns] { return x.returns }
func (x *PMethod) Pres() *PSpecs                { return x.pres }
func (x *PMethod) Posts() *PSpecs               { return x.posts }
func (x *PMethod) Body() rt.Option[PNode] {
	return x.body.Map(func(b *PSeqn) PNode { return b })
}
func (x *PMethod) Declares() []PGlobalDeclaration { return PSingleMember_Declares(x) }
func (*PMethod) EndLinebreak() bool { return REndLineBreak_EndLinebreak() }
func (x *PMethod) FormalArgs() []PAnyFormalArgDecl {
    if x.sourceMethod!=nil{
        o,known:=sourcePMethodFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PMethod formalArgs"})}
        v,known:=sourceParsedFormalArgs(o.args);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PMethod formalArgs List"})};w,known:=sourcewriterlist.CovariantView[*PFormalArgDecl,PAnyFormalArgDecl](v);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PMethod formalArgs covariance"})};return w.Values()
    }
    return rt.Up[PAnyFormalArgDecl](x.args.Inner().ToSeq())
}

// FormalReturns is def formalReturns: Seq[PFormalReturnDecl] = returns.map(_.formalReturns.inner.toSeq).getOrElse(Nil).
func (x *PMethod) FormalReturns() []*PFormalReturnDecl {
    if x.sourceMethod!=nil{v,known:=sourcePMethodReturns(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PMethod formalReturns"})};return v.Values()}
	if r, ok := x.returns.Unpack(); ok {
		return r.FormalReturns().Inner().ToSeq()
	}
	return nil
}

// ReturnNodes is override def returnNodes = returns.toSeq.
func (x *PMethod) ReturnNodes() []PNode {
	if r, ok := x.returns.Unpack(); ok {
		return []PNode{r}
	}
	return nil
}

// PMethodReturns is the case class PMethodReturns(k: PKw.Returns, formalReturns: PGrouped.Paren[PDelimited[PFormalReturnDecl, PSym.Comma]])
// (val pos: (Position, Position)) extends PNode.
type PMethodReturns struct {
	PNodeBase
	k             *PReserved
	formalReturns *PGrouped[*PDelimited[*PFormalReturnDecl, *PReserved]]
}

func NewPMethodReturns(k *PReserved, formalReturns *PGrouped[*PDelimited[*PFormalReturnDecl, *PReserved]], pos rt.Tuple2[Position, Position]) *PMethodReturns {
	x := &PMethodReturns{k: k, formalReturns: formalReturns}
	x.InitPNode(x, pos)
	return x
}
func (*PMethodReturns) ProductPrefix() string    { return "PMethodReturns" }
func (x *PMethodReturns) ProductElements() []any { return []any{x.k, x.formalReturns} }
func (x *PMethodReturns) ConstructFrom(args []any) any {
	return NewPMethodReturns(rt.As[*PReserved](args[0]), rt.As[*PGrouped[*PDelimited[*PFormalReturnDecl, *PReserved]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PMethodReturns) K() *PReserved { return x.k }
func (x *PMethodReturns) FormalReturns() *PGrouped[*PDelimited[*PFormalReturnDecl, *PReserved]] { return x.formalReturns }

/**
  * Used for parsing annotation for top level members. Passed as an argument to the members to construct them.
  */
// PAnnotationsPosition is the case class PAnnotationsPosition(annotations: Seq[PAnnotation], pos: (FilePosition, FilePosition)).
type PAnnotationsPosition struct {
    sourceAnnotations *sourceParserAnnotationsPositionOwner
	annotations []*PAnnotation
	pos         rt.Tuple2[Position, Position]
}

func NewPAnnotationsPosition(annotations []*PAnnotation, pos rt.Tuple2[Position, Position]) *PAnnotationsPosition {
	return &PAnnotationsPosition{annotations: annotations, pos: pos}
}
func (*PAnnotationsPosition) ProductPrefix() string    { return "PAnnotationsPosition" }
func (x *PAnnotationsPosition) ProductElements() []any { return []any{x.annotations, x.pos} }
func (x *PAnnotationsPosition) Annotations() []*PAnnotation { return x.annotations }
func (x *PAnnotationsPosition) Pos() rt.Tuple2[Position, Position] { return x.pos }

// PAnnotation is the case class PAnnotation(at: PSym.At, key: PRawString, values: PGrouped.Paren[PDelimited[PStringLiteral, PSym.Comma]])
// (val pos: (Position, Position)) extends PNode with REndLineBreak.
type PAnnotation struct {
	PNodeBase
	at     *PReserved
	key    *PRawString
	values *PGrouped[*PDelimited[*PStringLiteral, *PReserved]]
}

func NewPAnnotation(at *PReserved, key *PRawString, values *PGrouped[*PDelimited[*PStringLiteral, *PReserved]], pos rt.Tuple2[Position, Position]) *PAnnotation {
	x := &PAnnotation{at: at, key: key, values: values}
	x.InitPNode(x, pos)
	return x
}
func (*PAnnotation) Is_REndLineBreak()        {}
func (*PAnnotation) ProductPrefix() string    { return "PAnnotation" }
func (x *PAnnotation) ProductElements() []any { return []any{x.at, x.key, x.values} }
func (x *PAnnotation) ConstructFrom(args []any) any {
	return NewPAnnotation(rt.As[*PReserved](args[0]), rt.As[*PRawString](args[1]), rt.As[*PGrouped[*PDelimited[*PStringLiteral, *PReserved]]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PAnnotation) At() *PReserved     { return x.at }
func (x *PAnnotation) Key() *PRawString    { return x.key }
func (x *PAnnotation) Values() *PGrouped[*PDelimited[*PStringLiteral, *PReserved]] { return x.values }
func (*PAnnotation) EndLinebreak() bool { return REndLineBreak_EndLinebreak() }

// Any unenclosed string (e.g. `hello`)
// PRawString is the case class PRawString(str: String)(val pos: (Position, Position)) extends PNode with PLeaf.
type PRawString struct {
	PNodeBase
	str string
}

func NewPRawString(str string, pos rt.Tuple2[Position, Position]) *PRawString {
	x := &PRawString{str: str}
	x.InitPNode(x, pos)
	return x
}
func (*PRawString) Is_PLeaf()                 {}
func (*PRawString) ProductPrefix() string     { return "PRawString" }
func (x *PRawString) ProductElements() []any  { return []any{x.str} }
func (x *PRawString) ConstructFrom(args []any) any {
	return NewPRawString(args[0].(string), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PRawString) Str() string { return x.str }

// Display is override def display: String = str.
func (x *PRawString) Display() string { return x.str }
func (x *PRawString) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PLeaf_Reformat(x, ctx, f)
}

// Any enclosed string (e.g. `"hello"`)
// PStringLiteral is the case class PStringLiteral(grouped: PGrouped[_, PRawString])(val pos: (Position, Position)) extends PNode.
type PStringLiteral struct {
	PNodeBase
	grouped *PGrouped[*PRawString]
}

func NewPStringLiteral(grouped *PGrouped[*PRawString], pos rt.Tuple2[Position, Position]) *PStringLiteral {
	x := &PStringLiteral{grouped: grouped}
	x.InitPNode(x, pos)
	return x
}
func (*PStringLiteral) ProductPrefix() string    { return "PStringLiteral" }
func (x *PStringLiteral) ProductElements() []any { return []any{x.grouped} }
func (x *PStringLiteral) ConstructFrom(args []any) any {
	return NewPStringLiteral(rt.As[*PGrouped[*PRawString]](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PStringLiteral) Grouped() *PGrouped[*PRawString] { return x.grouped }

// Str is def str: String = grouped.inner.str.
func (x *PStringLiteral) Str() string { return x.grouped.Inner().Str() }

// PExtender is the trait PExtender extends PNode.
type PExtender interface {
	PNode
	Is_PExtender()
	Typecheck(t *TypeChecker, n *NameAnalyser) rt.Option[[]string]
	Typecheck2(t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string]
	TranslateMemberSignature(t *Translator) Member
	TranslateMember(t *Translator) Member
	TranslateStmt(t *Translator) Stmt
	TranslateExp(t *Translator) Exp
	TranslateType(t *Translator) Type
}

// PExtender_Typecheck is def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]] = ???.
func PExtender_Typecheck(self PExtender, t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// PExtender_Typecheck2 is def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]] = ???.
func PExtender_Typecheck2(self PExtender, t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// PExtender_TranslateMemberSignature is def translateMemberSignature(t: Translator): Member = ???.
func PExtender_TranslateMemberSignature(self PExtender, t *Translator) Member {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// PExtender_TranslateMember is def translateMember(t: Translator): Member = ???.
func PExtender_TranslateMember(self PExtender, t *Translator) Member {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// PExtender_TranslateStmt is def translateStmt(t: Translator): Stmt = ???.
func PExtender_TranslateStmt(self PExtender, t *Translator) Stmt {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// PExtender_TranslateExp is def translateExp(t: Translator): Exp = ???.
func PExtender_TranslateExp(self PExtender, t *Translator) Exp {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// PExtender_TranslateType is def translateType(t: Translator): Type = ???.
func PExtender_TranslateType(self PExtender, t *Translator) Type {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// Trivia (comments, whitespaces)
// PTrivia is the trait PTrivia.
type PTrivia interface {
	Is_PTrivia()
}

// PSpace is the case class PSpace() extends PTrivia.
type PSpace struct{ _ byte }

var pSpaceValue = &PSpace{}

func NewPSpace() *PSpace { return pSpaceValue }
func (*PSpace) Is_PTrivia()              {}
func (*PSpace) ProductPrefix() string    { return "PSpace" }
func (*PSpace) ProductElements() []any   { return nil }

// PNewLine is the case class PNewLine() extends PTrivia.
type PNewLine struct{ _ byte }

var pNewLineValue = &PNewLine{}

func NewPNewLine() *PNewLine { return pNewLineValue }
func (*PNewLine) Is_PTrivia()              {}
func (*PNewLine) ProductPrefix() string    { return "PNewLine" }
func (*PNewLine) ProductElements() []any   { return nil }

// PComment is the case class PComment(inner: String, trimmed: Boolean) extends PTrivia.
type PComment struct {
	inner   string
	trimmed bool
}

func NewPComment(inner string, trimmed bool) *PComment { return &PComment{inner: inner, trimmed: trimmed} }
func (*PComment) Is_PTrivia()             {}
func (*PComment) ProductPrefix() string   { return "PComment" }
func (x *PComment) ProductElements() []any { return []any{x.inner, x.trimmed} }
func (x *PComment) Inner() string          { return x.inner }

// Trimmed is val trimmed: Boolean.
func (x *PComment) Trimmed() bool { return x.trimmed }

// Str is def str: String = inner.
func (x *PComment) Str() string { return x.inner }

// PCommentObjT is the object PComment.
type PCommentObjT struct{ _ byte }

var PCommentObj = &PCommentObjT{}

// Apply is def apply(inner: String): PComment.
//
//	// For line comments, the parser will by default include the newline
//	// in the comment. However, for the reformatter it is important that
//	// we strip the newline from the comment and add it manually via a
//	// linebreak instead, so we strip it here.
//	val trimmed = inner.endsWith("\n") || inner.endsWith("\r\n");
//	PComment(inner.trim, trimmed)
func (*PCommentObjT) Apply(inner string) *PComment {
	trimmed := strings.HasSuffix(inner, "\n") || strings.HasSuffix(inner, "\r\n")
	return NewPComment(rt.JavaTrim(inner), trimmed)
}


// PMapDomain is the case class PMapDomain(keyword: PKwOp.Domain, base: PGrouped.Paren[PExp])(val pos: (Position, Position)) extends POpApp.
type PMapDomain struct {
	PExpBase
	POpAppMixin
	keyword    *PReserved
	base       *PGrouped[PExp]
	keyType    *PDomainType
	valueType  *PDomainType
	signatures []PTypeSubstitution
}

func NewPMapDomain(keyword *PReserved, base *PGrouped[PExp], pos rt.Tuple2[Position, Position]) *PMapDomain {
	x := &PMapDomain{keyword: keyword, base: base}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.keyType = PTypeVar.Apply("#K")
	x.valueType = PTypeVar.Apply("#E")
	x.signatures = []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(
		rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeMap(x.keyType, x.valueType)),
		rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.MakeSet(x.keyType)),
	))}
	return x
}
func (*PMapDomain) Is_PDefineBody()           {}
func (*PMapDomain) Is_POpApp()                {}
func (*PMapDomain) ProductPrefix() string     { return "PMapDomain" }
func (x *PMapDomain) ProductElements() []any  { return []any{x.keyword, x.base} }
func (x *PMapDomain) ConstructFrom(args []any) any {
	return NewPMapDomain(rt.As[*PReserved](args[0]), rt.As[*PGrouped[PExp]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PMapDomain) Keyword() *PReserved { return x.keyword }
func (x *PMapDomain) Base() *PGrouped[PExp] { return x.base }

// KeyType is val keyType: PDomainType = PTypeVar("#K").
func (x *PMapDomain) KeyType() *PDomainType { return x.keyType }

// ValueType is val valueType: PDomainType = PTypeVar("#E").
func (x *PMapDomain) ValueType() *PDomainType { return x.valueType }

// Args is override val args = Seq(base.inner).
func (x *PMapDomain) Args() []PExp { return []PExp{x.base.Inner()} }

// ExtraLocalTypeVariables is override val extraLocalTypeVariables: Set[PDomainType] = Set(keyType, valueType).
func (x *PMapDomain) ExtraLocalTypeVariables() rt.Set[*PDomainType] {
	return rt.SetOf[*PDomainType](x.keyType, x.valueType)
}

// Signatures is override val signatures: List[PTypeSubstitution] = List(Map(POpApp.pArgS(0) -> MakeMap(keyType, valueType), POpApp.pResS -> MakeSet(keyType))).
func (x *PMapDomain) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PMapDomain) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PMapDomain) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PMapDomain) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PMapDomain) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PMapDomain) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PMapDomain) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PMapDomain) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// PMapRange is the case class PMapRange(keyword: PKwOp.Range, base: PGrouped.Paren[PExp])(val pos: (Position, Position)) extends POpApp.
type PMapRange struct {
	PExpBase
	POpAppMixin
	keyword    *PReserved
	base       *PGrouped[PExp]
	keyType    *PDomainType
	valueType  *PDomainType
	signatures []PTypeSubstitution
}

func NewPMapRange(keyword *PReserved, base *PGrouped[PExp], pos rt.Tuple2[Position, Position]) *PMapRange {
	x := &PMapRange{keyword: keyword, base: base}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	x.keyType = PTypeVar.Apply("#K")
	x.valueType = PTypeVar.Apply("#E")
	x.signatures = []PTypeSubstitution{PTypeSubstitutionObj.Apply(rt.MapOf(
		rt.T2[string, PType](POpAppObj.PArgS(0), TypeHelper.MakeMap(x.keyType, x.valueType)),
		rt.T2[string, PType](POpAppObj.PResS(), TypeHelper.MakeSet(x.valueType)),
	))}
	return x
}
func (*PMapRange) Is_PDefineBody()           {}
func (*PMapRange) Is_POpApp()                {}
func (*PMapRange) ProductPrefix() string     { return "PMapRange" }
func (x *PMapRange) ProductElements() []any  { return []any{x.keyword, x.base} }
func (x *PMapRange) ConstructFrom(args []any) any {
	return NewPMapRange(rt.As[*PReserved](args[0]), rt.As[*PGrouped[PExp]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PMapRange) Keyword() *PReserved  { return x.keyword }
func (x *PMapRange) Base() *PGrouped[PExp] { return x.base }

// KeyType is val keyType: PDomainType = PTypeVar("#K").
func (x *PMapRange) KeyType() *PDomainType { return x.keyType }

// ValueType is val valueType: PDomainType = PTypeVar("#E").
func (x *PMapRange) ValueType() *PDomainType { return x.valueType }

// Args is override val args = Seq(base.inner).
func (x *PMapRange) Args() []PExp { return []PExp{x.base.Inner()} }

// ExtraLocalTypeVariables is override val extraLocalTypeVariables: Set[PDomainType] = Set(keyType, valueType).
func (x *PMapRange) ExtraLocalTypeVariables() rt.Set[*PDomainType] {
	return rt.SetOf[*PDomainType](x.keyType, x.valueType)
}

// Signatures is override val signatures: List[PTypeSubstitution] = List(Map(POpApp.pArgS(0) -> MakeMap(keyType, valueType), POpApp.pResS -> MakeSet(valueType))).
func (x *PMapRange) Signatures() []PTypeSubstitution { return x.signatures }
func (x *PMapRange) RequirePure() []PExp                       { return POpApp_RequirePure(x) }
func (x *PMapRange) LocalScope() rt.Set[*PDomainType]          { return POpApp_LocalScope(x) }
func (x *PMapRange) TypeSubstitutions() []PTypeSubstitution    { return x.POpAppMixin.TypeSubstitutions() }
func (x *PMapRange) ForceSubstitution(ts PTypeSubstitution)    { POpApp_ForceSubstitution(x, &x.POpAppMixin, ts) }
func (x *PMapRange) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PMapRange) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (x *PMapRange) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }
