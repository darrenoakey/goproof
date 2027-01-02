// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/Ast.scala

package silver

import (
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
	"strings"

	"gobra-direct/viper/rt"
)

/*

This is the Viper abstract syntax description.

Some design choices:
- Everything is either a trait, an abstract class, a case class or a case object.  Everything that we
  instantiate is a case class or case object.
- We use structural equality for everything, which is provided by default for case classes/objects.
- We use local consistency checks when nodes are created if possible, and if we know that the condition
  we check is necessary.
- val vs lazy val: We check consistency in the constructor at various nodes, which prevents us from using
  val fields in many cases due to initialization problems.  For this reason, we use lazy val.
- The AST can represent programs with cycles, for example to represent calls to methods. The cycles are
  handled by using the name of the corresponding program element (stored as a String), which can be looked
  up in the Program itself (e.g. findMethod). This allows AST instances to be immutable.
*/

// Node is a common ancestor for AST nodes.  Note that this trait is not sealed, because we having all
// AST node classes in a single file would be too tedious and difficult to manage.  However,
// there is only a small number of subtypes of Node, all of which are sealed.  These are:
//   - Program
//   - Member
//   - Domain
//   - DomainMember
//   - Exp
//   - Stmt
//   - Type
//   - LocalVarDecl
//   - Trigger
//
// Note that all but Program are transitive subtypes of Node via Hashable. The reason is
// that AST node hashes may depend on the entire program, not just their sub-AST.
type Node interface {
	Rewritable
	Is_Node()
	Subnodes() []Node
	Foreach(f func(Node))
	Iterator() []Node
	VisitOpt(f func(Node) bool)
	HasSubnode(toFind Node) bool
	String() string
	ToOneLinerStr() string
	Transform(pre rt.PF[Node, Node], recurse *rt.EnumValue) Node
	TransformForceCopy(pre rt.PF[Node, Node], recurse *rt.EnumValue) Node
	Replace(original Node, replacement Node) Node
	Contains(n Node) bool
	IsValid() bool
	GetPrettyMetadata() rt.Tuple3[Position, Info, ErrorTrafo]
	GetMetadata() []any
	Check() []*ConsistencyError
	CheckTransitively() []*ConsistencyError
}

type NodeBase struct {
	RewritableBase
	checkTransitively rt.Lazy[[]*ConsistencyError]
    sourceConcreteCheck sourcewriterlist.List[*ConsistencyError]
    sourceDefaultCheck rt.Lazy[sourcewriterlist.List[*ConsistencyError]]
    sourceTransitiveCheck sourcewriterlist.List[*ConsistencyError]
    sourceTransitiveCheckVector sourcewritervec.SourceWriterEffectVector[*ConsistencyError]
    sourceRefuteChildren sourcewriterlist.List[any]
    sourceBackTrafo rt.Lazy[*sourceBackTrafoStrategy]
}

func (b *NodeBase) node() Node { return b.Self().(Node) }
func(b *NodeBase) sourceNodeBase()*NodeBase{return b}

func (*NodeBase) Is_Node() {}

// Subnodes: see Nodes.Subnodes.
func (b *NodeBase) Subnodes() []Node { return Nodes.Subnodes(b.node()) }

// Node_ReduceTree: see Visitor.ReduceTree.
func Node_ReduceTree[A any](self Node, f func(Node, []A) A) A {
	return Visitor.ReduceTree(self, Nodes.Subnodes, f)
}

// Node_ReduceWithContext: see Visitor.ReduceWithContext.
func Node_ReduceWithContext[C, R any](self Node, context C, enter func(Node, C) C, combine func(Node, C, []R) R) R {
	return Visitor.ReduceWithContext(self, Nodes.Subnodes, context, enter, combine)
}

// Foreach applies the given function to the AST node and all its subnodes.
func (b *NodeBase) Foreach(f func(Node)) {
	Visitor.Visit(b.node(), Nodes.Subnodes, func(a Node) (struct{}, bool) { f(a); return struct{}{}, true })
}

// Node_Foreach is Foreach for functions with a result, which is discarded.
func Node_Foreach[A any](self Node, f func(Node) A) {
	self.Foreach(func(n Node) { f(n) })
}

// Iterator builds a new collection with all the AST nodes and returns it.
func (b *NodeBase) Iterator() []Node {
	var elements []Node
	b.node().Foreach(func(x Node) { elements = append(elements, x) })
	return elements
}

// Node_Visit: see Visitor.Visit.
func Node_Visit[A any](self Node, f rt.PF[Node, A]) {
	Visitor.Visit(self, Nodes.Subnodes, f)
}

// Node_VisitWithContext: see Visitor.VisitWithContext.
func Node_VisitWithContext[C any](self Node, c C, f func(C) rt.PF[Node, C]) {
	Visitor.VisitWithContext(self, Nodes.Subnodes, c, f)
}

// Node_VisitWithContextManually: see Visitor.VisitWithContextManually.
func Node_VisitWithContextManually[C, A any](self Node, c C, f func(C) rt.PF[Node, A]) {
	Visitor.VisitWithContextManually(self, Nodes.Subnodes, c, f)
}

// Node_Visit2: see Visitor.Visit2.
func Node_Visit2[A any](self Node, f1 rt.PF[Node, A], f2 rt.PF[Node, A]) {
	Visitor.Visit2(self, Nodes.Subnodes, f1, f2)
}

// VisitOpt: see Visitor.VisitOpt.
func (b *NodeBase) VisitOpt(f func(Node) bool) { Visitor.VisitOpt(b.node(), Nodes.Subnodes, f) }

// Node_VisitOpt2: see Visitor.VisitOpt2.
func Node_VisitOpt2[A any](self Node, f1 func(Node) bool, f2 func(Node) A) {
	Visitor.VisitOpt2(self, Nodes.Subnodes, f1, f2)
}

// Node_ExistsDefined: see Visitor.ExistsDefined.
func Node_ExistsDefined[A any](self Node, f rt.PF[Node, A]) bool {
	return Visitor.ExistsDefined(self, Nodes.Subnodes, f)
}

// HasSubnode: see Visitor.HasSubnode.
func (b *NodeBase) HasSubnode(toFind Node) bool {
	return Visitor.HasSubnode(b.node(), toFind, Nodes.Subnodes)
}

func (b *NodeBase) String() string { return FastPrettyPrinter.Pretty2(b.node()) }

func (b *NodeBase) ToOneLinerStr() string {
	s := b.node().String()
	if i := strings.Index(s, "\n"); i != -1 {
		s = s[:i] + "..."
	}
	return "<" + strings.TrimPrefix(rt.JavaClassName("", b.Self()), ".") + "> ``" + s + "''"
}

// Transform: see ViperStrategy. Upstream defaults: pre = rt.EmptyPF, recurse = Traverse.Innermost().
func (b *NodeBase) Transform(pre rt.PF[Node, Node], recurse *rt.EnumValue) Node {
	return StrategyBuilder.Slim(pre, recurse).Execute(b.node())
}

func (b *NodeBase) TransformForceCopy(pre rt.PF[Node, Node], recurse *rt.EnumValue) Node {
	return StrategyBuilder.Slim(pre, recurse).ForceCopy(true).Execute(b.node())
}

// Node_TransformWithContext allows a transformation with a custom context threaded through.
//
// See ViperStrategy.
func Node_TransformWithContext[C any](self Node, transformation rt.PF[rt.Tuple2[Node, C], rt.Tuple2[Node, C]], initialContext C, recurse *rt.EnumValue) Node {
	return ViperStrategyObj.CustomContext(transformation, initialContext, recurse).Execute(self)
}

func Node_TransformNodeAndContext[C any](self Node, transformation rt.PF[rt.Tuple2[Node, C], rt.Tuple2[Node, C]], initialContext C, recurse *rt.EnumValue) Node {
	return StrategyBuilder.RewriteNodeAndContext(transformation, initialContext, recurse).Execute(self)
}

func (b *NodeBase) Replace(original Node, replacement Node) Node {
	return b.node().Transform(func(n Node) (Node, bool) {
		if rt.Equal(original, n) {
			return replacement, true
		}
		return nil, false
	}, Traverse.Innermost())
}

func Node_Replace2[N Node](self Node, replacements rt.Map[N, Node]) Node {
	if replacements.IsEmpty() {
		return self
	}
	return self.Transform(func(n Node) (Node, bool) {
		if t, ok := n.(N); ok {
			return replacements.Lookup(t)
		}
		return nil, false
	}, Traverse.Innermost())
}

// Node_DeepCollect: see Visitor.DeepCollect.
func Node_DeepCollect[A any](self Node, f rt.PF[Node, A]) []A {
	return Visitor.DeepCollect([]Node{self}, Nodes.Subnodes, f)
}

// Node_ShallowCollect: see Visitor.ShallowCollect.
func Node_ShallowCollect[R any](self Node, f rt.PF[Node, R]) []R {
	return Visitor.ShallowCollect([]Node{self}, Nodes.Subnodes, f)
}

func (b *NodeBase) Contains(n Node) bool {
	return Node_ExistsDefined(b.node(), func(m Node) (struct{}, bool) { return struct{}{}, rt.Equal(n, m) })
}

func Node_Contains2[N Node](self Node) bool {
	return Node_ExistsDefined(self, func(m Node) (struct{}, bool) { _, ok := m.(N); return struct{}{}, ok })
}

// IsValid: to be overridden in subclasses of Node.
func (*NodeBase) IsValid() bool { return true }

// GetPrettyMetadata gets metadata with correct types.
func (b *NodeBase) GetPrettyMetadata() rt.Tuple3[Position, Info, ErrorTrafo] {
	metadata := b.node().GetMetadata()
	rt.Assert(len(metadata) == 3, func() string { return "Invalid number of metadata fields for Node:" + b.node().String() })
	pos, ok := metadata[0].(Position)
	if !ok {
		panic(rt.NewAssertionError("Invalid Info of Node: " + b.node().String()))
	}
	info, ok := metadata[1].(Info)
	if !ok {
		panic(rt.NewAssertionError("Invalid Position of Node: " + b.node().String()))
	}
	errorT, ok := metadata[2].(ErrorTrafo)
	if !ok {
		panic(rt.NewAssertionError("Invalid ErrorTrafo of Node: " + b.node().String()))
	}
	return rt.T3(pos, info, errorT)
}

// GetMetadata is the default if no metadata present. Let subclasses override it if they specify
// position, info or Transformation.
func (*NodeBase) GetMetadata() []any { return []any{NoPosition, NoInfo, NoTrafos} }

// Check returns a list of consistency errors in the node. Only concrete classes should implement check.
func (*NodeBase) Check() []*ConsistencyError { return nil }

// CheckTransitively returns a list of consistency errors in the node as well as all its children nodes.
func (b *NodeBase) CheckTransitively() []*ConsistencyError {
	return b.checkTransitively.Get(func() []*ConsistencyError {
		nodes := func(xs []any) []*ConsistencyError {
			return rt.FlatMap(xs, func(x any) []*ConsistencyError { return x.(Node).CheckTransitively() })
		}
		self := b.node()
		return rt.Concat(self.Check(), rt.FlatMap(self.ProductElements(), func(c any) []*ConsistencyError {
			switch n := c.(type) {
			case nil:
				return nil
			case Node:
				return n.CheckTransitively()
			case rt.AnySet:
				return rt.SetOf(nodes(n.AnyElems())...).ToSeq()
			case rt.AnyOption:
				if x, ok := n.AnyGet(); ok {
					if x, ok := x.(Node); ok {
						return x.CheckTransitively()
					}
				}
				return nil
			}
			if s, ok := rt.AsSeq(c); ok {
				return nodes(s)
			}
			return nil
		}))
	})
}

// TransformableErrors allows a node to have control over the error error message it causes (used in rewriter).
type TransformableErrors interface {
	Is_TransformableErrors()
	// ErrT: methods for error handling.
	ErrT() ErrorTrafo
	TransformError(e AbstractVerificationError) AbstractVerificationError
	TransformReason(e ErrorReason) ErrorReason
	TransformNode(n ErrorNode) ErrorNode
}

// transformableErrors_nodeTrafoStrat is the rewriting strategy to transform every node back that has a
// back transformation specified.
func transformableErrors_nodeTrafoStrat(self TransformableErrors) *RepeatedStrategy[Node] {
	return StrategyBuilder.Slim(func(n Node) (Node, bool) {
		if _, ok := n.(TransformableErrors); ok {
			return self.TransformNode(n.(ErrorNode)), true
		}
		return nil, false
	}, Traverse.TopDown()).Repeat() // Repeat because if a back-transformed node can have a back-transformation again
}

// TransformableErrors_Foldfunc is a helper function for applying the transformations.
func TransformableErrors_Foldfunc[E any](tr rt.PF[E, E], nd E) E {
	if r, ok := tr(nd); ok {
		return r
	}
	return nd
}

// TransformableErrors_TransformError transforms error e back according to the transformations in
// backwards chronological order.
func TransformableErrors_TransformError(self TransformableErrors, e AbstractVerificationError) AbstractVerificationError {
	newError := rt.FoldRight(self.ErrT().ETransformations(), e, TransformableErrors_Foldfunc[AbstractVerificationError])
	transformedNode := transformableErrors_nodeTrafoStrat(self).Execute(newError.OffendingNode()).(ErrorNode)
	return newError.WithNode(transformedNode).(AbstractVerificationError)
}

// TransformableErrors_TransformReason transforms reason e back according to the transformations in
// backwards chronological order.
func TransformableErrors_TransformReason(self TransformableErrors, e ErrorReason) ErrorReason {
	reason := rt.FoldRight(self.ErrT().RTransformations(), e, TransformableErrors_Foldfunc[ErrorReason])
	transformedNode := transformableErrors_nodeTrafoStrat(self).Execute(reason.OffendingNode()).(ErrorNode)
	return reason.WithNode(transformedNode).(ErrorReason)
}

// TransformableErrors_TransformNode transforms node n back according to the specified node.
func TransformableErrors_TransformNode(_ TransformableErrors, n ErrorNode) ErrorNode {
	return n.ErrT().NTransformations().GetOrElse(func() ErrorNode { return n })
}

type (
	errorPF  = rt.PF[AbstractVerificationError, AbstractVerificationError]
	reasonPF = rt.PF[ErrorReason, ErrorReason]
)

// NoTrafosT: in case no error transformation is specified.
type NoTrafosT struct{ _ byte }

var NoTrafos = &NoTrafosT{}

func (*NoTrafosT) Is_ErrorTrafo()                         {}
func (*NoTrafosT) ETransformations() []errorPF            { return nil }
func (*NoTrafosT) RTransformations() []reasonPF           { return nil }
func (*NoTrafosT) NTransformations() rt.Option[ErrorNode] { return rt.None[ErrorNode]() }
func (x *NoTrafosT) Plus(t ErrorTrafo) *Trafos            { return ErrorTrafo_Plus(x, t) }
func (*NoTrafosT) ProductPrefix() string                  { return "NoTrafos" }
func (*NoTrafosT) ProductElements() []any                 { return nil }

// Trafos allows generation of all transformations.
type Trafos struct {
 sourceTrafos *sourceTrafosOwner
	error_ []errorPF
	reason []reasonPF
	node   rt.Option[ErrorNode]
}

func NewTrafos(error_ []errorPF, reason []reasonPF, node rt.Option[ErrorNode]) *Trafos {
	return &Trafos{error_:error_,reason:reason,node:node}
}
func (*Trafos) Is_ErrorTrafo()                           {}
func (x *Trafos) Error() []errorPF {if x.sourceTrafos!=nil{f,k:=sourceSelectedTrafoFields(x);if !k||!f.errors.IsEmpty(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Trafos Error"})}};return x.error_}
func (x *Trafos) Reason() []reasonPF {if x.sourceTrafos!=nil{f,k:=sourceSelectedTrafoFields(x);if !k||!f.reasons.IsEmpty(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Trafos Reason"})}};return x.reason}
func (x *Trafos) Node() rt.Option[ErrorNode]             { return x.node }
func (x *Trafos) ETransformations() []errorPF {if x.sourceTrafos!=nil{f,k:=sourceSelectedTrafoFields(x);if !k||!f.errors.IsEmpty(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Trafos ETransformations"})}};return x.error_}
func (x *Trafos) RTransformations() []reasonPF {if x.sourceTrafos!=nil{f,k:=sourceSelectedTrafoFields(x);if !k||!f.reasons.IsEmpty(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Trafos RTransformations"})}};return x.reason}
func (x *Trafos) NTransformations() rt.Option[ErrorNode] { return x.node }
func (x *Trafos) Plus(t ErrorTrafo) *Trafos              { return ErrorTrafo_Plus(x, t) }
func (*Trafos) ProductPrefix() string                    { return "Trafos" }
func (x *Trafos) ProductElements() []any { if x.sourceTrafos!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Trafos product"})};return []any{x.error_, x.reason, x.node} }

// ErrTrafo creates a new error transformation.
type ErrTrafo struct{ error_ errorPF; sourceOwner *sourceErrTrafoOwner }

func NewErrTrafo(error_ errorPF) *ErrTrafo               { return &ErrTrafo{error_:error_} }
func (*ErrTrafo) Is_ErrorTrafo()                         {}
func (x *ErrTrafo) Error() errorPF { if x.sourceOwner!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified native source ErrTrafo getter"})};return x.error_ }
func (x *ErrTrafo) ETransformations() []errorPF { if x.sourceOwner!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified native source ErrTrafo transformations"})};return []errorPF{x.error_} }
func (x *ErrTrafo) RTransformations() []reasonPF { if x.sourceOwner!=nil{if _,known:=sourceErrTrafoFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"source ErrTrafo reason transformations"})}};return nil }
func (x *ErrTrafo) NTransformations() rt.Option[ErrorNode] { if x.sourceOwner!=nil{if _,known:=sourceErrTrafoFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"source ErrTrafo node transformation"})}};return rt.None[ErrorNode]() }
func (x *ErrTrafo) Plus(t ErrorTrafo) *Trafos            { return ErrorTrafo_Plus(x, t) }
func (*ErrTrafo) ProductPrefix() string                  { return "ErrTrafo" }
func (x *ErrTrafo) ProductElements() []any { if x.sourceOwner!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source ErrTrafo product"})};return []any{x.error_} }

// ReTrafo creates a new reason transformation.
type ReTrafo struct{ reason reasonPF;sourceOwner *sourceReTrafoOwner }

func NewReTrafo(reason reasonPF) *ReTrafo               { return &ReTrafo{reason:reason} }
func (*ReTrafo) Is_ErrorTrafo()                         {}
func (x *ReTrafo) Reason() reasonPF{if x.sourceOwner!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source ReTrafo reason"})};return x.reason}
func (x *ReTrafo) ETransformations() []errorPF{if x.sourceOwner!=nil{if _,k:=sourceReTrafoFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ReTrafo error transformations"})}};return nil}
func (x *ReTrafo) RTransformations() []reasonPF{if x.sourceOwner!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source ReTrafo reason transformations"})};return []reasonPF{x.reason}}
func (x *ReTrafo) NTransformations() rt.Option[ErrorNode]{if x.sourceOwner!=nil{if _,k:=sourceReTrafoFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ReTrafo node transformations"})}};return rt.None[ErrorNode]()}
func (x *ReTrafo) Plus(t ErrorTrafo) *Trafos            { return ErrorTrafo_Plus(x, t) }
func (*ReTrafo) ProductPrefix() string                  { return "ReTrafo" }
func (x *ReTrafo) ProductElements() []any{if x.sourceOwner!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source ReTrafo product"})};return []any{x.reason}}

// NodeTrafo creates a new node transformation.
type NodeTrafo struct{ node ErrorNode; sourceNodeTrafo *sourceNodeTrafoOwner }

func NewNodeTrafo(node ErrorNode) *NodeTrafo                { return &NodeTrafo{node:node} }
func (*NodeTrafo) Is_ErrorTrafo()                           {}
func (x *NodeTrafo) Node() ErrorNode                        { return x.node }
func (*NodeTrafo) ETransformations() []errorPF              { return nil }
func (*NodeTrafo) RTransformations() []reasonPF             { return nil }
func (x *NodeTrafo) NTransformations() rt.Option[ErrorNode] { return rt.Some(x.node) }
func (x *NodeTrafo) Plus(t ErrorTrafo) *Trafos              { return ErrorTrafo_Plus(x, t) }
func (*NodeTrafo) ProductPrefix() string                    { return "NodeTrafo" }
func (x *NodeTrafo) ProductElements() []any                 { return []any{x.node} }

// MakeTrafoPairT combines two Trafos into one.
type MakeTrafoPairT struct{ _ byte }

var MakeTrafoPair = &MakeTrafoPairT{}

func (*MakeTrafoPairT) Apply(first, second ErrorTrafo) ErrorTrafo {
 if sourceErrorTrafoMarked(first)||sourceErrorTrafoMarked(second){v,k:=sourceErrorTrafoPair(first,second);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MakeTrafoPair"})};return v}
	if rt.Equal(first, NoTrafos) {
		return second
	}
	if rt.Equal(second, NoTrafos) {
		return first
	}
	return first.Plus(second)
}

// ErrorTrafo is the base trait for error transformation objects.
type ErrorTrafo interface {
	Is_ErrorTrafo()
	ETransformations() []rt.PF[AbstractVerificationError, AbstractVerificationError]
	RTransformations() []rt.PF[ErrorReason, ErrorReason]
	// NTransformations: The node stored bellow points to the previous node in the transformation chain. Each node in
	// the chain has its own list of error transformations and list of reason transformations. When this chain is
	// traversed from the last node back to the original node (head of the chain), all error and reason transformations
	// lists are combined accordingly (check TransformableErrors trait). The head of the chain (original node) has no
	// ErrorNode, hence the Option bellow. Notice that the nodeTrafoStrat strategy (in TransformableErrors trait) has a
	// repetition, which allows for the full traversal of the transformation chain.
	NTransformations() rt.Option[ErrorNode]
	Plus(t ErrorTrafo) *Trafos
}

// ErrorTrafo_Plus: Notice that only the RHS node transformation is considered in this combination of ErrorTrafos. This
// is related with the order in which a chain of node transformations is traversed and the order in which nodes are
// combined. Please check the comments on method NTransformations for further details.
func ErrorTrafo_Plus(self, t ErrorTrafo) *Trafos {
 if sourceErrorTrafoMarked(self)||sourceErrorTrafoMarked(t){v,k:=sourceSelectedTrafoPlus(self,t);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ErrorTrafo plus"})};return v}
	n := self.NTransformations()
	if t.NTransformations().IsDefined() {
		n = t.NTransformations()
	}
	return NewTrafos(rt.Concat(self.ETransformations(), t.ETransformations()), rt.Concat(self.RTransformations(), t.RTransformations()), n)
}

// Info is a trait to have additional information for nodes.
type Info interface {
	Is_Info()
	// Comment is a list of comments.
	Comment() []string
	// IsCached: Whether the owner of this Info is cached and does not require further verification (but is still
	// needed in the AST).
	IsCached() bool
}

func Info_GetUniqueInfo[T Info](self Info) rt.Option[T] {
    // Only retained source annotation owners require the additional
    // concrete-owner invariant. Ordinary Info dispatch is unchanged.
    // Reject copied source owners before matching the requested class.
    switch x:=self.(type){
    case *AnnotationInfo:
        if x!=nil&&(x.sourceMap!=nil||x.sourceOwner!=nil){
            if _,_,_,known:=x.sourceMap1Entry();!known{panic(SourceAnnotationInfoUnavailable{Stage:"source AnnotationInfo getUniqueInfo owner"})}
        }
    case *ConsInfo:
        if x!=nil&&x.sourceAnnotationChainOwner!=nil&&x.sourceAnnotationChainOwner!=x{panic(SourceAnnotationInfoUnavailable{Stage:"source ConsInfo getUniqueInfo owner"})}
    }
	if t, ok := self.(T); ok {
		return rt.Some(t)
	}
	if c, ok := self.(*ConsInfo); ok {
		if t := Info_GetUniqueInfo[T](c.head); t.IsDefined() {
			return t // assumes we don't have more than one Info entry of the desired type (somewhere nested in the ConsInfo structure)
		}
		return Info_GetUniqueInfo[T](c.tail)
	}
	return rt.None[T]()
}

func Info_GetAllInfos[T Info](self Info) []T {
    // Same source owner check as getUniqueInfo, but actual source
    // getAllInfos concatenates every matching head then tail.
    switch x:=self.(type){
    case *AnnotationInfo:
        if x.HasScopedSourceMap1(){
            if _,_,_,known:=x.sourceMap1Entry();!known{panic(SourceAnnotationInfoUnavailable{Stage:"source AnnotationInfo getAllInfos owner"})}
        }
    case *ConsInfo:
        if x!=nil&&x.sourceAnnotationChainOwner!=nil&&x.sourceAnnotationChainOwner!=x{panic(SourceAnnotationInfoUnavailable{Stage:"source ConsInfo getAllInfos owner"})}
    }
	if t, ok := self.(T); ok {
		return []T{t}
	}
	if c, ok := self.(*ConsInfo); ok {
		return rt.Concat(Info_GetAllInfos[T](c.head), Info_GetAllInfos[T](c.tail))
	}
	return nil
}

func Info_RemoveUniqueInfo[T Info](self Info) Info {
    if HasScopedSourceAnnotationRoot(self){
        return sourceAnnotationRemoveUniqueInfo[T](self)
    }
	if c, ok := self.(*ConsInfo); ok {
		return MakeInfoPair.Apply(Info_RemoveUniqueInfo[T](c.head), Info_RemoveUniqueInfo[T](c.tail))
	}
	if _, ok := self.(T); ok {
		return NoInfo
	}
	return self
}

// plainInfo is shared by the Info classes with `comment = Nil` and `isCached = false`.
type plainInfo struct{ _ byte }

func (*plainInfo) Is_Info()          {}
func (*plainInfo) Comment() []string { return nil }
func (*plainInfo) IsCached() bool    { return false }

// NoInfoT is a default Info that is empty.
type NoInfoT struct{ plainInfo }

var NoInfo = &NoInfoT{}

func (*NoInfoT) ProductPrefix() string  { return "NoInfo" }
func (*NoInfoT) ProductElements() []any { return nil }

type SourcePNodeInfo struct {
	plainInfo
	sourcePNode PNode
    sourcePNodeOwner *SourcePNodeInfo
    sourcePNodeSnapshot PNode
}

func NewSourcePNodeInfo(sourcePNode PNode) *SourcePNodeInfo {
	return &SourcePNodeInfo{sourcePNode: sourcePNode}
}
func (x *SourcePNodeInfo) SourcePNode() PNode     { return x.sourcePNode }
func (*SourcePNodeInfo) ProductPrefix() string    { return "SourcePNodeInfo" }
func (x *SourcePNodeInfo) ProductElements() []any { return []any{x.sourcePNode} }

type AnnotationInfo struct {
	plainInfo
	values rt.Map[string, []string]
    sourceMap *sourceAnnotationMap1
    sourceOwner *AnnotationInfo
}

func NewAnnotationInfo(values rt.Map[string, []string]) *AnnotationInfo {
	return &AnnotationInfo{values: values}
}
func (x *AnnotationInfo) Values() rt.Map[string, []string] {
    if x.sourceMap!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source AnnotationInfo Map1 projection"})}
    return x.values
}
func (*AnnotationInfo) ProductPrefix() string              { return "AnnotationInfo" }
func (x *AnnotationInfo) ProductElements() []any {
    if x.sourceMap!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source AnnotationInfo Map1 product"})}
    return []any{x.values}
}

// SimpleInfo is a simple Info that contains a list of comments.
type SimpleInfo struct{ comment []string;sourceSimpleInfo *sourceSimpleInfoOwner }

func NewSimpleInfo(comment []string) *SimpleInfo { return &SimpleInfo{comment:comment} }
func (*SimpleInfo) Is_Info()                     {}
func (x *SimpleInfo) Comment() []string          { if x.sourceSimpleInfo!=nil{v,k:=sourceSimpleInfoComment(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source SimpleInfo comment"})};return v.Values()};return x.comment }
func (*SimpleInfo) IsCached() bool               { return false }
func (*SimpleInfo) ProductPrefix() string        { return "SimpleInfo" }
func (x *SimpleInfo) ProductElements() []any     { if x.sourceSimpleInfo!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source SimpleInfo native product held"})};return []any{x.comment} }

// AutoTriggeredT is an Info instance for labelling a quantifier as auto-triggered.
type AutoTriggeredT struct{ plainInfo }

var AutoTriggered = &AutoTriggeredT{}

func (*AutoTriggeredT) ProductPrefix() string  { return "AutoTriggered" }
func (*AutoTriggeredT) ProductElements() []any { return nil }

// WeightedQuantifier is an Info for specifying the weight of a quantifier in the SMT encoding.
type WeightedQuantifier struct {
	plainInfo
	weight int
}

func NewWeightedQuantifier(weight int) *WeightedQuantifier {
	return &WeightedQuantifier{weight: weight}
}
func (x *WeightedQuantifier) Weight() int            { return x.weight }
func (*WeightedQuantifier) ProductPrefix() string    { return "WeightedQuantifier" }
func (x *WeightedQuantifier) ProductElements() []any { return []any{x.weight} }

// CachedT is an Info instance for labelling a pre-verified AST node (e.g., via caching).
type CachedT struct{ _ byte }

var Cached = &CachedT{}

func (*CachedT) Is_Info()               {}
func (*CachedT) Comment() []string      { return nil }
func (*CachedT) IsCached() bool         { return true }
func (*CachedT) ProductPrefix() string  { return "Cached" }
func (*CachedT) ProductElements() []any { return nil }

// SynthesizedT is an Info instance for labelling a node as synthesized. A synthesized node is one that
// was not present in the original program that was passed to a Viper backend, such as nodes that
// originate from an AST transformation.
type SynthesizedT struct{ plainInfo }

var Synthesized = &SynthesizedT{}

func (*SynthesizedT) ProductPrefix() string  { return "Synthesized" }
func (*SynthesizedT) ProductElements() []any { return nil }

// FailureExpectedInfo is an Info instance for labelling an AST node which is expected to fail verification.
// This is used by Silicon to avoid stopping verification.
type FailureExpectedInfo interface {
	Info
	Is_FailureExpectedInfo()
}

type FailureExpectedInfoBase struct{ plainInfo }

func (*FailureExpectedInfoBase) Is_FailureExpectedInfo() {}

// ConsInfo is an Info instance for composing multiple Infos together.
type ConsInfo struct {
 sourcePluginPair *sourcePluginInfoPairOwner
	head, tail Info
	comment    []string
	isCached   bool
    sourceAnnotationChainOwner *ConsInfo
    sourceAnnotationComment *sourceCommentList
}

func NewConsInfo(head, tail Info) *ConsInfo {
	return &ConsInfo{head:head, tail:tail, comment:rt.Concat(head.Comment(), tail.Comment()), isCached:head.IsCached() || tail.IsCached()}
}
func (*ConsInfo) Is_Info()                 {}
func (x *ConsInfo) Head() Info             { return x.head }
func (x *ConsInfo) Tail() Info             { return x.tail }
func (x *ConsInfo) Comment() []string {
 if x.sourcePluginPair!=nil{if _,k:=sourcePluginInfoPairFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source plugin ConsInfo comment"})};return x.comment}
    if x.sourceAnnotationChainOwner!=nil{
        if x.sourceAnnotationChainOwner!=x||!sourceCommentListValid(x.sourceAnnotationComment){panic(SourceAnnotationInfoUnavailable{Stage:"source ConsInfo comment owner"})}
        // The native slice cannot carry an admitted nonempty List's
        // original node identity. Keep the empty projection only.
        if x.sourceAnnotationComment!=sourceCommentNil{panic(SourceAnnotationInfoUnavailable{Stage:"source ConsInfo nonempty comment projection"})}
    }
    return x.comment
}
func (x *ConsInfo) IsCached() bool         { if x.sourcePluginPair!=nil{if _,k:=sourcePluginInfoPairFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"source plugin ConsInfo cached"})}};return x.isCached }
func (*ConsInfo) ProductPrefix() string    { return "ConsInfo" }
func (x *ConsInfo) ProductElements() []any { return []any{x.head, x.tail} }

// MakeInfoPairT builds a ConsInfo instance out of two Infos, unless the latter is NoInfo (which can be dropped).
type MakeInfoPairT struct{ _ byte }

var MakeInfoPair = &MakeInfoPairT{}

func (*MakeInfoPairT) Apply(head, tail Info) Info {
 if sourcePluginInfoMarked(head)||sourcePluginInfoMarked(tail){panic(SourceAnnotationInfoUnavailable{Stage:"source plugin MakeInfoPair requires source formatter"})}
    if HasScopedSourceAnnotationRoot(head)||HasScopedSourceAnnotationRoot(tail){
        return sourceAnnotationMakePair(head,tail)
    }
	if rt.Equal(head, NoInfo) {
		return tail
	}
	if rt.Equal(tail, NoInfo) {
		return head
	}
	return NewConsInfo(head, tail)
}

// Infoed is a trait for nodes that have additional information.
type Infoed interface{ Info() Info }

// Positioned is a trait for nodes that have a position.
type Positioned interface{ Pos() Position }

// Typed is a trait for nodes that have a type.
type Typed interface {
	Typ() Type
	// for convenience when checking subtyping
	IsSubtype(other Type) bool
	IsSubtype2(other Typed) bool
}

func Typed_IsSubtype(self Typed, other Type) bool   { return self.Typ().IsSubtype(other) }
func Typed_IsSubtype2(self Typed, other Typed) bool { return self.Typ().IsSubtype(other.Typ()) }

// Declaration is a trait for nodes that are declarations, i.e. functions, methods, local variables etc.
type Declaration interface {
	Positioned
	Is_Declaration()
	Name() string
}

// Scope is a trait for nodes that define a scope.
type Scope interface {
	Is_Scope()
	ScopedDecls() []Declaration
	// TransitiveScopedDecls returns locals including those of nested scopes.
	TransitiveScopedDecls() []Declaration
}

// ScopeMixin holds the lazy val of Scope; classes mixing in Scope embed it next to their base.
type ScopeMixin struct{ transitiveScopedDecls rt.Lazy[[]Declaration];sourceTransitive SourceDomainSeq[Declaration] }
func(m *ScopeMixin)sourceScopeMixin()*ScopeMixin{return m}

func (*ScopeMixin) Is_Scope() {}

func Scope_TransitiveScopedDecls(self Scope, m *ScopeMixin) []Declaration {
 if m.sourceTransitive.known(){result,k:=sourceScopeTransitiveDecls(self,make(map[Node]bool));if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source Scope.transitiveScopedDecls"})};return result.values()}
	return m.transitiveScopedDecls.Get(func() []Declaration {
		return rt.Concat(self.ScopedDecls(), rt.Flatten(Node_ShallowCollect(self.(Node), func(n Node) ([]Declaration, bool) {
			if s, ok := n.(Scope); ok && !rt.Equal(s, self) {
				return s.TransitiveScopedDecls(), true
			}
			return nil, false
		})))
	})
}
