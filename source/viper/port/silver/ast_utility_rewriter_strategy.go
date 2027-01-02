// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/rewriter/Strategy.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// An enumeration that represents traversal modes:
// - TopDown: Perform transformation before visiting children
// - BottomUp: Perform transformation after visiting children
// - Innermost: Go TopDown but stop recursion after first rewrite
// - Outermost: Go BottomUp and only rewrite first match
type TraverseT struct {
	rt.Enumeration
	topDown, bottomUp, innermost, outermost *rt.EnumValue
}

var Traverse = newTraverseT()

func newTraverseT() *TraverseT {
	x := &TraverseT{}
	x.topDown = x.NewValue("TopDown")
	x.bottomUp = x.NewValue("BottomUp")
	x.innermost = x.NewValue("Innermost")
	x.outermost = x.NewValue("Outermost")
	return x
}

func (x *TraverseT) TopDown() *rt.EnumValue   { return x.topDown }
func (x *TraverseT) BottomUp() *rt.EnumValue  { return x.bottomUp }
func (x *TraverseT) Innermost() *rt.EnumValue { return x.innermost }
func (x *TraverseT) Outermost() *rt.EnumValue { return x.outermost }

// Trait that encapsulates information and functionality for all Strategy types
//
// @tparam N Type of the AST nodes
type StrategyInterface[N Rewritable] interface {
	Is_StrategyInterface()
	// Store every special node we don't want to recurse on
	// A hash set would be more efficient but then we get problems with circular dependencies (calculating hash never terminates)
	NoRecursion() *rt.Buffer[*NodeEq]
	Changed() bool
	SetChanged(v bool)
	// A flag that indicates whether the last AST transformed by this transformer was changed
	//
	// @return
	HasChanged() bool
	// Execute strategy on AST
	//
	// @param node root node of the AST
	// @tparam T type of the rewritten root
	// @return rewritten root
	Execute(node N) N
	// Append two strategies. `s` is executed after `this` has finished
	//
	// @param s strategy to combine with
	// @return combined strategy
	OrOr(s StrategyInterface[N]) *ConcatenatedStrategy[N]
	// This method can be overridden to control the creation of a new node by possibly adding
	// metadata to it.
	//
	// @param old Node before rewriting
	// @param now Node after rewriting
	// @param directlyRewritten Indicates if `now` was obtained from `old` by rewriting `old` itself,
	//                          or if `old` was merely duplicated because its children were
	//                          rewritten.
	// @return Updated node that will be built into the AST
	PreserveMetaData(old N, now N, directlyRewritten bool) N
}

// NodeEq compares the wrapped node by reference.
type NodeEq struct{ node Rewritable }

func NewNodeEq(node Rewritable) *NodeEq { return &NodeEq{node} }

func (x *NodeEq) Node() Rewritable { return x.node }
func (x *NodeEq) Equals(that any) bool {
	if req, ok := that.(*NodeEq); ok {
		return rt.Same(x.node, req.node)
	}
	return rt.Same(x.node, that)
}
func (*NodeEq) ProductPrefix() string    { return "NodeEq" }
func (x *NodeEq) ProductElements() []any { return []any{x.node} }

type StrategyInterfaceBase[N Rewritable] struct {
	rt.SelfHolder
	noRecursion rt.Buffer[*NodeEq]
	changed     bool
}

func (*StrategyInterfaceBase[N]) Is_StrategyInterface()              {}
func (b *StrategyInterfaceBase[N]) NoRecursion() *rt.Buffer[*NodeEq] { return &b.noRecursion }
func (b *StrategyInterfaceBase[N]) Changed() bool                    { return b.changed }
func (b *StrategyInterfaceBase[N]) SetChanged(v bool)                { b.changed = v }
func (b *StrategyInterfaceBase[N]) HasChanged() bool                 { return b.changed }
func (b *StrategyInterfaceBase[N]) OrOr(s StrategyInterface[N]) *ConcatenatedStrategy[N] {
	return NewConcatenatedStrategy[N](b.Self().(StrategyInterface[N]), s)
}
func (*StrategyInterfaceBase[N]) PreserveMetaData(old N, now N, directlyRewritten bool) N { return now }

// Shortcut to define nodes that should not be recursed on
//
// @param node node to prevent recursion on
// @tparam T type of the node
// @return return the node again (convenience)
func StrategyInterface_NoRec[T any, N Rewritable](self StrategyInterface[N], node Rewritable) T {
	self.NoRecursion().Append(NewNodeEq(node))
	return rt.As[T](node)
}

// Factory object for often used Strategy and Visitor settings
type StrategyBuilderT struct{ _ byte }

var StrategyBuilder = &StrategyBuilderT{}

// Create a strategy without context just node to node
//
// @param p Partial function that transforms the input node into the output node
// @param t Traverse direction
// @tparam N Common supertype of every node in the tree
// @return Strategy object ready to execute on a tree
func (*StrategyBuilderT) Slim[N Rewritable](p rt.PF[N, N], t *rt.EnumValue) Strategy[N, SimpleContext[N]] {
	return NewSlimStrategy(p).DefaultContext(NewNoContext[N]()).Traverse(t)
}

// Strategy that allows access to ancestors and siblings
//
// @param p Partial function that transforms input (node, context) into a new node
// @param t Traverse direction
// @tparam N Common supertype of every node in the tree
// @return Strategy object ready to execute on a tree
func (*StrategyBuilderT) Ancestor[N Rewritable](p rt.PF[rt.Tuple2[N, ContextA[N]], rt.Tuple2[N, ContextA[N]]], t *rt.EnumValue) Strategy[N, ContextA[N]] {
	return NewStrategy(p).DefaultContext(NewPartialContextA[N](nil)).Traverse(t)
}

// Strategy that allows access to ancestors, siblings and a custom defined context
//
// @param p          Partial function that transforms input (node, context) into a new node
// @param default    Default context value (in case no context is present)
// @param t          Traversal direction
// @tparam N Common supertype of every node in the tree
// @tparam C Type of the context
// @return Strategy object ready to execute on a tree
func (*StrategyBuilderT) Context[N Rewritable, C any](p rt.PF[rt.Tuple2[N, *ContextC[N, C]], rt.Tuple2[N, *ContextC[N, C]]], default_ C, t *rt.EnumValue) Strategy[N, *ContextC[N, C]] {
	return NewStrategy(p).DefaultContext(NewPartialContextC[N](default_, nil)).Traverse(t)
}

// Strategy that allows access to custom defined context (of parameter type C)
//
// @param p          Partial function that transforms input (node, context) into a new node
// @param default    Default context value (in case no context is present)
// @param t          Traversal direction
// @tparam N Common supertype of every node in the tree
// @tparam C Type of the context
// @return Strategy object ready to execute on a tree
func (*StrategyBuilderT) CustomContext[N Rewritable, C any](p rt.PF[rt.Tuple2[N, C], rt.Tuple2[N, C]], default_ C, t *rt.EnumValue) Strategy[N, *ContextCustom[N, C]] {
	return NewStrategy(strategyCustomContextRule(p)).DefaultContext(NewPartialContextCC[N](default_)).Traverse(t)
}

// strategyCustomContextRule lifts p to the wrapping context; ViperStrategy.CustomContext uses the same function.
func strategyCustomContextRule[N Rewritable, C any](p rt.PF[rt.Tuple2[N, C], rt.Tuple2[N, C]]) rt.PF[rt.Tuple2[N, *ContextCustom[N, C]], rt.Tuple2[N, *ContextCustom[N, C]]] {
	return func(x rt.Tuple2[N, *ContextCustom[N, C]]) (rt.Tuple2[N, *ContextCustom[N, C]], bool) {
		context := x.F2
		r, ok := p(rt.T2(x.F1, context.C()))
		if !ok {
			return x, false
		}
		return rt.T2(r.F1, context.UpdateContext(r.F2)), true
	}
}

// Strategy that allows both node and context to be rewritten.
//
// @param p          Partial function that transforms input (node, context) into a new (node, context)
// @param context    Initial context
// @param t          Traversal order
// @tparam N         Common supertype of every node in the tree
// @tparam C         Type of the context
// @return           Strategy object ready to execute on a tree
func (*StrategyBuilderT) RewriteNodeAndContext[N Rewritable, C any](p rt.PF[rt.Tuple2[N, C], rt.Tuple2[N, C]], context C, t *rt.EnumValue) Strategy[N, *ContextC[N, C]] {
	f := func(x rt.Tuple2[N, *ContextC[N, C]]) (rt.Tuple2[N, *ContextC[N, C]], bool) {
		context := x.F2
		// rewrite node and context
		r, ok := p(rt.T2(x.F1, context.C()))
		if !ok {
			return x, false
		}
		return rt.T2(r.F1, context.UpdateContext(r.F2)), true
	}
	return NewStrategy(f).DefaultContext(NewPartialContextC[N](context, nil)).Traverse(t)
}

// Visitor analogous to SlimStrategy just with no new node as return type
//
// @param f Function to execute on every node
// @tparam N Common supertype of every node in the tree
// @return Visitor object ready to use
func (*StrategyBuilderT) SlimVisitor[N Rewritable](f rt.PF[N, struct{}]) *StrategyVisitor[N, SimpleContext[N]] {
	return NewStrategyVisitor(func(x rt.Tuple2[N, SimpleContext[N]]) (struct{}, bool) {
		if r, ok := f(x.F1); ok {
			return r, true
		}
		// the upstream wrapper is defined everywhere and applies f unconditionally
		panic(rt.NewMatchError(x.F1))
	}).DefaultContext(NewNoContext[N]())
}

// Visitor analogous to AncestorStrategy just with no new node as return type
//
// @param f Function to execute on every node
// @tparam N Common supertype of every node in the tree
// @return Visitor object ready to use
func (*StrategyBuilderT) AncestorVisitor[N Rewritable](f rt.PF[rt.Tuple2[N, ContextA[N]], struct{}]) *StrategyVisitor[N, ContextA[N]] {
	return NewStrategyVisitor(f).DefaultContext(NewPartialContextA[N](nil))
}

// Visitor analogous to ContextStrategy just with no new node as return type
//
// @param f          Function to execute on every node
// @param default    Default context value (in case no context is present)
// @tparam N Common supertype of every node in the tree
// @tparam C Type of the context
// @return Visitor object ready to use
func (*StrategyBuilderT) ContextVisitor[N Rewritable, C any](f func(N, *ContextC[N, C]) *ContextC[N, C], default_ C) Strategy[N, *ContextC[N, C]] {
	p := func(x rt.Tuple2[N, *ContextC[N, C]]) (rt.Tuple2[N, *ContextC[N, C]], bool) {
		return rt.T2(x.F1, f(x.F1, x.F2)), true
	}
	return NewStrategy(p).DefaultContext(NewPartialContextC[N](default_, nil))
}

// A class that helps with providing dummy context in a rewriting function. Used to make SlimStrategy compatible with RegexStrategy
//
// @param p partial function from node to node
// @tparam N type of the AST nodes
type AddArtificialContext[N Rewritable] struct{ p rt.PF[N, N] }

func NewAddArtificialContext[N Rewritable](p rt.PF[N, N]) *AddArtificialContext[N] {
	return &AddArtificialContext[N]{p}
}

func (a *AddArtificialContext[N]) IsDefinedAt(x rt.Tuple2[N, SimpleContext[N]]) bool {
	_, ok := a.p(x.F1)
	return ok
}

func (a *AddArtificialContext[N]) Apply(x rt.Tuple2[N, SimpleContext[N]]) rt.Tuple2[N, SimpleContext[N]] {
	r, ok := a.p(x.F1)
	if !ok {
		panic(rt.NewMatchError(x.F1))
	}
	return rt.T2(r, x.F2)
}

// lift is this partial function in the form strategies take, evaluating p once.
func (a *AddArtificialContext[N]) lift(x rt.Tuple2[N, SimpleContext[N]]) (rt.Tuple2[N, SimpleContext[N]], bool) {
	r, ok := a.p(x.F1)
	return rt.T2(r, x.F2), ok
}

// Strategy that provides node to node replacement without depending on contexts
//
// @param p Partial function from node to node
// @tparam N Type of the
type SlimStrategy[N Rewritable] struct {
 sourceTerminationExtract *sourceTerminationExtractStrategyOwner
 sourceTerminationNested *sourceNestedSlim
	StrategyBase[N, SimpleContext[N]]
}

func NewSlimStrategy[N Rewritable](p rt.PF[N, N]) *SlimStrategy[N] {
	x := &SlimStrategy[N]{}
	x.InitSelf(x)
	x.InitStrategy(NewAddArtificialContext(p).lift)
	return x
}

// Generic Strategy class. Includes all the required functionality
type Strategy[N Rewritable, C Context[N]] interface {
	StrategyInterface[N]
	Is_Strategy()
	TraversionMode() *rt.EnumValue
	SetTraversionMode(t *rt.EnumValue)
	GetTraversionMode() *rt.EnumValue
	// Define the traversion mode
	//
	// @param t Traversion mode
	// @return Strategy itself (convenience)
	Traverse(t *rt.EnumValue) Strategy[N, C]
	RecursionFunc() rt.PF[N, []any]
	SetRecursionFunc(r rt.PF[N, []any])
	// Define the function that specifies the children we recurse on
	//
	// @param r Recursion function
	// @return Strategy itself (convenience)
	RecurseFunc(r rt.PF[N, []any]) Strategy[N, C]
	ShouldForceCopy() bool
	SetShouldForceCopy(v bool)
	ForceCopy(f bool) Strategy[N, C]
	DefaultContxt() rt.Option[C]
	SetDefaultContxt(c rt.Option[C])
	DefaultContext(pC PartialContext[N, C]) Strategy[N, C]
	GetRule() RuleT[N, C]
	SetRule(r RuleT[N, C])
	// Append rule of s to the rule of this. Rule of s will be executed directly after rule of this for every node
	//
	// @param s strategy for combining rules
	// @return strategy with combined rules
	Plus(s Strategy[N, C]) Strategy[N, C]
	// Conditionally append rule of s to the rule of this. Rule of s will be executed directly after rule of this for every node in case rule of this was applied
	//
	// @param s strategy for combining rules
	// @return strategy with combined rules
	Lt(s Strategy[N, C]) Strategy[N, C]
	// First part of the ternary operator in case rule this is applied. apply rule s too
	//
	// @param s strategy for combining rules
	// @return Partial ternary object
	Q(s Strategy[N, C]) *PartialTernary[N, C]
	// Lift this strategy to an iterative strategy
	//
	// @return iterative strategy
	Repeat() *RepeatedStrategy[N]
	SelectStrat(node N, contextUsed C) N
	ExecuteT(node N, ctxt PartialContext[N, C]) N
}

type StrategyBase[N Rewritable, C Context[N]] struct {
	StrategyInterfaceBase[N]
	// Defines the traversion mode
	traversionMode *rt.EnumValue
	// Custom recursion function
	recursionFunc   rt.PF[N, []any]
	shouldForceCopy bool
	defaultContxt   rt.Option[C]
	rule_           RuleT[N, C]
}

// InitStrategy is the class body; InitSelf must have been called.
func (b *StrategyBase[N, C]) InitStrategy(p rt.PF[rt.Tuple2[N, C], rt.Tuple2[N, C]]) {
	b.traversionMode = Traverse.TopDown()
	b.recursionFunc = rt.EmptyPF[N, []any]()
	b.rule_ = NewRule[N, C](p)
}

type StrategyImpl[N Rewritable, C Context[N]] struct{ StrategyBase[N, C] }

func NewStrategy[N Rewritable, C Context[N]](p rt.PF[rt.Tuple2[N, C], rt.Tuple2[N, C]]) Strategy[N, C] {
	x := &StrategyImpl[N, C]{}
	x.InitSelf(x)
	x.InitStrategy(p)
	return x
}

func (b *StrategyBase[N, C]) this() Strategy[N, C] { return b.Self().(Strategy[N, C]) }

func (*StrategyBase[N, C]) Is_Strategy()                        {}
func (b *StrategyBase[N, C]) TraversionMode() *rt.EnumValue     { return b.traversionMode }
func (b *StrategyBase[N, C]) SetTraversionMode(t *rt.EnumValue) { b.traversionMode = t }
func (b *StrategyBase[N, C]) GetTraversionMode() *rt.EnumValue  { return b.traversionMode }
func (b *StrategyBase[N, C]) Traverse(t *rt.EnumValue) Strategy[N, C] {
	b.traversionMode = t
	return b.this()
}
func (b *StrategyBase[N, C]) RecursionFunc() rt.PF[N, []any]     { return b.recursionFunc }
func (b *StrategyBase[N, C]) SetRecursionFunc(r rt.PF[N, []any]) { b.recursionFunc = r }
func (b *StrategyBase[N, C]) RecurseFunc(r rt.PF[N, []any]) Strategy[N, C] {
	b.recursionFunc = r
	return b.this()
}
func (b *StrategyBase[N, C]) ShouldForceCopy() bool     { return b.shouldForceCopy }
func (b *StrategyBase[N, C]) SetShouldForceCopy(v bool) { b.shouldForceCopy = v }
func (b *StrategyBase[N, C]) ForceCopy(f bool) Strategy[N, C] {
	b.shouldForceCopy = f
	return b.this()
}
func (b *StrategyBase[N, C]) DefaultContxt() rt.Option[C]     { return b.defaultContxt }
func (b *StrategyBase[N, C]) SetDefaultContxt(c rt.Option[C]) { b.defaultContxt = c }
func (b *StrategyBase[N, C]) DefaultContext(pC PartialContext[N, C]) Strategy[N, C] {
	b.defaultContxt = rt.Some(pC.Get(b.this()))
	return b.this()
}
func (b *StrategyBase[N, C]) GetRule() RuleT[N, C]  { return b.rule_ }
func (b *StrategyBase[N, C]) SetRule(r RuleT[N, C]) { b.rule_ = r }
func (b *StrategyBase[N, C]) Plus(s Strategy[N, C]) Strategy[N, C] {
	b.rule_ = NewAppend[N, C](b.rule_, s.GetRule())
	return b.this()
}
func (b *StrategyBase[N, C]) Lt(s Strategy[N, C]) Strategy[N, C] {
	b.rule_ = NewCondAppend[N, C](b.rule_, s.GetRule())
	return b.this()
}
func (b *StrategyBase[N, C]) Q(s Strategy[N, C]) *PartialTernary[N, C] {
	return NewPartialTernary[N, C](b.this(), s.GetRule())
}
func (b *StrategyBase[N, C]) Repeat() *RepeatedStrategy[N] {
	return NewRepeatedStrategy[N](b.this())
}

// Select the execution function based on the traversion mode
func (b *StrategyBase[N, C]) SelectStrat(node N, contextUsed C) N {
	b.changed = false
	var result N
	switch b.traversionMode {
	case Traverse.TopDown():
		result = Strategy_RewriteTopDown(b.this(), node, contextUsed)
	case Traverse.BottomUp():
		result = Strategy_RewriteBottomUp(b.this(), node, contextUsed)
	case Traverse.Innermost():
		result = Strategy_RewriteInnermost(b.this(), node, contextUsed)
	default:
		panic(rt.NewMatchError(b.traversionMode))
	}
	b.changed = !rt.Same(result, node)
	if b.changed {
		result.InitProperties()
	}
	return result
}

// Execute the Strategy
//
// @param node Root of the AST you want to rewrite
// @tparam T Type of the rewritten root
// @return rewritten AST
func (b *StrategyBase[N, C]) Execute(node N) N {
	rt.Assert(b.defaultContxt.IsDefined(), func() string { return "Default context not set!" })
	return b.this().SelectStrat(node, b.defaultContxt.Get())
}

// Same as simple execute. Allows to define the default context here
//
// @param node Root of the AST we want to rewrite
// @param ctxt Default context for execution
// @tparam T Type of the rewritten root
// @return rewritten AST
func Strategy_Execute2[T any, N Rewritable, C Context[N]](self Strategy[N, C], node N, ctxt PartialContext[N, C]) T {
	return rt.As[T](self.SelectStrat(node, ctxt.Get(self)))
}

func (b *StrategyBase[N, C]) ExecuteT(node N, ctxt PartialContext[N, C]) N {
	return Strategy_Execute2[N](b.this(), node, ctxt)
}

// strategyNotRecursed is noRecursion.contains(node).
func strategyNotRecursed[N Rewritable](self StrategyInterface[N], node any) bool {
	for _, n := range self.NoRecursion().ToSeq() {
		if n.Equals(node) {
			return true
		}
	}
	return false
}

// strategyAllowedToRecurse is recursionFunc.lift(n).fold[Any => Boolean](_ => true)(_.toSet).
func strategyAllowedToRecurse[N Rewritable](recursionFunc rt.PF[N, []any], n N) func(child any) bool {
	children, ok := recursionFunc(n)
	if !ok {
		return func(any) bool { return true }
	}
	set := rt.SetOf(children...)
	return set.Contains
}

// strategyRewriteChildren maps rewrite over the children the recursion function allows.
func strategyRewriteChildren[N Rewritable](recursionFunc rt.PF[N, []any], n N, rewrite func(child any) any) []any {
	allowedToRecurse := strategyAllowedToRecurse(recursionFunc, n)
	return rt.Map1(n.Children(), func(child any) any {
		if allowedToRecurse(child) {
			return rewrite(child)
		}
		return child
	})
}

func Strategy_RewriteTopDown[A any, N Rewritable, C Context[N]](self Strategy[N, C], node A, context C) A {
	return rt.As[A](strategyRewriteTopDown(self, any(node), context))
}

func strategyRewriteTopDown[N Rewritable, C Context[N]](self Strategy[N, C], node any, context C) any {
	if strategyNotRecursed[N](self, node) {
		return node
	}
	rewrite := func(x any) any { return strategyRewriteTopDown(self, x, context) }
	if out, ok := rt.MapStructure(node, rewrite); ok {
		return out
	}
	if node, ok := node.(N); ok {
		// Rewrite node and context
		n, c := self.GetRule().Execute(node, rt.As[C](context.AddAncestor(node)))
		if strategyNotRecursed[N](self, n) {
			return n
		}
		// Recurse on children
		children := strategyRewriteChildren(self.RecursionFunc(), n, func(child any) any {
			return strategyRewriteTopDown(self, child, c)
		})
		return n.WithChildren(children, rt.None[rt.Tuple2[Position, Position]](), self.ShouldForceCopy())
	}
	if out, ok := rt.MapIterable(node, rewrite); ok {
		return out
	}
	return node
}

func Strategy_RewriteBottomUp[A any, N Rewritable, C Context[N]](self Strategy[N, C], node A, context C) A {
	return rt.As[A](strategyRewriteBottomUp(self, any(node), context))
}

func strategyRewriteBottomUp[N Rewritable, C Context[N]](self Strategy[N, C], node any, context C) any {
	if strategyNotRecursed[N](self, node) {
		return node
	}
	rewrite := func(x any) any { return strategyRewriteBottomUp(self, x, context) }
	if out, ok := rt.MapStructure(node, rewrite); ok {
		return out
	}
	if node, ok := node.(N); ok {
		c := rt.As[C](context.AddAncestor(node))
		// Recurse on children
		children := strategyRewriteChildren(self.RecursionFunc(), node, func(child any) any {
			return strategyRewriteBottomUp(self, child, c)
		})
		n := rt.As[N](node.WithChildren(children, rt.None[rt.Tuple2[Position, Position]](), self.ShouldForceCopy()))
		// Rewrite node and context
		out, _ := self.GetRule().Execute(n, rt.As[C](c.ReplaceNode(n)))
		return out
	}
	if out, ok := rt.MapIterable(node, rewrite); ok {
		return out
	}
	return node
}

func Strategy_RewriteInnermost[A any, N Rewritable, C Context[N]](self Strategy[N, C], node A, context C) A {
	return rt.As[A](strategyRewriteInnermost(self, any(node), context))
}

func strategyRewriteInnermost[N Rewritable, C Context[N]](self Strategy[N, C], node any, context C) any {
	if strategyNotRecursed[N](self, node) {
		return node
	}
	rewrite := func(x any) any { return strategyRewriteInnermost(self, x, context) }
	if out, ok := rt.MapStructure(node, rewrite); ok {
		return out
	}
	if node, ok := node.(N); ok {
		// Rewrite node and context
		n, c := self.GetRule().Execute(node, rt.As[C](context.AddAncestor(node)))
		if !rt.Same(n, node) {
			return n
		}
		// Recurse on children
		children := strategyRewriteChildren(self.RecursionFunc(), n, func(child any) any {
			return strategyRewriteInnermost(self, child, c)
		})
		return n.WithChildren(children, rt.None[rt.Tuple2[Position, Position]](), self.ShouldForceCopy())
	}
	if out, ok := rt.MapIterable(node, rewrite); ok {
		return out
	}
	return node
}

// This class encapsulates strategies that are appended. The execute method executes them one after another and gives the resulting node of a transformation
// as an argument for the next node
//
// @param s1 strategy 1
// @param s2 strategy 2
type ConcatenatedStrategy[N Rewritable] struct {
	StrategyInterfaceBase[N]
	s2          StrategyInterface[N]
	strategies_ *rt.Buffer[StrategyInterface[N]]
}

func NewConcatenatedStrategy[N Rewritable](s1 StrategyInterface[N], s2 StrategyInterface[N]) *ConcatenatedStrategy[N] {
	x := &ConcatenatedStrategy[N]{s2: s2, strategies_: rt.NewBuffer[StrategyInterface[N]]()}
	x.InitSelf(x)
	x.strategies_.Append(s1)
	x.strategies_.Append(s2)
	return x
}

func (x *ConcatenatedStrategy[N]) S2() StrategyInterface[N] { return x.s2 }

func (x *ConcatenatedStrategy[N]) OrOr(s StrategyInterface[N]) *ConcatenatedStrategy[N] {
	x.strategies_.Append(s)
	return x
}

func (x *ConcatenatedStrategy[N]) OrOr2(s *ConcatenatedStrategy[N]) *ConcatenatedStrategy[N] {
	x.strategies_.Append(s.strategies_.ToSeq()...)
	return x
}

func (x *ConcatenatedStrategy[N]) Execute(node N) N {
	return rt.FoldLeft(x.strategies_.ToSeq(), node, func(n N, strat StrategyInterface[N]) N { return strat.Execute(n) })
}

// This class encapsulates strategies that should be iterative. The execute method allows for execution until fixed point or a fixed number of executions
//
// @param s The strategy to iterate
// @tparam N Type of the AST nodes
type RepeatedStrategy[N Rewritable] struct {
	StrategyInterfaceBase[N]
	s StrategyInterface[N]
}

func NewRepeatedStrategy[N Rewritable](s StrategyInterface[N]) *RepeatedStrategy[N] {
	x := &RepeatedStrategy[N]{s: s}
	x.InitSelf(x)
	return x
}

// Execute strategy until fixed point is reached
//
// @param node root node of the AST
// @tparam T type of the rewritten root
// @return rewritten root
func (x *RepeatedStrategy[N]) Execute(node N) N {
	result := x.s.Execute(node)
	j := 1
	for x.s.HasChanged() {
		result = x.s.Execute(result)
		j++
		rt.Assert(j < 10000, func() string { return "Infinite loop detected" })
	}
	return result
}

// Execute strategy a fixed number of times
//
// @param node root node of the AST
// @param i    number of iterations
// @tparam T Type of the result node
// @return rewritten root
func (x *RepeatedStrategy[N]) Execute2(node N, i int) N {
	if i <= 0 {
		return node
	}
	result := x.s.Execute(node)
	j := 1
	for x.s.HasChanged() && j < i {
		result = x.s.Execute(result)
		j++
	}
	return result
}

func (x *RepeatedStrategy[N]) HasChanged() bool { return x.s.HasChanged() }

// Base trait for all Strategy contexts
//
// @tparam N Common supertype of every node in the tree
type Context[N Rewritable] interface {
	Is_Context()
	Transformer() StrategyInterface[N]
	// Get access to the transformer object itself
	//
	// @return the current transformer
	GetTransformer() StrategyInterface[N]
	// Add an ancestor to the context
	AddAncestor(node N) Context[N]
	// Replace the current node with a new one
	ReplaceNode(node N) Context[N]
	// Update the context
	Update(node N) Context[N]
}

// Prevent recursion on special nodes
//
// @param node node to prevent recursion on
// @tparam T type of the node
// @return return the node again (convenience)
func Context_NoRec[T any, N Rewritable](self Context[N], node Rewritable) T {
	return StrategyInterface_NoRec[T](self.Transformer(), node)
}

// Encapsulates context information without ancestors or custom context
//
// @param transformer current transformer
// @tparam N Common supertype of every node in the tree
type SimpleContext[N Rewritable] interface {
	Context[N]
	Is_SimpleContext()
}

type SimpleContextBase[N Rewritable] struct {
	rt.SelfHolder
	transformer StrategyInterface[N]
}

type SimpleContextImpl[N Rewritable] struct{ SimpleContextBase[N] }

func NewSimpleContext[N Rewritable](transformer StrategyInterface[N]) SimpleContext[N] {
	x := &SimpleContextImpl[N]{SimpleContextBase[N]{transformer: transformer}}
	x.InitSelf(x)
	return x
}

func (*SimpleContextBase[N]) Is_Context()                            {}
func (*SimpleContextBase[N]) Is_SimpleContext()                      {}
func (b *SimpleContextBase[N]) Transformer() StrategyInterface[N]    { return b.transformer }
func (b *SimpleContextBase[N]) GetTransformer() StrategyInterface[N] { return b.transformer }
func (b *SimpleContextBase[N]) AddAncestor(node N) Context[N]        { return b.Self().(Context[N]) }
func (b *SimpleContextBase[N]) ReplaceNode(node N) Context[N]        { return b.Self().(Context[N]) }
func (b *SimpleContextBase[N]) Update(node N) Context[N]             { return b.Self().(Context[N]) }

// Encapsulates context information with ancestors but no custom context
//
// @param ancestorList List of ancestors
// @param transformer  current transformer
// @tparam N Common supertype of every node in the tree
type ContextA[N Rewritable] interface {
	Context[N]
	Is_ContextA()
	AncestorList() []N
	// Current node
	Node() N
	// The predecessor child of the parent that follows the node itself
	Previous() rt.Option[any]
	// All children of the parent of a node that precede the node itself
	Predecessors() []any
	// The successor child of the parent that follows the node itself
	Next() rt.Option[any]
	// All children of the parent of a node that follow the node itself
	Successors() []any
	// All children of the parent without the node itself
	Siblings() []any
	// All children of the parent. Sequence of nodes and options of nodes will be unfolded and the node itself is included in the list
	Family() []any
	// Parent of node.
	// Will result in a `java.util.NoSuchElementException` if no parent is available.
	Parent() N
	// Parent of node, if available.
	ParentOption() rt.Option[N]
}

type ContextABase[N Rewritable] struct {
	rt.SelfHolder
	ancestorList []N
	transformer  StrategyInterface[N]
	node         rt.Lazy[N]
	previous     rt.Lazy[rt.Option[any]]
	predecessors rt.Lazy[[]any]
	next         rt.Lazy[rt.Option[any]]
	successors   rt.Lazy[[]any]
	siblings     rt.Lazy[[]any]
	family       rt.Lazy[[]any]
	parent       rt.Lazy[N]
	parentOption rt.Lazy[rt.Option[N]]
}

// InitContextA is the class body; InitSelf must have been called.
func (b *ContextABase[N]) InitContextA(ancestorList []N, transformer StrategyInterface[N]) {
	b.ancestorList, b.transformer = ancestorList, transformer
}

type ContextAImpl[N Rewritable] struct{ ContextABase[N] }

func NewContextA[N Rewritable](ancestorList []N, transformer StrategyInterface[N]) ContextA[N] {
	x := &ContextAImpl[N]{}
	x.InitSelf(x)
	x.InitContextA(ancestorList, transformer)
	return x
}

func (*ContextABase[N]) Is_Context()                            {}
func (*ContextABase[N]) Is_ContextA()                           {}
func (b *ContextABase[N]) AncestorList() []N                    { return b.ancestorList }
func (b *ContextABase[N]) Transformer() StrategyInterface[N]    { return b.transformer }
func (b *ContextABase[N]) GetTransformer() StrategyInterface[N] { return b.transformer }

// Add an ancestor to the context
func (b *ContextABase[N]) AddAncestor(n N) Context[N] {
	return NewContextA(rt.Append(b.ancestorList, n), b.transformer)
}

// Replace the current node with a new one
func (b *ContextABase[N]) ReplaceNode(n N) Context[N] {
	return NewContextA(rt.Append(rt.DropRight(b.ancestorList, 1), n), b.transformer)
}

// Update the context
func (b *ContextABase[N]) Update(n N) Context[N] {
	return b.Self().(ContextA[N]).ReplaceNode(n)
}

func (b *ContextABase[N]) Node() N {
	return b.node.Get(func() N { return rt.Last(b.ancestorList) })
}
func (b *ContextABase[N]) Previous() rt.Option[any] {
	return b.previous.Get(func() rt.Option[any] { return rt.LastOption(b.Predecessors()) })
}
func (b *ContextABase[N]) Predecessors() []any {
	return b.predecessors.Get(func() []any {
		return rt.TakeWhile(b.Family(), func(x any) bool { return !b.isEqualNode(x) })
	})
}
func (b *ContextABase[N]) Next() rt.Option[any] {
	return b.next.Get(func() rt.Option[any] { return rt.HeadOption(b.Successors()) })
}
func (b *ContextABase[N]) Successors() []any {
	return b.successors.Get(func() []any {
		return rt.Drop(rt.DropWhile(b.Family(), func(x any) bool { return !b.isEqualNode(x) }), 1)
	})
}
func (b *ContextABase[N]) Siblings() []any {
	return b.siblings.Get(func() []any {
		return rt.FilterNot(b.Family(), b.isEqualNode)
	})
}
func (b *ContextABase[N]) Family() []any {
	return b.family.Get(func() []any {
		switch parent := any(b.Parent()).(type) {
		case *Seqn:
			return rt.Up[any](parent.Ss())
		case *FuncApp:
			return rt.Up[any](parent.Args())
		}
		return b.Parent().Children()
	})
}
func (b *ContextABase[N]) Parent() N {
	return b.parent.Get(func() N {
		rt.Assert(len(b.ancestorList) > 1, func() string { return "No parent information available in context" })
		return rt.Last(rt.DropRight(b.ancestorList, 1))
	})
}
func (b *ContextABase[N]) ParentOption() rt.Option[N] {
	return b.parentOption.Get(func() rt.Option[N] { return rt.LastOption(rt.DropRight(b.ancestorList, 1)) })
}

// Equality between nodes
func (b *ContextABase[N]) isEqualNode(elem any) bool { return rt.Same(elem, b.Node()) }

// Encapsulates context information with ancestors and custom context
//
// @param aList       List of ancestors
// @param c           custom context object
// @param transformer current transformer
// @tparam N      Common supertype of every node in the tree
// @tparam CUSTOM Type of custom context
type ContextC[N Rewritable, CUSTOM any] struct {
	ContextABase[N]
	c CUSTOM
}

func NewContextC[N Rewritable, CUSTOM any](aList []N, c CUSTOM, transformer StrategyInterface[N]) *ContextC[N, CUSTOM] {
	x := &ContextC[N, CUSTOM]{c: c}
	x.InitSelf(x)
	x.InitContextA(aList, transformer)
	return x
}

func (x *ContextC[N, CUSTOM]) C() CUSTOM { return x.c }

// Add an ancestor to the context
func (x *ContextC[N, CUSTOM]) AddAncestor(n N) Context[N] {
	return NewContextC(rt.Append(x.ancestorList, n), x.c, x.transformer)
}

// Replace the current node with a new one
func (x *ContextC[N, CUSTOM]) ReplaceNode(n N) Context[N] {
	return NewContextC(rt.Append(rt.DropRight(x.ancestorList, 1), n), x.c, x.transformer)
}

// Perform the custom update part of the update
func (x *ContextC[N, CUSTOM]) UpdateCustom(n N) *ContextC[N, CUSTOM] {
	return NewContextC(x.ancestorList, x.c, x.transformer)
}

// Update the context with node and custom context
func (x *ContextC[N, CUSTOM]) Update(n N) Context[N] {
	return x.ReplaceNode(n).(*ContextC[N, CUSTOM]).UpdateCustom(x.Node())
}

func (x *ContextC[N, CUSTOM]) UpdateContext(c CUSTOM) *ContextC[N, CUSTOM] {
	return NewContextC(x.ancestorList, c, x.transformer)
}

// Encapsulates context information with custom context and *no* ancestors
//
// @param c           custom context object
// @param transformer current transformer
// @tparam N      Common supertype of every node in the tree
// @tparam CUSTOM Type of custom context
type ContextCustom[N Rewritable, CUSTOM any] struct {
	SimpleContextBase[N]
	c CUSTOM
}

func NewContextCustom[N Rewritable, CUSTOM any](c CUSTOM, transformer StrategyInterface[N]) *ContextCustom[N, CUSTOM] {
	x := &ContextCustom[N, CUSTOM]{c: c}
	x.transformer = transformer
	x.InitSelf(x)
	return x
}

func (x *ContextCustom[N, CUSTOM]) C() CUSTOM { return x.c }

// Perform the custom update part of the update
func (x *ContextCustom[N, CUSTOM]) UpdateCustom(n N) *ContextCustom[N, CUSTOM] {
	return NewContextCustom(x.c, x.transformer)
}

// Update the context with node and custom context
func (x *ContextCustom[N, CUSTOM]) Update(n N) Context[N] { return x.UpdateCustom(n) }

func (x *ContextCustom[N, CUSTOM]) UpdateContext(c CUSTOM) *ContextCustom[N, CUSTOM] {
	return NewContextCustom(c, x.transformer)
}

// Context object that does not contain all information yet. Provides functions to lift the object into a full context
//
// @tparam N Common supertype of every node in the tree
// @tparam C Type of context
type PartialContext[N Rewritable, C Context[N]] interface {
	Is_PartialContext()
	// Provide the transformer for the real context
	//
	// @param transformer current transformer
	// @return A complete Context object
	Get(transformer StrategyInterface[N]) C
}

// Partial context for SimpleContext.
//
// @tparam N Common supertype of every node in the tree
type NoContext[N Rewritable] struct{ _ byte }

func NewNoContext[N Rewritable]() *NoContext[N] { return &NoContext[N]{} }

func (*NoContext[N]) Is_PartialContext() {}
// Provide the transformer for the real context
//
// @param transformer current transformer
// @return A complete SimpleContext object
func (*NoContext[N]) Get(transformer StrategyInterface[N]) SimpleContext[N] {
	return NewSimpleContext(transformer)
}

// Partial context for ContextA
//
// @param aList List of ancestors
// @tparam N Common supertype of every node in the tree
type PartialContextA[N Rewritable] struct{ aList []N }

func NewPartialContextA[N Rewritable](aList []N) *PartialContextA[N] {
	return &PartialContextA[N]{aList}
}

func (*PartialContextA[N]) Is_PartialContext() {}
func (x *PartialContextA[N]) AList() []N       { return x.aList }
// Provide the transformer for the real context
//
// @param transformer current transformer
// @return A complete ContextA object
func (x *PartialContextA[N]) Get(transformer StrategyInterface[N]) ContextA[N] {
	return NewContextA(x.aList, transformer)
}

// Partial context for ContextC
//
// @param custom    Custom context object
// @param aList     List of ancestors
// @tparam N      Common supertype of every node in the tree
// @tparam CUSTOM Type of custom context
type PartialContextC[N Rewritable, CUSTOM any] struct {
	custom CUSTOM
	aList  []N
}

func NewPartialContextC[N Rewritable, CUSTOM any](custom CUSTOM, aList []N) *PartialContextC[N, CUSTOM] {
	return &PartialContextC[N, CUSTOM]{custom, aList}
}

func (*PartialContextC[N, CUSTOM]) Is_PartialContext() {}
func (x *PartialContextC[N, CUSTOM]) Custom() CUSTOM   { return x.custom }
func (x *PartialContextC[N, CUSTOM]) AList() []N       { return x.aList }
// Provide information to complete ContextC object
//
// @param list        List of ancestors
// @param transformer Current transformer
// @return A complete ContextC object
func (x *PartialContextC[N, CUSTOM]) Get2(list []N, transformer StrategyInterface[N]) *ContextC[N, CUSTOM] {
	return NewContextC(list, x.custom, transformer)
}
// Provide the transformer for the real context
//
// @param transformer current transformer
// @return A complete ContextC object
func (x *PartialContextC[N, CUSTOM]) Get(transformer StrategyInterface[N]) *ContextC[N, CUSTOM] {
	return x.Get2(x.aList, transformer)
}

// Partial context for ContextCustom
//
// @param custom    Custom context object
// @tparam N      Common supertype of every node in the tree
// @tparam CUSTOM Type of custom context
type PartialContextCC[N Rewritable, CUSTOM any] struct{ custom CUSTOM }

func NewPartialContextCC[N Rewritable, CUSTOM any](custom CUSTOM) *PartialContextCC[N, CUSTOM] {
	return &PartialContextCC[N, CUSTOM]{custom}
}

func (*PartialContextCC[N, CUSTOM]) Is_PartialContext() {}
func (x *PartialContextCC[N, CUSTOM]) Custom() CUSTOM   { return x.custom }
// Provide the transformer for the real context
//
// @param transformer current transformer
// @return A complete ContextC object
func (x *PartialContextCC[N, CUSTOM]) Get(transformer StrategyInterface[N]) *ContextCustom[N, CUSTOM] {
	return NewContextCustom(x.custom, transformer)
}

// A visitor that executes a unit-result function on every node
//
// @param visitNode Partial function used for visiting every node
// @tparam N Type of the AST nodes
// @tparam C Type of context
type StrategyVisitor[N Rewritable, C Context[N]] struct {
 sourceTerminationTuple *sourceTerminationTupleVisitor
	StrategyInterfaceBase[N]
	visitNode     rt.PF[rt.Tuple2[N, C], struct{}]
	recursionFunc rt.PF[N, []any]
	defaultContxt rt.Option[C]
}

func NewStrategyVisitor[N Rewritable, C Context[N]](visitNode rt.PF[rt.Tuple2[N, C], struct{}]) *StrategyVisitor[N, C] {
	x := &StrategyVisitor[N, C]{visitNode: visitNode, recursionFunc: rt.EmptyPF[N, []any]()}
	x.InitSelf(x)
	return x
}

func (x *StrategyVisitor[N, C]) VisitNode() rt.PF[rt.Tuple2[N, C], struct{}] { return x.visitNode }
func (x *StrategyVisitor[N, C]) RecursionFunc() rt.PF[N, []any]              { return x.recursionFunc }

// Define the recursion function
//
// @param r recursion function
// @return Visitor
func (x *StrategyVisitor[N, C]) RecurseFunc(r rt.PF[N, []any]) *StrategyVisitor[N, C] {
 if x.sourceTerminationTuple!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Termination tuple visitor native API held"})}
	x.recursionFunc = r
	return x
}

func (x *StrategyVisitor[N, C]) DefaultContxt() rt.Option[C] { return x.defaultContxt }

// Define the default context
//
// @param pC Partial context (transformer will be filled in)
// @return visitor itself (convenience)
func (x *StrategyVisitor[N, C]) DefaultContext(pC PartialContext[N, C]) *StrategyVisitor[N, C] {
 if x.sourceTerminationTuple!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Termination tuple visitor native API held"})}
	x.defaultContxt = rt.Some(pC.Get(x))
	return x
}

// Execute the visitor on an object (execute to allow compatibility with other rewriting strategies)
//
// @param node root node of the AST
// @tparam T type of the rewritten root
// @return rewritten root
func (x *StrategyVisitor[N, C]) Execute(node N) N {
 if x.sourceTerminationTuple!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Termination tuple visitor native API held"})}
	rt.Assert(x.defaultContxt.IsDefined(), func() string { return "Default context not set!" })
	x.visitTopDown(node, x.defaultContxt.Get())
	return node
}

// Visit the AST  at the root node. Basically execute with no return value
//
// @param node root node of the AST
func (x *StrategyVisitor[N, C]) Visit(node N) { x.Execute(node) }

// Method used for visiting
func (x *StrategyVisitor[N, C]) visitTopDown(node any, context C) {
	if strategyNotRecursed[N](x, node) {
		return
	}
	if _, isMap := node.(rt.AnyMap); isMap {
		return // upstream visits the key-value tuples, which match none of its cases
	}
	if o, isOption := node.(rt.AnyOption); isOption {
		if value, ok := o.AnyGet(); ok {
			x.visitTopDown(value, context)
		}
		return
	}
	if node, ok := node.(N); ok {
		c := rt.As[C](context.AddAncestor(node))
		x.visitNode(rt.T2(node, c))
		allowedToRecurse := strategyAllowedToRecurse(x.recursionFunc, node)
		for _, child := range rt.Filter(node.Children(), allowedToRecurse) {
			x.visitTopDown(child, c)
		}
		return
	}
	if collection, ok := rt.AsIterable(node); ok {
		for _, elem := range collection {
			x.visitTopDown(elem, context)
		}
	}
}

// Query a Tree for useful information
//
// @param getInfo Extractor used to get information from a node
// @tparam N Type of the AST nodes
// @tparam B Result type of the Query
type Query[N Rewritable, B any] struct {
	getInfo       rt.PF[N, B]
	accumulator   func([]B) B
	nElement      rt.Option[B]
	recursionFunc rt.PF[N, []any]
}

func NewQuery[N Rewritable, B any](getInfo rt.PF[N, B]) *Query[N, B] {
	return &Query[N, B]{getInfo: getInfo, accumulator: rt.Head[B], recursionFunc: rt.EmptyPF[N, []any]()}
}

func (x *Query[N, B]) GetInfo() rt.PF[N, B]           { return x.getInfo }
func (x *Query[N, B]) Accumulator() func([]B) B       { return x.accumulator }
// Acces the accumulator function
//
// @return The accumulator function
func (x *Query[N, B]) GetAccumulator() func([]B) B    { return x.accumulator }
func (x *Query[N, B]) NElement() rt.Option[B]         { return x.nElement }
// Access the neutral element
//
// @return Neutral element
func (x *Query[N, B]) GetNeutralElement() rt.Option[B] { return x.nElement }
func (x *Query[N, B]) RecursionFunc() rt.PF[N, []any] { return x.recursionFunc }

// Define the accumulator that combines the results of all children together into one
//
// @param a Accumulator function
// @return Query itself (convenience)
func (x *Query[N, B]) Accumulate(a func([]B) B) *Query[N, B] {
	x.accumulator = a
	return x
}

// Define the default value for the query result (like the default value in fold)
//
// @param ne Neutral element
// @return Query itself (convenience)
func (x *Query[N, B]) NeutralElement(ne B) *Query[N, B] {
	x.nElement = rt.Some(ne)
	return x
}

func (x *Query[N, B]) RecurseFunc(r rt.PF[N, []any]) *Query[N, B] {
	x.recursionFunc = r
	return x
}

// Execute the Query
//
// @param node Root of the AST
// @return Query result
func (x *Query[N, B]) Execute(node any) B {
	if o, isOption := node.(rt.AnyOption); isOption {
		if value, ok := o.AnyGet(); ok {
			return x.Execute(value)
		}
		return x.accumulator(nil)
	}
	if n, ok := node.(N); ok {
		nodeQueryRes, defined := x.getInfo(n)
		if !defined {
			rt.Assert(x.nElement.IsDefined(), func() string {
				return "Node " + rt.Str(n) + "does not define a result. Either define it in query or specify neutral element"
			})
			nodeQueryRes = x.nElement.Get()
		}
		allowedToRecurse := strategyAllowedToRecurse(x.recursionFunc, n)
		childrenQueryRes := x.accumulator(rt.Map1(rt.Filter(n.Children(), allowedToRecurse), x.Execute))
		return x.accumulator([]B{nodeQueryRes, childrenQueryRes})
	}
	if collection, ok := rt.AsIterable(node); ok { // Map and the other collections
		results := rt.Map1(collection, x.Execute)
		if _, isSet := node.(rt.AnySet); isSet {
			results = rt.Distinct(results) // mapping a Set yields a Set
		}
		return x.accumulator(results)
	}
	return x.accumulator(nil)
}

// A trait that is used for providing an interface for rules and rule combinators
type RuleT[N Rewritable, C Context[N]] interface {
	Is_RuleT()
	Domain(node N, context C) bool
	Execute(node N, context C) (N, C)
}

// Rule lifts a partial function to a rule that is used in Strategy
//
// @param r The partial function
type Rule[N Rewritable, C Context[N]] struct {
	r rt.PF[rt.Tuple2[N, C], rt.Tuple2[N, C]]
}

func NewRule[N Rewritable, C Context[N]](r rt.PF[rt.Tuple2[N, C], rt.Tuple2[N, C]]) *Rule[N, C] {
	return &Rule[N, C]{r}
}

func (*Rule[N, C]) Is_RuleT()                                   {}
func (x *Rule[N, C]) R() rt.PF[rt.Tuple2[N, C], rt.Tuple2[N, C]] { return x.r }
func (x *Rule[N, C]) Domain(node N, context C) bool {
	_, ok := x.r(rt.T2(node, context))
	return ok
}
func (x *Rule[N, C]) Execute(node N, context C) (N, C) {
	if res, ok := x.r(rt.T2(node, context)); ok {
		return res.F1, rt.As[C](res.F2.ReplaceNode(res.F1))
	}
	return node, context
}
func (*Rule[N, C]) ProductPrefix() string    { return "Rule" }
func (x *Rule[N, C]) ProductElements() []any { return []any{x.r} }

// Class Append takes two rules and executes them one after another
//
// @param r1 First rule
// @param r2 Second rule
type Append[N Rewritable, C Context[N]] struct{ r1, r2 RuleT[N, C] }

func NewAppend[N Rewritable, C Context[N]](r1 RuleT[N, C], r2 RuleT[N, C]) *Append[N, C] {
	return &Append[N, C]{r1, r2}
}

func (*Append[N, C]) Is_RuleT()         {}
func (x *Append[N, C]) R1() RuleT[N, C] { return x.r1 }
func (x *Append[N, C]) R2() RuleT[N, C] { return x.r2 }
func (x *Append[N, C]) Domain(node N, context C) bool {
	return x.r1.Domain(node, context) || x.r2.Domain(node, context)
}
func (x *Append[N, C]) Execute(node N, context C) (N, C) {
	n, c := x.r1.Execute(node, context)
	return x.r2.Execute(n, c)
}
func (*Append[N, C]) ProductPrefix() string    { return "Append" }
func (x *Append[N, C]) ProductElements() []any { return []any{x.r1, x.r2} }

// CondAppend takes two rules as parameter. If r1 is defined on a node it will execute both otherwise nothing
//
// @param r1 First rule
// @param r2 Second rule
type CondAppend[N Rewritable, C Context[N]] struct{ r1, r2 RuleT[N, C] }

func NewCondAppend[N Rewritable, C Context[N]](r1 RuleT[N, C], r2 RuleT[N, C]) *CondAppend[N, C] {
	return &CondAppend[N, C]{r1, r2}
}

func (*CondAppend[N, C]) Is_RuleT()                       {}
func (x *CondAppend[N, C]) R1() RuleT[N, C]               { return x.r1 }
func (x *CondAppend[N, C]) R2() RuleT[N, C]               { return x.r2 }
func (x *CondAppend[N, C]) Domain(node N, context C) bool { return x.r1.Domain(node, context) }
func (x *CondAppend[N, C]) Execute(node N, context C) (N, C) {
	if x.r1.Domain(node, context) {
		n, c := x.r1.Execute(node, context)
		return x.r2.Execute(n, c)
	}
	return node, context
}
func (*CondAppend[N, C]) ProductPrefix() string    { return "CondAppend" }
func (x *CondAppend[N, C]) ProductElements() []any { return []any{x.r1, x.r2} }

// Ternary takes three rules as parameter. If r1 is defined on a node it will execute r1 and r2 otherwise r3
//
// @param r1 Rule for condition
// @param r2 Rule in case defined
// @param r3 Rule in case not defined
type Ternary[N Rewritable, C Context[N]] struct{ r1, r2, r3 RuleT[N, C] }

func NewTernary[N Rewritable, C Context[N]](r1 RuleT[N, C], r2 RuleT[N, C], r3 RuleT[N, C]) *Ternary[N, C] {
	return &Ternary[N, C]{r1, r2, r3}
}

func (*Ternary[N, C]) Is_RuleT()         {}
func (x *Ternary[N, C]) R1() RuleT[N, C] { return x.r1 }
func (x *Ternary[N, C]) R2() RuleT[N, C] { return x.r2 }
func (x *Ternary[N, C]) R3() RuleT[N, C] { return x.r3 }
func (x *Ternary[N, C]) Domain(node N, context C) bool {
	if x.r1.Domain(node, context) {
		return x.r2.Domain(node, context)
	}
	return x.r3.Domain(node, context)
}
func (x *Ternary[N, C]) Execute(node N, context C) (N, C) {
	n, c := x.r1.Execute(node, context)
	if x.r1.Domain(node, context) {
		return x.r2.Execute(n, c)
	}
	return x.r3.Execute(n, c)
}
func (*Ternary[N, C]) ProductPrefix() string    { return "Ternary" }
func (x *Ternary[N, C]) ProductElements() []any { return []any{x.r1, x.r2, x.r3} }

// Helper class to allow the construction of the ternary construct. We already specified S1 and S2 from: S1 ? S2 : S3 and need S3
//
// @param s  the base strategy S1
// @param r2 rule of strategy S2
// @tparam N type of all AST nodes
// @tparam C type of context
type PartialTernary[N Rewritable, C Context[N]] struct {
	s  Strategy[N, C]
	r2 RuleT[N, C]
}

func NewPartialTernary[N Rewritable, C Context[N]](s Strategy[N, C], r2 RuleT[N, C]) *PartialTernary[N, C] {
	return &PartialTernary[N, C]{s, r2}
}

func (x *PartialTernary[N, C]) S() Strategy[N, C] { return x.s }
func (x *PartialTernary[N, C]) R2() RuleT[N, C]   { return x.r2 }
func (x *PartialTernary[N, C]) Or(s2 Strategy[N, C]) Strategy[N, C] {
	x.s.SetRule(NewTernary[N, C](x.s.GetRule(), x.r2, s2.GetRule()))
	return x.s
}
func (*PartialTernary[N, C]) ProductPrefix() string    { return "PartialTernary" }
func (x *PartialTernary[N, C]) ProductElements() []any { return []any{x.s, x.r2} }
