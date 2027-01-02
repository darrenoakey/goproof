// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/rewriter/RegexStrategy.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// Extension of the Strategy context. Encapsulates all the required information for the rewriting
//
// @param aList       List of all the ancestors
// @param c           context information
// @param transformer current transformer
// @param upContext   Function that describes how we update the context in case new context information comes in
// @param comb Function that evaluates which context to take in case a node is in two possible contexts at the same time (true = first param, false = second param)
// @tparam N Type of all AST nodes
// @tparam COLL Type of custom context
type RegexContext[N Rewritable, COLL any] struct {
	ContextABase[N]
	c         COLL
	upContext func(COLL, COLL) COLL
	comb      func(COLL, COLL) COLL
}

func NewRegexContext[N Rewritable, COLL any](aList []N, c COLL, transformer StrategyInterface[N], upContext func(COLL, COLL) COLL, comb func(COLL, COLL) COLL) *RegexContext[N, COLL] {
	x := &RegexContext[N, COLL]{c: c, upContext: upContext, comb: comb}
	x.InitSelf(x)
	x.InitContextA(aList, transformer)
	return x
}

func (x *RegexContext[N, COLL]) C() COLL                     { return x.c }
func (x *RegexContext[N, COLL]) Comb() func(COLL, COLL) COLL { return x.comb }

// Add an ancestor
func (x *RegexContext[N, COLL]) AddAncestor(n N) Context[N] {
	return NewRegexContext(rt.Append(x.ancestorList, n), x.c, x.transformer, x.upContext, x.comb)
}

// Replace the current node
func (x *RegexContext[N, COLL]) ReplaceNode(n N) Context[N] {
	return NewRegexContext(rt.Append(rt.DropRight(x.ancestorList, 1), n), x.c, x.transformer, x.upContext, x.comb)
}

// Update the context with new information
func (x *RegexContext[N, COLL]) Update2(con COLL) *RegexContext[N, COLL] {
	return NewRegexContext(x.ancestorList, x.upContext(x.c, con), x.transformer, x.upContext, x.comb)
}

// Compare the context in order decide which one to take
func (x *RegexContext[N, COLL]) Combinate(other *RegexContext[N, COLL]) *RegexContext[N, COLL] {
	return NewRegexContext(x.ancestorList, x.comb(x.c, other.c), x.transformer, x.upContext, x.comb)
}

// A class that misses some information in order to be a full RegexContext. Provides methods to create a complete one
// @param c Custom context
// @param upContext Function that describes how we update the context in case new context information comes in
// @param comb Function that evaluates which context to take in case a node is in two possible contexts at the same time (true = first param, false = second param)
// @tparam N Common supertype of every node in the tree
// @tparam COLL Type of custom context
type PartialContextR[N Rewritable, COLL any] struct {
	c         COLL
	upContext func(COLL, COLL) COLL
	comb      func(COLL, COLL) COLL
}

func NewPartialContextR[N Rewritable, COLL any](c COLL, upContext func(COLL, COLL) COLL, comb func(COLL, COLL) COLL) *PartialContextR[N, COLL] {
	return &PartialContextR[N, COLL]{c, upContext, comb}
}

func (*PartialContextR[N, COLL]) Is_PartialContext()                 {}
func (x *PartialContextR[N, COLL]) C() COLL                          { return x.c }
func (x *PartialContextR[N, COLL]) UpContext() func(COLL, COLL) COLL { return x.upContext }
func (x *PartialContextR[N, COLL]) Comb() func(COLL, COLL) COLL      { return x.comb }

// Complete the Partial context by providing the missing information for a RegexContext
// @param anc List of ancestors
// @param transformer current transformer
// @return complete RegexContext object
func (x *PartialContextR[N, COLL]) Get2(anc []N, transformer StrategyInterface[N]) *RegexContext[N, COLL] {
	return NewRegexContext(anc, x.c, transformer, x.upContext, x.comb)
}

// Provide the transformer for the real context
// @param transformer current transformer
// @return A complete Context object
func (x *PartialContextR[N, COLL]) Get(transformer StrategyInterface[N]) ContextA[N] {
	return NewRegexContext(nil, x.c, transformer, x.upContext, x.comb)
}

// A class that helps with providing dummy context in a rewriting function. Used to make SlimRegexStrategy compatible with RegexStrategy
// @param p Partial function that describes the rewriting
// @tparam N Common supertype of every node in the tree
type SimpleRegexContext[N Rewritable] struct{ p rt.PF[N, N] }

func NewSimpleRegexContext[N Rewritable](p rt.PF[N, N]) *SimpleRegexContext[N] {
	return &SimpleRegexContext[N]{p}
}

func (x *SimpleRegexContext[N]) P() rt.PF[N, N] { return x.p }
func (x *SimpleRegexContext[N]) IsDefinedAt(t rt.Tuple2[N, *RegexContext[N, any]]) bool {
	_, ok := x.p(t.F1)
	return ok
}
func (x *SimpleRegexContext[N]) Apply(t rt.Tuple2[N, *RegexContext[N, any]]) rt.Tuple2[N, *RegexContext[N, any]] {
	r, ok := x.p(t.F1)
	if !ok {
		panic(rt.NewMatchError(t.F1))
	}
	return rt.T2(r, t.F2)
}

// lift is this partial function in the form strategies take, evaluating p once.
func (x *SimpleRegexContext[N]) lift(t rt.Tuple2[N, *RegexContext[N, any]]) (rt.Tuple2[N, *RegexContext[N, any]], bool) {
	r, ok := x.p(t.F1)
	return rt.T2(r, t.F2), ok
}
func (*SimpleRegexContext[N]) ProductPrefix() string    { return "SimpleRegexContext" }
func (x *SimpleRegexContext[N]) ProductElements() []any { return []any{x.p} }

// A regex strategy that does not include context (convenience)
// @param a Matching regex converted into an automaton
// @param p Partial function used for rewriting
// @tparam N Common supertype of every node in the tree
type SlimRegexStrategy[N Rewritable] interface {
	RegexStrategy[N, any]
	Is_SlimRegexStrategy()
}

type SlimRegexStrategyBase[N Rewritable] struct{ RegexStrategyBase[N, any] }

// InitSlimRegexStrategy is the class body; InitSelf must have been called.
func (b *SlimRegexStrategyBase[N]) InitSlimRegexStrategy(a *TRegexAutomaton, p rt.PF[N, N]) {
	b.InitRegexStrategy(a, NewSimpleRegexContext(p).lift,
		NewPartialContextR[N](any(nil), func(x any, _ any) any { return x }, func(_ any, _ any) any { return true }))
}

func (*SlimRegexStrategyBase[N]) Is_SlimRegexStrategy() {}

type SlimRegexStrategyImpl[N Rewritable] struct{ SlimRegexStrategyBase[N] }

func NewSlimRegexStrategy[N Rewritable](a *TRegexAutomaton, p rt.PF[N, N]) SlimRegexStrategy[N] {
	x := &SlimRegexStrategyImpl[N]{}
	x.InitSelf(x)
	x.InitSlimRegexStrategy(a, p)
	return x
}

// A strategy that performs rewriting according to the Regex and Rewriting function specified
// @param a The automaton generated from the regular expression
// @param p PartialFunction that describes rewriting
// @param default The context we start with
// @tparam N Common supertype of every node in the tree
// @tparam COLL Type of custom context
type RegexStrategy[N Rewritable, COLL any] interface {
	Strategy[N, *RegexContext[N, COLL]]
	Is_RegexStrategy()
	regexRule() rt.PF[rt.Tuple2[N, *RegexContext[N, COLL]], rt.Tuple2[N, *RegexContext[N, COLL]]]
}

type RegexStrategyBase[N Rewritable, COLL any] struct {
	StrategyBase[N, *RegexContext[N, COLL]]
	a        *TRegexAutomaton
	p        rt.PF[rt.Tuple2[N, *RegexContext[N, COLL]], rt.Tuple2[N, *RegexContext[N, COLL]]]
	default_ *PartialContextR[N, COLL]
}

// InitRegexStrategy is the class body; InitSelf must have been called.
func (b *RegexStrategyBase[N, COLL]) InitRegexStrategy(a *TRegexAutomaton, p rt.PF[rt.Tuple2[N, *RegexContext[N, COLL]], rt.Tuple2[N, *RegexContext[N, COLL]]], default_ *PartialContextR[N, COLL]) {
	b.InitStrategy(p)
	b.a, b.p, b.default_ = a, p, default_
}

type RegexStrategyImpl[N Rewritable, COLL any] struct{ RegexStrategyBase[N, COLL] }

func NewRegexStrategy[N Rewritable, COLL any](a *TRegexAutomaton, p rt.PF[rt.Tuple2[N, *RegexContext[N, COLL]], rt.Tuple2[N, *RegexContext[N, COLL]]], default_ *PartialContextR[N, COLL]) RegexStrategy[N, COLL] {
	x := &RegexStrategyImpl[N, COLL]{}
	x.InitSelf(x)
	x.InitRegexStrategy(a, p, default_)
	return x
}

func (*RegexStrategyBase[N, COLL]) Is_RegexStrategy() {}
func (b *RegexStrategyBase[N, COLL]) regexRule() rt.PF[rt.Tuple2[N, *RegexContext[N, COLL]], rt.Tuple2[N, *RegexContext[N, COLL]]] {
	return b.p
}

// Custom data structure for keeping the node context pairs
type MatchSet[N Rewritable, COLL any] struct {
	map_ *rt.Buffer[rt.Tuple3[N, *RegexContext[N, COLL], int]]
}

func NewMatchSet[N Rewritable, COLL any]() *MatchSet[N, COLL] {
	return &MatchSet[N, COLL]{rt.NewBuffer[rt.Tuple3[N, *RegexContext[N, COLL], int]]()}
}

func (x *MatchSet[N, COLL]) Map() *rt.Buffer[rt.Tuple3[N, *RegexContext[N, COLL], int]] {
	return x.map_
}

// matching is map.zipWithIndex.filter(_._1._1 eq node).
func (x *MatchSet[N, COLL]) matching(node N) []rt.Tuple2[rt.Tuple3[N, *RegexContext[N, COLL], int], int] {
	return rt.Filter(rt.ZipWithIndex(x.map_.ToSeq()), func(e rt.Tuple2[rt.Tuple3[N, *RegexContext[N, COLL], int], int]) bool {
		return rt.Same(e.F1.F1, node)
	})
}

// Put a new tuple into the data structure. If an entry for the node already exists keep the tuple with bigger context according to the regex context
func (x *MatchSet[N, COLL]) Put(tuple rt.Tuple2[N, *RegexContext[N, COLL]]) {
	node := tuple.F1
	context := tuple.F2
	// Check if we have this node already in the list. NOTE: A node is different from an other node if the node itself differs Or one of the ancestors differs (sharing)
	matchingNodes := x.matching(node)
	if len(matchingNodes) == 0 {
		// We don't have it already. Insert it as first node seen (index 0)
		x.map_.Append(rt.T3(node, context, 0))
		return
	}
	exactlyMatchingNodes := rt.Filter(matchingNodes, func(elem rt.Tuple2[rt.Tuple3[N, *RegexContext[N, COLL], int], int]) bool {
		return x.CmpAncs(elem.F1.F2.AncestorList(), context.AncestorList())
	})
	switch len(exactlyMatchingNodes) {
	case 0:
		x.map_.Append(rt.T3(node, context, len(matchingNodes)))
	case 1:
		tup := exactlyMatchingNodes[0] // Got only 1 element
		better := rt.T3(node, tup.F1.F2.Combinate(context), tup.F1.F3)
		x.map_.Remove(tup.F2)
		x.map_.Append(better)
	default:
		panic(rt.NewAssertionError("Multiple entries for same node: " + rt.Str(node)))
	}
}

// Get the tuple that matches parameter node
func (x *MatchSet[N, COLL]) Get(node N, ancList []N) rt.Option[*RegexContext[N, COLL]] {
	// Get all matching nodes together with their index (only way to delete them later)
	candidates := x.matching(node)
	if len(candidates) == 0 {
		// No match found
		return rt.None[*RegexContext[N, COLL]]()
	}
	// Found a match. Make sure to get the minimum index (next in traversal order) and delete it such that the next index will be the minimum
	mini := candidates[0]
	for _, t := range candidates[1:] {
		if t.F1.F3 < mini.F1.F3 {
			mini = t
		}
	}
	x.map_.Remove(mini.F2)
	return rt.Some(mini.F1.F2)
}

// Compare two ancestor lists for equality
func (*MatchSet[N, COLL]) CmpAncs(s1 []N, s2 []N) bool {
	return rt.Forall(rt.Zip(s1, s2), func(nodes rt.Tuple2[N, N]) bool { return rt.Same(nodes.F1, nodes.F2) })
}

// Execute the rewriting specified by the regular expression
// @param node Root of the NST you want to rewrite
// @tparam T Type of the rewritten root
// @return rewritten root
func (b *RegexStrategyBase[N, COLL]) Execute(node N) N {
	type marked = rt.Tuple2[N, *RegexContext[N, COLL]]
	self := b.Self().(RegexStrategy[N, COLL])
	b.changed = false
	// Store found matches here
	matches := NewMatchSet[N, COLL]()

	// Recursively matches on the AST by iterating through the automaton
	var recurse func(n N, s *State, ctxt *RegexContext[N, COLL], marked_ []marked)
	recurse = func(n N, s *State, ctxt *RegexContext[N, COLL], marked_ []marked) {
		// Perform possible transition and obtain actions.
		// If no transition is possible (error state) states will be empty after this call and the recursion will stop
		states, action := s.PerformTransition(n)

		// Get all the children to recurse further
		children := rt.FoldLeft(n.Children(), nil, func(seq []any, child any) []any {
			if o, ok := child.(rt.AnyOption); ok {
				x, defined := o.AnyGet()
				if !defined {
					return seq
				}
				if _, ok := x.(Rewritable); !ok {
					panic(rt.NewMatchError(child))
				}
				return rt.Append(seq, x)
			}
			if xs, ok := rt.AsSeq(child); ok {
				return rt.Concat(seq, xs)
			}
			if r, ok := child.(Rewritable); ok {
				return rt.Append[any](seq, r)
			}
			return seq
		})

		// Actions may or may not change marked nodes, context or children
		newMarked := marked_
		newChildren := children
		newCtxt := ctxt.AddAncestor(n).(*RegexContext[N, COLL])

		// Apply actions
		for _, act := range action {
			switch act := act.(type) {
			case *MarkedForRewrite:
				newMarked = rt.Append(newMarked, rt.T2(n, newCtxt))
			case *ContextInfo:
				newCtxt = newCtxt.Update2(rt.As[COLL](act.C())) /* TODO: This cast is *not* guaranteed to succeed! */
			case *ChildSelectInfo:
				// Upstream filters newChildren here but discards the result, so nothing changes.
			default:
				panic(rt.NewMatchError(act))
			}
		}

		// If we reach an accepting state put it into matches
		if states.Exists((*State).IsAccepting) {
			for _, m := range newMarked {
				matches.Put(m)
			}
		}

		// Perform further recursion for each child and for each state that is not already accepting
		for _, child := range newChildren {
			child := rt.As[Rewritable](child) // upstream's lambda takes a Rewritable, so this fails even if no state is left
			for _, state := range states.Filter(func(s1 *State) bool { return !s1.IsAccepting() }).ToSeq() {
				recurse(rt.As[N](child), state, newCtxt, newMarked)
			}
		}
	}

	// Use the recurse function to find every sub patch that satisfied the regular expression and fill variable matches with all the nodes marked for rewriting

	// Efficiency: Only start if the first match matches
	startStates := b.a.Start().Effective()
	visitor := StrategyBuilder.Ancestor(func(x rt.Tuple2[N, ContextA[N]]) (rt.Tuple2[N, ContextA[N]], bool) {
		n, c := x.F1, x.F2
		startStates.Foreach(func(s *State) {
			// Start recursion if any of the start states is valid for recursion
			if s.IsValidInput(n) {
				recurse(n, s, b.default_.Get2(rt.DropRight(c.AncestorList(), 1), self), nil)
			}
		})
		return rt.T2(n, c), true
	}, Traverse.TopDown())

	visitor.Execute(node)
	result := RegexStrategy_ReplaceTopDown(self, node, matches, nil)
	b.changed = !rt.Equal(result, node)
	return result
}

// Replace the marked nodes with the transformed nodes
func RegexStrategy_ReplaceTopDown[A any, N Rewritable, COLL any](self RegexStrategy[N, COLL], node A, matches *MatchSet[N, COLL], ancList []A) A {
	return rt.As[A](regexStrategyReplaceTopDown(self, any(node), matches, rt.CastSeq[N](ancList)))
}

func regexStrategyReplaceTopDown[N Rewritable, COLL any](self RegexStrategy[N, COLL], node any, matches *MatchSet[N, COLL], ancList []N) any {
	if strategyNotRecursed[N](self, node) {
		return node
	}
	if _, isMap := node.(rt.AnyMap); isMap {
		return node // upstream maps over the key-value tuples, which none of its cases rewrite
	}
	replace := func(x any) any { return regexStrategyReplaceTopDown(self, x, matches, ancList) }
	if _, isOption := node.(rt.AnyOption); isOption {
		out, _ := rt.MapStructure(node, replace)
		return out
	}
	if n, ok := node.(N); ok {
		newAncList := rt.Append(ancList, n)

		// Find out if this node is going to be replaced
		newNode := n
		if elem, ok := matches.Get(n, newAncList).Unpack(); ok {
			// Produce our result node based on the rewriting function
			if r, defined := self.regexRule()(rt.T2(n, elem)); defined {
				newNode = r.F1
			}
		}

		if strategyNotRecursed[N](self, newNode) {
			return newNode
		}
		children := strategyRewriteChildren(self.RecursionFunc(), newNode, func(child any) any {
			return regexStrategyReplaceTopDown(self, child, matches, newAncList)
		})
		return newNode.WithChildren(children, rt.None[rt.Tuple2[Position, Position]](), false)
	}
	if out, ok := rt.MapIterable(node, replace); ok {
		return out
	}
	return node
}
