// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/rewriter/TRegex.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// Base trait of the matching AST. Contains functions used for the DSL and creates the Regex Syntax Tree.
type Match interface {
	Is_Match()
	// Create a finite automaton out of this matcher
	//
	// @return The generated automaton
	CreateAutomaton() *TRegexAutomaton
	// Appends one match to the other
	// @param m match
	// @return combined match
	Gt(m Match) *Nested
	// Disjunction of two matches
	// @param m match
	// @return combined match
	Or(m Match) *OrMatch
	// 0 or 1 occurences of the match
	// @return enhanced match
	Q() *Questionmark
	// O or more occurences of the match (directly after each other)
	// @return enhanced match
	Times() *Star
	// 1 or more occurences of the match (directly after each other)
	// @return combined match
	Plus() *Nested
	// Match occurs arbitrarily deep down a tree
	// @param m match
	// @return combined match
	GtGt(m Match) *Nested
	// 0 or more occurences of the match (not necessarily directly after each other)
	// @return combined match
	TimesTimes() *Star
}

type MatchBase struct{ rt.SelfHolder }

func (b *MatchBase) match() Match { return b.Self().(Match) }

func (*MatchBase) Is_Match()              {}
func (b *MatchBase) Gt(m Match) *Nested   { return NewNested(b.match(), m) }
func (b *MatchBase) Or(m Match) *OrMatch  { return NewOrMatch(b.match(), m) }
func (b *MatchBase) Q() *Questionmark     { return NewQuestionmark(b.match()) }
func (b *MatchBase) Times() *Star         { return NewStar(b.match()) }
func (b *MatchBase) Plus() *Nested        { return b.match().Gt(b.match().Times()) }
func (b *MatchBase) GtGt(m Match) *Nested { return b.match().Gt(N.Wildcard().Times()).Gt(m) }
func (b *MatchBase) TimesTimes() *Star    { return b.match().Times().Gt(N.Wildcard().Times()).Times() }

// AnyNMatch is the existential type NMatch[_].
type AnyNMatch interface {
	Match
	Is_NMatch()
	Rewrite() bool
	// Method that checks if parameter node is a match
	// @param node node to match
	// @return true if node matches, false otherwise
	Holds(node Rewritable) bool
	// Provide information about the actions that occur if node n matches on this matcher
	// @param n node used for traversal
	// @return list of traversal infos
	GetTransitionInfo(n Rewritable) []TransitionInfo
}

// Class for all kinds of node matches
// @param pred Predicate that needs to hold in order to match
// @param rewrite Flag to indicate if we want to rewrite this node
// @tparam N type of all AST nodes
type NMatch[N Rewritable] interface {
	AnyNMatch
	Pred() func(N) bool
}

type NMatchBase[N Rewritable] struct {
	MatchBase
	pred    func(N) bool
	rewrite bool
}

type NMatchImpl[N Rewritable] struct{ NMatchBase[N] }

func NewNMatch[N Rewritable](pred func(N) bool, rewrite bool) NMatch[N] {
	x := &NMatchImpl[N]{NMatchBase[N]{pred: pred, rewrite: rewrite}}
	x.InitSelf(x)
	return x
}

func (*NMatchBase[N]) Is_NMatch()           {}
func (b *NMatchBase[N]) Pred() func(N) bool { return b.pred }
func (b *NMatchBase[N]) Rewrite() bool      { return b.rewrite }

// Checks if node n (of type T) is a valid subtype of generic parameter N
func NMatch_Matches[T any, N Rewritable](self NMatch[N], n T) bool {
	_, ok := any(n).(N) // upstream compares the reflected runtime type with typeOf[N]
	return ok
}

func (b *NMatchBase[N]) Holds(node Rewritable) bool {
	if NMatch_Matches(b.Self().(NMatch[N]), node) {
		return b.pred(rt.As[N](node))
	}
	return false
}

// Create a finite automaton out of this matcher
// @return The generated automaton
func (b *NMatchBase[N]) CreateAutomaton() *TRegexAutomaton {
	start := NewState(rt.None[*MTransition](), nil)
	end := NewState(rt.None[*MTransition](), nil)
	start.SetMTrans(end, b.Self().(AnyNMatch))
	return NewTRegexAutomaton(start, end)
}

func (b *NMatchBase[N]) GetTransitionInfo(n Rewritable) []TransitionInfo {
	if b.rewrite {
		return []TransitionInfo{NewMarkedForRewrite()}
	}
	return nil
}

// A match that provides context for the rewriter
// @param c Extracts context from the node
// @param predi Predicate that needs to hold in order to match
// @param rewrite Flag to indicate if we want to rewrite this node
// @tparam N type of all AST nodes
type ContextNMatch[N Rewritable] struct {
	NMatchBase[N]
	c func(N) any
}

func NewContextNMatch[N Rewritable](c func(N) any, predi func(N) bool, rewrite bool) *ContextNMatch[N] {
	x := &ContextNMatch[N]{NMatchBase: NMatchBase[N]{pred: predi, rewrite: rewrite}, c: c}
	x.InitSelf(x)
	return x
}

// Provide information about the actions that occur if node n matches on this matcher
func (x *ContextNMatch[N]) GetTransitionInfo(n Rewritable) []TransitionInfo {
	return rt.Prepend[TransitionInfo](NewContextInfo(x.c(rt.As[N](n))), x.NMatchBase.GetTransitionInfo(n))
}

// A match that allows to express recursion control by limiting the recursion on certain children
// @param ch Extracts children from the node
// @param predi Predicate that needs to hold in order to match
// @param rewrite Flag to indicate if we want to rewrite this node
// @tparam N type of all AST nodes
type ChildSelectNMatch[N Rewritable] struct {
	NMatchBase[N]
	ch func(N) Rewritable
}

func NewChildSelectNMatch[N Rewritable](ch func(N) Rewritable, predi func(N) bool, rewrite bool) *ChildSelectNMatch[N] {
	x := &ChildSelectNMatch[N]{NMatchBase: NMatchBase[N]{pred: predi, rewrite: rewrite}, ch: ch}
	x.InitSelf(x)
	return x
}

// Provide information about the actions that occur if node n matches on this matcher
func (x *ChildSelectNMatch[N]) GetTransitionInfo(n Rewritable) []TransitionInfo {
	return rt.Prepend[TransitionInfo](NewChildSelectInfo(x.ch(rt.As[N](n))), x.NMatchBase.GetTransitionInfo(n))
}

// Upper bound for all matches that take two matches and combine them to one
// @param m1 match 1
// @param m2 match 2
type CombinatorMatch interface {
	Match
	Is_CombinatorMatch()
	M1() Match
	M2() Match
}

type CombinatorMatchBase struct {
	MatchBase
	m1, m2 Match
}

func (*CombinatorMatchBase) Is_CombinatorMatch() {}
func (b *CombinatorMatchBase) M1() Match         { return b.m1 }
func (b *CombinatorMatchBase) M2() Match         { return b.m2 }

// Either match 1 or match 2 need to hold in order to match
// @param m1 match1
// @param m2 match2
type OrMatch struct{ CombinatorMatchBase }

func NewOrMatch(m1 Match, m2 Match) *OrMatch {
	x := &OrMatch{CombinatorMatchBase{m1: m1, m2: m2}}
	x.InitSelf(x)
	return x
}

// Create a finite automaton out of this matcher
// @return The generated automaton
func (x *OrMatch) CreateAutomaton() *TRegexAutomaton {
	a1 := x.m1.CreateAutomaton()
	a2 := x.m2.CreateAutomaton()

	start := NewState(rt.None[*MTransition](), nil)
	end := NewState(rt.None[*MTransition](), nil)

	start.AddETrans(a1.Start())
	start.AddETrans(a2.Start())

	a1.End().AddETrans(end)
	a2.End().AddETrans(end)

	return NewTRegexAutomaton(start, end)
}

// Either match 1 needs to hold directly before match 2 in order to match
// @param m1 match 1
// @param m2 match 2
type Nested struct{ CombinatorMatchBase }

func NewNested(m1 Match, m2 Match) *Nested {
	x := &Nested{CombinatorMatchBase{m1: m1, m2: m2}}
	x.InitSelf(x)
	return x
}

// Create a finite automaton out of this matcher
// @return The generated automaton
func (x *Nested) CreateAutomaton() *TRegexAutomaton {
	a1 := x.m1.CreateAutomaton()
	a2 := x.m2.CreateAutomaton()

	a1.End().AddETrans(a2.Start())

	return NewTRegexAutomaton(a1.Start(), a2.End())
}

// m has to match 0 or more times in order to match
// @param m match
type Star struct {
	MatchBase
	m Match
}

func NewStar(m Match) *Star {
	x := &Star{m: m}
	x.InitSelf(x)
	return x
}

// Create a finite automaton out of this matcher
// @return The generated automaton
func (x *Star) CreateAutomaton() *TRegexAutomaton {
	a := x.m.CreateAutomaton()
	out := NewState(rt.None[*MTransition](), nil)

	a.Start().AddETrans(out)
	a.End().AddETrans(a.Start())

	return NewTRegexAutomaton(a.Start(), out)
}

// m has to match 0 or 1 time in order to match
// @param m match
type Questionmark struct {
	MatchBase
	m Match
}

func NewQuestionmark(m Match) *Questionmark {
	x := &Questionmark{m: m}
	x.InitSelf(x)
	return x
}

// Create a finite automaton out of this matcher
// @return The generated automaton
func (x *Questionmark) CreateAutomaton() *TRegexAutomaton {
	a := x.m.CreateAutomaton()
	start := a.Start()
	end := a.End()

	start.AddETrans(end)

	return a
}

// Helps in building a complete Regular expression strategy by allowing it to be filled incrementally with: 1. Regular expression 2. Rewriting function
// @param accumulator Describes how we put the contexts together into one object
// @param combinator Imposes an ordering on the contexts => in case a node matches in two ways on two different contexts the bigger one is taken (true = first param, false = second param)
// @param default The default context we start with
// @tparam N Type of the AST
// @tparam COLL Type of the context
type TreeRegexBuilder[N Rewritable, COLL any] interface {
	Is_TreeRegexBuilder()
	Accumulator() func(COLL, COLL) COLL
	Combinator() func(COLL, COLL) COLL
	Default() COLL
	// Generates a TreeRegexBuilderWithMatch by adding the matching part to the mix
	// @param m Regular expression
	// @return TregexBuilderWithMatch that contains regex `f`
	AndGt(m Match) TreeRegexBuilderWithMatch[N, COLL]
}

type TreeRegexBuilderBase[N Rewritable, COLL any] struct {
	rt.SelfHolder
	accumulator func(COLL, COLL) COLL
	combinator  func(COLL, COLL) COLL
	default_    COLL
}

type TreeRegexBuilderImpl[N Rewritable, COLL any] struct{ TreeRegexBuilderBase[N, COLL] }

func NewTreeRegexBuilder[N Rewritable, COLL any](accumulator func(COLL, COLL) COLL, combinator func(COLL, COLL) COLL, default_ COLL) TreeRegexBuilder[N, COLL] {
	x := &TreeRegexBuilderImpl[N, COLL]{TreeRegexBuilderBase[N, COLL]{accumulator: accumulator, combinator: combinator, default_: default_}}
	x.InitSelf(x)
	return x
}

func (*TreeRegexBuilderBase[N, COLL]) Is_TreeRegexBuilder()                 {}
func (b *TreeRegexBuilderBase[N, COLL]) Accumulator() func(COLL, COLL) COLL { return b.accumulator }
func (b *TreeRegexBuilderBase[N, COLL]) Combinator() func(COLL, COLL) COLL  { return b.combinator }
func (b *TreeRegexBuilderBase[N, COLL]) Default() COLL                      { return b.default_ }
func (b *TreeRegexBuilderBase[N, COLL]) AndGt(m Match) TreeRegexBuilderWithMatch[N, COLL] {
	return NewTreeRegexBuilderWithMatch(b.Self().(TreeRegexBuilder[N, COLL]), m)
}

// Encapsulates the information of TreeRegexBuilder + matching information. Used to generate the regex strategy
// @param tbuilder Tree regex builder
// @param regex Regular expression used for matching
// @tparam N Type of the AST
// @tparam COLL Type of the context
type TreeRegexBuilderWithMatch[N Rewritable, COLL any] interface {
	Is_TreeRegexBuilderWithMatch()
	// Generate the regex strategy by adding the rewriting function into the mix
	// @param p partial function used for rewriting
	// @return complete RegexStrategy
	OrMinusGt(p rt.PF[rt.Tuple2[N, *RegexContext[N, COLL]], rt.Tuple2[N, *RegexContext[N, COLL]]]) RegexStrategy[N, COLL]
}

type TreeRegexBuilderWithMatchBase[N Rewritable, COLL any] struct {
	tbuilder TreeRegexBuilder[N, COLL]
	regex    Match
}

type TreeRegexBuilderWithMatchImpl[N Rewritable, COLL any] struct {
	TreeRegexBuilderWithMatchBase[N, COLL]
}

func NewTreeRegexBuilderWithMatch[N Rewritable, COLL any](tbuilder TreeRegexBuilder[N, COLL], regex Match) TreeRegexBuilderWithMatch[N, COLL] {
	return &TreeRegexBuilderWithMatchImpl[N, COLL]{TreeRegexBuilderWithMatchBase[N, COLL]{tbuilder, regex}}
}

func (*TreeRegexBuilderWithMatchBase[N, COLL]) Is_TreeRegexBuilderWithMatch() {}
func (b *TreeRegexBuilderWithMatchBase[N, COLL]) OrMinusGt(p rt.PF[rt.Tuple2[N, *RegexContext[N, COLL]], rt.Tuple2[N, *RegexContext[N, COLL]]]) RegexStrategy[N, COLL] {
	return NewRegexStrategy(b.regex.CreateAutomaton(), p, NewPartialContextR[N](b.tbuilder.Default(), b.tbuilder.Accumulator(), b.tbuilder.Combinator()))
}

// Same as TreeRegexBuilder just without context
// @tparam N Type of all AST nodes
type SimpleRegexBuilder[N Rewritable] struct{ _ byte }

func NewSimpleRegexBuilder[N Rewritable]() *SimpleRegexBuilder[N] { return &SimpleRegexBuilder[N]{} }

// Generates a TreeRegexBuilderWithMatch by adding the matching part to the mix
// @param f Regular expression
// @return SimpleTregexBuilderWithMatch that contains regex `f`
func (*SimpleRegexBuilder[N]) AndGt(f Match) *SimpleRegexBuilderWithMatch[N] {
	return NewSimpleRegexBuilderWithMatch[N](f)
}

// Same as TreeRegexBuilderWithMatch just without context
// @param regex Regular expression used for matching
// @tparam N Type of all AST nodes
type SimpleRegexBuilderWithMatch[N Rewritable] struct{ regex Match }

func NewSimpleRegexBuilderWithMatch[N Rewritable](regex Match) *SimpleRegexBuilderWithMatch[N] {
	return &SimpleRegexBuilderWithMatch[N]{regex}
}

// Generate the regex strategy by adding the rewriting function into the mix
// @param p partial function used for rewriting
// @return complete SlimRegexStrategy
func (x *SimpleRegexBuilderWithMatch[N]) OrMinusGt(p rt.PF[N, N]) SlimRegexStrategy[N] {
	return NewSlimRegexStrategy(x.regex.CreateAutomaton(), p)
}

// A companion object with useful factory methods to create a rewriting strategy
type TreeRegexBuilderObjT struct{ _ byte }

var TreeRegexBuilderObj = &TreeRegexBuilderObjT{}

// Constructs a TreeRegexBuilder
// @param accumulator Describes how we put the contexts together into one object
// @param combinator Imposes an ordering on the contexts => in case a node matches in two ways on two different contexts merge it together
// @param default The default context we start with
// @tparam N Type of the AST
// @tparam COLL Type of the context
// @return
func (*TreeRegexBuilderObjT) Context[N Rewritable, COLL any](accumulator func(COLL, COLL) COLL, combinator func(COLL, COLL) COLL, default_ COLL) TreeRegexBuilder[N, COLL] {
	return NewTreeRegexBuilder[N](accumulator, combinator, default_)
}

// Don't care about the custom context but want ancestor/sibling information
// @tparam N Type of the AST
// @return TreeRegexBuilder object
func (*TreeRegexBuilderObjT) Ancestor[N Rewritable]() TreeRegexBuilder[N, any] {
	return NewTreeRegexBuilder[N](func(x any, _ any) any { return x }, func(_ any, _ any) any { return true }, any(nil))
}

// Don't care about context at all
// @tparam N Type of the AST
// @return SimpleRegexBuilder
func (*TreeRegexBuilderObjT) Simple[N Rewritable]() *SimpleRegexBuilder[N] {
	return NewSimpleRegexBuilder[N]()
}

// Object to generate Simple Node matches
type NT struct{ _ byte }

var N = &NT{}

// Only a node match nothing else
// @tparam N Type of the AST
// @return Node Match
func (*NT) Apply[T Rewritable]() NMatch[T] { return NewNMatch(func(T) bool { return true }, false) }

// Node match with a predicate that needs to hold in order to match
// @param p Predicate for matching
// @tparam N Type of the AST
// @return Node match with predicate
func (*NT) P[T Rewritable](p func(T) bool) NMatch[T] { return NewNMatch(p, false) }

// Node match and mark the matched node for rewriting
// @tparam N Type of the AST
// @return Node match marked for rewriting
func (*NT) R[T Rewritable]() NMatch[T] { return NewNMatch(func(T) bool { return true }, true) }

// Node match with a predicate that needs to hold in order to match. Mark the matched node for rewriting
// @param p Predicate for matching
// @tparam N Type of the AST
// @return Node match with predicate marked for rewriting
func (*NT) R2[T Rewritable](p func(T) bool) NMatch[T] { return NewNMatch(p, true) }

// @return Convenient matcher that matches on every node
func (*NT) Wildcard() NMatch[Rewritable] {
	return NewNMatch(func(Rewritable) bool { return true }, false)
}

// Object to generate matches that provide context
type CT struct{ _ byte }

var C = &CT{}

// In case the node matches extract context information from the node by applying function con. Only if predicate p holds
// @param con Context extractor
// @param p Predicate for matching
// @tparam N Type of the AST
// @return Context match
func (*CT) Apply[T Rewritable](con func(T) any, p func(T) bool) *ContextNMatch[T] {
	return NewContextNMatch(con, p, false)
}

// In case the node matches extract context information from the node by applying function con and mark the node for rewriting. Only if predicate p holds
// @param con Context extractor
// @param p Predicate for matching
// @tparam N Type of the AST
// @return Context match
func (*CT) R[T Rewritable](con func(T) any, p func(T) bool) *ContextNMatch[T] {
	return NewContextNMatch(con, p, true)
}

// Object to generate node matches that select children for further recursion
type ICT struct{ _ byte }

var IC = &ICT{}

// In case the node matches extract the children we want to recurse on. Only if predicate `p` holds
// @param ch Child extractor
// @param p Predicate for matching
// @tparam N Type of the AST
// @return Children Match
func (*ICT) Apply[T Rewritable](ch func(T) Rewritable, p func(T) bool) Match {
	return NewChildSelectNMatch(ch, p, false)
}

// In case the node matches extract the children we want to recurse on and mark the node for rewriting. Only if predicate `p` holds
// @param ch Child extractor
// @param p Predicate for matching
// @tparam N Type of the AST
// @return Children Match
func (*ICT) R[T Rewritable](ch func(T) Rewritable, p func(T) bool) Match {
	return NewChildSelectNMatch(ch, p, true)
}
