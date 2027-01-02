// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/rewriter/TRegexAutomaton.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// Encapsulation of start and end state in an automaton to make it expandable
type TRegexAutomaton struct{ start, end *State }

func NewTRegexAutomaton(start *State, end *State) *TRegexAutomaton {
	return &TRegexAutomaton{start, end}
}

func (x *TRegexAutomaton) Start() *State { return x.start }
func (x *TRegexAutomaton) End() *State   { return x.end }

// State encapsulates the point where the current transition is in.
// mTrans: Contains zero or one matching transitions (transitions that include a match)
// eTrans: Contains a list of epsilon transitions (transitions that always match)
type State struct {
	mTrans rt.Option[*MTransition]
	eTrans []*ETransition
	// Find out every effective state that is reachable from this state via epsilon transitions. Cache the computed result for efficiency
	effectiveCache rt.Set[*State]
}

func NewState(mTrans rt.Option[*MTransition], eTrans []*ETransition) *State {
	return &State{mTrans: mTrans, eTrans: eTrans}
}

// Setter for mTrans
func (x *State) SetMTrans(to *State, matcher AnyNMatch) {
	x.mTrans = rt.Some(NewMTransition(x, to, matcher))
}

// Add another ETrans
func (x *State) AddETrans(to *State) {
	x.eTrans = rt.Append(x.eTrans, NewETransition(x, to))
	// Reset the effective states cache. It might change with a new epsilon transition
	x.effectiveCache = rt.EmptySet[*State]()
}

// A state is an epsilon state if it has no matching transformations and is not accepting (it will only be passed through and does not capture a real state)
func (x *State) IsEpsilonState() bool { return x.mTrans.IsEmpty() && !x.IsAccepting() }

// A state is an effective state if it is not an epsilon state
func (x *State) IsEffectiveState() bool { return !x.IsEpsilonState() }

// A state is accepting if it does not have any further transitions. All matching transitions were already taken
func (x *State) IsAccepting() bool { return len(x.eTrans) == 0 && x.mTrans.IsEmpty() }

// Find out if parameter input has a valid transition
func (x *State) IsValidInput(input Rewritable) bool {
	if m, ok := x.mTrans.Unpack(); ok {
		return m.Matcher().Holds(input)
	}
	return false
}

// Perform the next transition with input n
// Result: Set of new states we are in and the resulting action from our transition
func (x *State) PerformTransition(n Rewritable) (rt.Set[*State], []TransitionInfo) {
	t, ok := x.mTrans.Unpack()
	if !ok {
		// We should never get here if everything works as intended
		panic(rt.NewAssertionError("Cannot perform transition with input on an epsilon state"))
	}
	if !t.Matcher().Holds(n) {
		// If matcher does not hold we are in no state anymore and done (kind of the error state)
		return rt.EmptySet[*State](), nil
	}
	// Everything fine. Perform transition
	infos := t.Matcher().GetTransitionInfo(n)
	states := t.Target().Effective()
	return states, infos
}

func (x *State) Effective() rt.Set[*State] {
	if x.effectiveCache.IsEmpty() {
		x.effectiveCache = x.allStates(rt.EmptySet[*State]()).Filter((*State).IsEffectiveState)
	}
	return x.effectiveCache
}

// Helper function to compute all the reachable states
func (x *State) allStates(collected rt.Set[*State]) rt.Set[*State] {
	if collected.Contains(x) {
		return collected
	} else if len(x.eTrans) == 0 {
		return rt.SetOf(x).Union(collected)
	}
	return rt.FoldLeft(rt.Map1(x.eTrans, func(eT *ETransition) rt.Set[*State] {
		return eT.target.allStates(rt.SetOf(x).Union(collected))
	}), rt.EmptySet[*State](), func(s rt.Set[*State], set rt.Set[*State]) rt.Set[*State] { return set.Union(s) })
}

// Encapsulate the needed information for a transition (source, target)
type Transition interface {
	Is_Transition()
	Source() *State
	Target() *State
	GetActions(n Rewritable) []TransitionInfo
}

// Epsilon transition. Matches on everything
type ETransition struct{ source, target *State }

func NewETransition(source *State, target *State) *ETransition { return &ETransition{source, target} }

func (*ETransition) Is_Transition()                           {}
func (x *ETransition) Source() *State                         { return x.source }
func (x *ETransition) Target() *State                         { return x.target }
func (*ETransition) GetActions(n Rewritable) []TransitionInfo { return nil }

// Matching transition. Can only be taken if the input node matches on the matcher
type MTransition struct {
	source, target *State
	matcher        AnyNMatch
}

func NewMTransition(source *State, target *State, matcher AnyNMatch) *MTransition {
	return &MTransition{source, target, matcher}
}

func (*MTransition) Is_Transition()       {}
func (x *MTransition) Source() *State     { return x.source }
func (x *MTransition) Target() *State     { return x.target }
func (x *MTransition) Matcher() AnyNMatch { return x.matcher }
func (x *MTransition) GetActions(n Rewritable) []TransitionInfo {
	return x.matcher.GetTransitionInfo(n)
}

// Encapsulate information that is generated when taking transition.
type TransitionInfo interface{ Is_TransitionInfo() }

type TransitionInfoBase struct{ _ byte }

func (*TransitionInfoBase) Is_TransitionInfo() {}

type TransitionInfoImpl struct{ TransitionInfoBase }

func NewTransitionInfo() TransitionInfo { return &TransitionInfoImpl{} }

// Information about the children we want to recurse into
type ChildSelectInfo struct {
	TransitionInfoBase
	ch Rewritable
}

func NewChildSelectInfo(ch Rewritable) *ChildSelectInfo { return &ChildSelectInfo{ch: ch} }

func (x *ChildSelectInfo) Ch() Rewritable         { return x.ch }
func (*ChildSelectInfo) ProductPrefix() string    { return "ChildSelectInfo" }
func (x *ChildSelectInfo) ProductElements() []any { return []any{x.ch} }

// Marks a node for rewriting
type MarkedForRewrite struct{ TransitionInfoBase }

func NewMarkedForRewrite() *MarkedForRewrite { return &MarkedForRewrite{} }

func (*MarkedForRewrite) ProductPrefix() string  { return "MarkedForRewrite" }
func (*MarkedForRewrite) ProductElements() []any { return nil }

// Information about the extracted context
type ContextInfo struct {
	TransitionInfoBase
	c any
}

func NewContextInfo(c any) *ContextInfo { return &ContextInfo{c: c} }

func (x *ContextInfo) C() any                 { return x.c }
func (*ContextInfo) ProductPrefix() string    { return "ContextInfo" }
func (x *ContextInfo) ProductElements() []any { return []any{x.c} }
