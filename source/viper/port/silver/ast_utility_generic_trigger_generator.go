// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/GenericTriggerGenerator.scala

package silver

import (
	"fmt"
	"sync/atomic"

	"gobra-direct/viper/rt"
)

// GenericTriggerGeneratorObjT is the companion object of GenericTriggerGenerator.
type GenericTriggerGeneratorObjT struct{ _ byte }

var GenericTriggerGeneratorObj = &GenericTriggerGeneratorObjT{}

type TriggerSet[E any] struct{ exps []E }

func NewTriggerSet[E any](exps []E) *TriggerSet[E] { return &TriggerSet[E]{exps} }
func (t *TriggerSet[E]) Exps() []E                 { return t.exps }
func (*TriggerSet[E]) ProductPrefix() string       { return "TriggerSet" }
func (t *TriggerSet[E]) ProductElements() []any    { return []any{t.exps} }

// GenericTriggerGenerator: Attention: The trigger generator is *not* thread-safe, among other things because its
// filters for accepting/rejecting possible triggers can be changed
// (see, e.g. SetCustomIsForbiddenInTrigger).
//
// Type parameters: N = Node, Typ = Type, E = Exp, V = Var, Q = Quantification.
//
// 2014-09-22 Malte: I tried to use abstract type members instead of type
// parameters, but that resulted in the warning "The outer reference in this
// type test cannot be checked at run time.".
//
// The private type alias PossibleTrigger = Exp is written E.
type GenericTriggerGenerator[N, Typ, E, V, Q any] interface {
	Is_GenericTriggerGenerator()
	TriggerSet(exps []E) *TriggerSet[E]

	/* Node */
	HasSubnode(root N, child N) bool
	Visit(root N, f rt.PF[N, any])
	DeepCollect(root N, f rt.PF[N, any]) []any
	ReduceTree(root N, f func(N, []any) any) any
	Transform(root N, f rt.PF[N, N]) N

	/* Exp */
	Exp_typ(exp E) Typ

	/* Var */
	Var(id string, typ Typ) V

	/* QuantiQuantifiedExp */
	Quantification_vars(q Q) []V

	/* True iff the given node is a possible trigger */
	IsPossibleTrigger(e E) bool

	WithArgs(e E, args []E) E
	GetArgs(e E) []E

	/* True iff the given node is not allowed in triggers */
	IsForbiddenInTrigger(e E) bool

	CustomIsPossibleTrigger() rt.PF[E, bool]
	SetCustomIsPossibleTrigger(f rt.PF[E, bool])
	CustomIsForbiddenInTrigger() rt.PF[E, bool]
	SetCustomIsForbiddenInTrigger(f rt.PF[E, bool])

	GenerateTriggerSetGroup(vs []V, toSearch E) rt.Option[rt.Tuple2[[]*TriggerSet[E], []V]]
	GenerateFirstTriggerSetGroup(vs []V, toSearch []E) rt.Option[rt.Tuple2[[]*TriggerSet[E], []V]]
	GenerateStrictestTriggerSet(vs []V, toSearch E) rt.Option[rt.Tuple2[*TriggerSet[E], []V]]
	GenerateTriggerSetGroups(vs []V, toSearch E) []rt.Tuple2[[]*TriggerSet[E], []V]
	GetFunctionAppsContaining(vs []V, toSearch E) []rt.Tuple3[E, []V, []V]
	GetVarsInExp(e E) rt.Set[V]
	ModifyPossibleTriggers(relevantVars []V) rt.PF[N, func([][]rt.Tuple3[E, []V, []V]) []rt.Tuple3[E, []V, []V]]
	AdditionalRelevantVariables(relevantVars []V, varsToAvoid []V) rt.PF[N, []V]
	BuildTriggersCovering(vars []V, functs []rt.Tuple3[E, []V, []V], currentTrigger []E, extraVars []V) []rt.Tuple2[*TriggerSet[E], []V]
}

type GenericTriggerGeneratorBase[N, Typ, E, V, Q any] struct {
    sourceInitial *sourceGenericTriggerInitial[N,Typ,E,V,Q]
    sourceNativeInitialized bool
	rt.SelfHolder
	customIsPossibleTrigger    rt.PF[E, bool]
	customIsForbiddenInTrigger rt.PF[E, bool]
	nextUniqueId               atomic.Int32
}

// InitGenericTriggerGenerator runs the class body.
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) InitGenericTriggerGenerator() {
    b.requireOrdinarySourceTriggerGenerator()
    b.sourceNativeInitialized=true
	b.customIsPossibleTrigger = rt.EmptyPF[E, bool]()
	b.customIsForbiddenInTrigger = rt.EmptyPF[E, bool]()
}

func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) this() GenericTriggerGenerator[N, Typ, E, V, Q] {
    b.requireOrdinarySourceTriggerGenerator()
	return b.Self().(GenericTriggerGenerator[N, Typ, E, V, Q])
}

func (*GenericTriggerGeneratorBase[N, Typ, E, V, Q]) Is_GenericTriggerGenerator() {}

func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) TriggerSet(exps []E) *TriggerSet[E] {
    b.requireOrdinarySourceTriggerGenerator()
	return NewTriggerSet(exps)
}

func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) CustomIsPossibleTrigger() rt.PF[E, bool] {
    b.requireOrdinarySourceTriggerGenerator()
	return b.customIsPossibleTrigger
}
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) SetCustomIsPossibleTrigger(f rt.PF[E, bool]) {
    b.requireOrdinarySourceTriggerGenerator()
	b.customIsPossibleTrigger = f
}
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) CustomIsForbiddenInTrigger() rt.PF[E, bool] {
    b.requireOrdinarySourceTriggerGenerator()
	return b.customIsForbiddenInTrigger
}
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) SetCustomIsForbiddenInTrigger(f rt.PF[E, bool]) {
    b.requireOrdinarySourceTriggerGenerator()
	b.customIsForbiddenInTrigger = f
}

func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) GenerateTriggerSetGroup(vs []V, toSearch E) rt.Option[rt.Tuple2[[]*TriggerSet[E], []V]] {
    b.requireOrdinarySourceTriggerGenerator()
	return rt.HeadOption(b.this().GenerateTriggerSetGroups(vs, toSearch))
}

func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) GenerateFirstTriggerSetGroup(vs []V, toSearch []E) rt.Option[rt.Tuple2[[]*TriggerSet[E], []V]] {
    b.requireOrdinarySourceTriggerGenerator()
	/* TODO: It would be better to increase the set of terms from which triggers
	 * can be computed. That is, if toSearch = [e1, e2, ..., en], then
	 * generateTriggers(e1) should be tried first, then generateTriggers(e1, e2),
	 * etc. This is, because it could be that only the combination of multiple
	 * ei's provides enough terms to cover all quantified variables.
	 */
	// upstream: a LazyList, so later elements are only searched if needed
	for _, e := range toSearch {
		if g := b.this().GenerateTriggerSetGroup(vs, e); g.IsDefined() {
			return g
		}
	}
	return rt.None[rt.Tuple2[[]*TriggerSet[E], []V]]()
}

func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) GenerateStrictestTriggerSet(vs []V, toSearch E) rt.Option[rt.Tuple2[*TriggerSet[E], []V]] {
    b.requireOrdinarySourceTriggerGenerator()
	return rt.HeadOption(b.this().GenerateTriggerSetGroups(vs, toSearch)).Map(func(g rt.Tuple2[[]*TriggerSet[E], []V]) rt.Tuple2[*TriggerSet[E], []V] {
		triggerSets, vars := g.F1, g.F2
		triggerExps := rt.FoldLeft(triggerSets, rt.EmptySet[E](), func(acc rt.Set[E], trigger *TriggerSet[E]) rt.Set[E] {
			return acc.PlusAll(trigger.Exps())
		})

		return rt.T2(NewTriggerSet(triggerExps.ToSeq()), vars)
	})
}

// GenerateTriggerSetGroups generates groups of trigger sets to cover the variables `vs`, by searching
// the expression `toSearch`.
//
// Returns a list of pairs of lists of trigger sets couple with the extra
// variables they require to be quantified over (each list of triggers must
// contain trigger sets which employ exactly the same extra variables).
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) GenerateTriggerSetGroups(vs []V, toSearch E) []rt.Tuple2[[]*TriggerSet[E], []V] {
    b.requireOrdinarySourceTriggerGenerator()
	self := b.this()

	/* Find suitable function applications */
	functionApps := self.GetFunctionAppsContaining(vs, toSearch)

	if len(functionApps) == 0 {
		return nil
	}
	type candidate = rt.Tuple2[*TriggerSet[E], []V]

	candidates := self.BuildTriggersCovering(vs, functionApps, nil, nil)

	/* Filter out any trigger sets with redundant terms, e.g., for {g(x),f(g(x))}
	 * the entire set is dropped, since the version without redundancy will
	 * also be found, i.e., {f(g(x))},
	 */
	filteredCandidates := rt.FilterNot(candidates, func(c candidate) bool {
		trigger := c.F1
		return rt.Exists(trigger.Exps(), func(exp1 E) bool {
			return rt.Exists(trigger.Exps(), func(exp2 E) bool { return self.HasSubnode(rt.As[N](exp1), rt.As[N](exp2)) })
		})
	})

	/* Remove any trigger sets which are "subsumed" by another trigger set (in
	 * the sense that they define a strictly weaker criterion), as well as any duplicates.
	 * The criterion used here is that a set is weaker than another iff every
	 * term in the first set is a strict subterm of some term in the second
	 * set.
	 * Note that it may be that this criterion could be generalised (using
	 * some unification to spot e.g. that f(g(x),g(y)) is stricter than
	 * f(x,y), but this is not done here.
	 */
	triggerSetsToUse := rt.FilterNot(rt.Distinct(filteredCandidates), func(pair1 candidate) bool {
		trigger1, vs1 := pair1.F1, pair1.F2
		return rt.Exists(filteredCandidates, func(pair2 candidate) bool {
			trigger2, vs2 := pair2.F1, pair2.F2
			return !rt.Equal(pair1, pair2) && rt.Equal(rt.SetOf(vs1...), rt.SetOf(vs2...)) && // only "subsumed" if we don't need to bind more variables, otherwise the simpler option may really be simpler
				rt.Forall(trigger1.Exps(), func(exp1 E) bool {
					return rt.Exists(trigger2.Exps(), func(exp2 E) bool { return self.HasSubnode(rt.As[N](exp2), rt.As[N](exp1)) })
				})
		})
	})

	/* Group trigger sets by those which use the same sets of extra boolean variables */
	var groupedTriggerSets []rt.Tuple2[[]*TriggerSet[E], []V]

	for len(triggerSetsToUse) != 0 {
		head := triggerSetsToUse[0]
		sameVars, rest := rt.Partition(triggerSetsToUse, func(ts candidate) bool { return rt.Equal(head.F2, ts.F2) })
		triggerSetsToUse = rest
		groupedTriggerSets = rt.Prepend(
			rt.T2(rt.Map1(sameVars, func(c candidate) *TriggerSet[E] { return c.F1 }), sameVars[0].F2),
			groupedTriggerSets)
	}

	return rt.SortBy(groupedTriggerSets, func(g rt.Tuple2[[]*TriggerSet[E], []V]) int { return len(g.F2) })
}

// GetFunctionAppsContaining is used for searching for triggers for quantifiers around the
// expression "toSearch". The list "vs" gives the variables which need
// triggering.
//
// Returns a list of function applications (the framing function) paired
// with two sets of variables. The first set of variables shows which of the
// "vs" occur (useful for deciding how to select applications for trigger
// sets later). The second set of variables indicated the extra boolean
// variables which were introduced to "hide" problematic logical/comparison
// operators which may not occur in triggers.
//
// E.g., if vs = [x] and toSearch = f(x, y ==> z) than a singleton list will
// be returned, containing (f(x,b),{x},{b}).
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) GetFunctionAppsContaining(vs []V, toSearch E) []rt.Tuple3[E, []V, []V] {
    b.requireOrdinarySourceTriggerGenerator()
	self := b.this()
	return b.getFunctionAppsContainingWithVarTraversal(self, vs, toSearch, func(arg E, visit func(V)) {
		self.GetVarsInExp(arg).Foreach(visit)
	})
}

// One actual per-argument getVarsInExp(arg) foreach boundary. Supply
// the already evaluated original receiver, rather than resolving a
// second owner or changing the virtual GetVarsInExp interface.
// Ordinary callers retain their exact existing Set traversal.
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) getFunctionAppsContainingWithVarTraversal(
    self GenericTriggerGenerator[N, Typ, E, V, Q], vs []V, toSearch E,
    foreachVars func(E, func(V))) []rt.Tuple3[E, []V, []V] {
    b.requireOrdinarySourceTriggerGenerator()
	type app = rt.Tuple3[E, []V, []V]

	/* Get all variables bound in nested quantifiers, to avoid considering
	 * function applications mentioning these */
	nestedBoundVars := rt.FlatMap(self.DeepCollect(rt.As[N](toSearch), func(n N) (any, bool) {
		if qe, ok := any(n).(Q); ok {
			return self.Quantification_vars(qe), true
		}
		return nil, false
	}), func(vars any) []V { return vars.([]V) })

	currentRelevantVars := vs
	varFinder := self.AdditionalRelevantVariables(currentRelevantVars, nestedBoundVars)
	self.Visit(rt.As[N](toSearch), func(n N) (any, bool) {
		newVars, ok := varFinder(n)
		if !ok {
			return nil, false
		}
		currentRelevantVars = rt.Distinct(rt.Concat(currentRelevantVars, newVars))
		varFinder = self.AdditionalRelevantVariables(currentRelevantVars, nestedBoundVars)
		return nil, true
	})
	additionalRelevantVars := currentRelevantVars
	allRelevantVars := rt.Distinct(rt.Concat(vs, additionalRelevantVars))
	modifyTriggers := self.ModifyPossibleTriggers(allRelevantVars)

	/* Get all function applications */
	return self.ReduceTree(rt.As[N](toSearch), func(node N, anyResults []any) any {
		results := rt.Map1(anyResults, func(r any) []app { return r.([]app) })

		if possibleTrigger, ok := any(node).(E); ok && self.IsPossibleTrigger(possibleTrigger) {
			var extraVars []V                /* Collect extra variables generated for this term */
			containsNestedBoundVars := false /* Flag to rule out this term */
			var containedVars []V

			/* Eliminate all boolean expressions forbidden from triggers, and
			 * replace with "extraVars"
			 */
			processedArgs := rt.Map1(self.GetArgs(possibleTrigger), func(pt E) E {
				return rt.As[E](self.Transform(rt.As[N](pt), func(n N) (N, bool) {
					if e, ok := any(n).(E); ok && self.IsForbiddenInTrigger(e) {
						newV := self.Var(fmt.Sprintf("fresh__%d", b.nextUniqueId.Add(1)-1), self.Exp_typ(e))
						extraVars = rt.Prepend(newV, extraVars)

						return rt.As[N](newV), true
					}
					var none N
					return none, false
				}))
			})

			/* Collect all the sought (vs) variables in the function application */
			for _, arg := range processedArgs {
				foreachVars(arg, func(v V) {
					if rt.Contains(nestedBoundVars, v) {
						containsNestedBoundVars = true
					}
					if rt.Contains(allRelevantVars, v) {
						containedVars = rt.Prepend(v, containedVars)
					}
				})
			}

			if !containsNestedBoundVars && len(containedVars) != 0 {
				return rt.Append(rt.Flatten(results), rt.T3(self.WithArgs(possibleTrigger, processedArgs), containedVars, extraVars))
			}
			return rt.Flatten(results)
		}

		if modify, ok := modifyTriggers(node); ok {
			return modify(results)
		}

		return rt.Flatten(results)
	}).([]app)
}

func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) GetVarsInExp(e E) rt.Set[V] {
    b.requireOrdinarySourceTriggerGenerator()
	result := rt.EmptySet[V]()
	b.this().Visit(rt.As[N](e), func(n N) (any, bool) {
		if v, ok := any(n).(V); ok {
			result = result.Plus(v)
			return nil, true
		}
		return nil, false
	})
	return result
}

// ModifyPossibleTriggers is a hook for clients to add more cases to getFunctionAppsContaining to modify the found possible triggers.
// Used e.g. to wrap trigger expressions inferred from inside old-expression into old()
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) ModifyPossibleTriggers([]V) rt.PF[N, func([][]rt.Tuple3[E, []V, []V]) []rt.Tuple3[E, []V, []V]] {
    b.requireOrdinarySourceTriggerGenerator()
	return rt.EmptyPF[N, func([][]rt.Tuple3[E, []V, []V]) []rt.Tuple3[E, []V, []V]]()
}

// AdditionalRelevantVariables is a hook for clients to identify additional variables which can be covered by triggers.
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) AdditionalRelevantVariables([]V, []V) rt.PF[N, []V] {
    b.requireOrdinarySourceTriggerGenerator()
	return rt.EmptyPF[N, []V]()
}

// BuildTriggersCovering: Precondition: if vars is non-empty then every (f,vs) pair in functs
// satisfies the property that vars and vs are not disjoint.
//
// Finds trigger sets by selecting entries from "functs" until all of "vars"
// occur, and accumulating the extra variables needed for each function term.
// Returns a list of the trigger sets found, paired with the extra boolean
// variables they use
func (b *GenericTriggerGeneratorBase[N, Typ, E, V, Q]) BuildTriggersCovering(vars []V, functs []rt.Tuple3[E, []V, []V], currentTrigger []E, extraVars []V) []rt.Tuple2[*TriggerSet[E], []V] {
    b.requireOrdinarySourceTriggerGenerator()
	if len(vars) == 0 {
		/* We have found a suitable trigger set */
		return []rt.Tuple2[*TriggerSet[E], []V]{rt.T2(NewTriggerSet(currentTrigger), extraVars)}
	}
	if len(functs) == 0 {
		return nil /* This branch didn't result in a solution */
	}
	f, vs, extra := functs[0].F1, functs[0].F2, functs[0].F3
	rest := rt.Tail(functs)
	needed := rt.Diff(vars, vs) /* Variables still not triggered */

	/* Try adding the next element of functs */
	result := b.this().BuildTriggersCovering(needed,
		rt.Filter(rest, func(func_ rt.Tuple3[E, []V, []V]) bool {
			return rt.Exists(func_.F2, func(v V) bool { return rt.Contains(needed, v) })
		}),
		rt.Append(currentTrigger, f),
		rt.Distinct(rt.Concat(extraVars, extra)))

	return rt.Concat(result, b.this().BuildTriggersCovering(vars, rest, currentTrigger, extraVars))
}
