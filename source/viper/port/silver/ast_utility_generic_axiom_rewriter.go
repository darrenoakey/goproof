// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/GenericAxiomRewriter.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// GenericAxiomRewriter has the type parameters Typ = Type, E = Exp, V = Var, Q = Quantification, TEq = Eq, TAnd = And,
// TImplies = Implies, P = Plus, M = Minus and T = Trigger. The type alias ForbiddenInTrigger = Exp is written E.
type GenericAxiomRewriter[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T any] interface {
	Is_GenericAxiomRewriter()
	TriggerSet(exps []E) *TriggerSet[E]

	/*
	 * Abstract members - type arguments
	 */

	Exp_type(exp E) Typ
	Exp_shallowCollect(node E, f rt.PF[E, any]) []any
	Exp_contains(node E, other E) bool
	Exp_replace(node E, original E, replacement E) E

	Eq(e1 E, e2 E) E
	And(es []E) E
	Implies(e1 E, e2 E) E

	Var_id(v V) string

	Quantification_vars(q Q) []V
	Quantification_body(q Q) E
	Quantification_copy(q Q, vars []V, body E, triggers []T) Q

	Trigger_exps(t T) []E
	Trigger(exps []E) T

	/* True iff the given node is not allowed in triggers */
	IsForbiddenInTrigger(e E) bool

	/*
	 * Abstract members - dependencies
	 */

	Solver() GenericArithmeticSolver[Typ, E, V, P, M]

	Fresh(name string, typ Typ) V

	Log(message string)
	Log2(key string, item any)
	Log3(key string, items []any)

	/*
	 * Actual implementation
	 */

	ExtractInvalidTermsInTriggerSets(triggers []*TriggerSet[E]) [][]E
	PartitionInvalidTerms(invalidTerms rt.Set[E], qvars []V) rt.Tuple3[[]E, []E, rt.Map[V, rt.Set[E]]]
	Solve(qvarsToInvalidTerms rt.Map[V, rt.Set[E]]) rt.Tuple2[rt.Map[V, rt.Set[rt.Tuple3[E, V, E]]], rt.Map[V, rt.Set[E]]]
	Rewrite(quantification Q, triggerSets []*TriggerSet[E]) rt.Option[Q]
}

type GenericAxiomRewriterBase[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T any] struct{ rt.SelfHolder;sourceInitial *sourceGenericAxiomRewriterInitial }

func (b *GenericAxiomRewriterBase[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T]) this() GenericAxiomRewriter[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T] { b.requireOrdinarySourceAxiomRewriter();
	return b.Self().(GenericAxiomRewriter[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T])
}

func (*GenericAxiomRewriterBase[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T]) Is_GenericAxiomRewriter() {
}

func (b *GenericAxiomRewriterBase[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T]) TriggerSet(exps []E) *TriggerSet[E] {
 b.requireOrdinarySourceAxiomRewriter()
	return NewTriggerSet(exps)
}

// genericAxiomRewriterItems views a Seq, Set or Map as the Iterable[Any] taken by log.
func genericAxiomRewriterItems(xs any) []any {
	items, _ := rt.AsIterable(xs)
	return items
}

func (b *GenericAxiomRewriterBase[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T]) ExtractInvalidTermsInTriggerSets(triggers []*TriggerSet[E]) [][]E { b.requireOrdinarySourceAxiomRewriter();
	/* Note that we use shallow collect here. As a consequence, for a trigger
	 * 'f(x + (N - 1))', the returned invalid terms will be 'x + (N - 1)' only,
	 * and not both 'x + (N - 1)' and 'N - 1'.
	 *
	 * This difference might matter if multiple quantified variables occur in
	 * an invalid term, e.g. as in 'f(x + (y - 1))'.
	 */
	self := b.this()
	return rt.FlatMap(triggers, func(t *TriggerSet[E]) [][]E {
		return rt.Map1(t.Exps(), func(e E) []E {
			return rt.CastSeq[E](self.Exp_shallowCollect(e, func(s E) (any, bool) {
				if self.IsForbiddenInTrigger(s) {
					return s, true
				}
				return nil, false
			}))
		})
	})
}

func (b *GenericAxiomRewriterBase[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T]) PartitionInvalidTerms(invalidTerms rt.Set[E], qvars []V) rt.Tuple3[[]E, []E, rt.Map[V, rt.Set[E]]] { b.requireOrdinarySourceAxiomRewriter();
	self := b.this()
	type acc = rt.Tuple3[[]E, []E, rt.Map[V, rt.Set[E]]]

	empty := rt.T3([]E(nil), []E(nil), rt.EmptyMap[V, rt.Set[E]]())

	result := rt.FoldLeft(invalidTerms.ToSeq(), empty, func(a acc, term E) acc {
		accNo, accMultiple, map_ := a.F1, a.F2, a.F3
		containedQVars := rt.Filter(qvars, func(v V) bool { return self.Exp_contains(term, rt.As[E](v)) })

		if len(containedQVars) == 0 { /* term contains no quantified variable */
			return rt.T3(rt.Prepend(term, accNo), accMultiple, map_)
		} else if len(containedQVars) == 1 { /* term contains exactly one quantified variable */
			qvar := containedQVars[0]
			qvarTerms := map_.GetOrElse(qvar, rt.EmptySet[E]).Plus(term)

			return rt.T3(accNo, accMultiple, map_.Updated(qvar, qvarTerms))
		}
		/* term contains more than one quantified variable */
		return rt.T3(accNo, rt.Prepend(term, accMultiple), map_)
	})
	invalidTermsWithNoQVar, invalidTermsWithMultipleQVars, qvarsToTerms := result.F1, result.F2, result.F3

	rt.Assert(
		len(invalidTermsWithNoQVar)+
			len(invalidTermsWithMultipleQVars)+
			genericAxiomRewriterFlatSize(qvarsToTerms) ==
			invalidTerms.Len(),
		func() string { return "Sum of terms doesn't match" })

	return result
}

// genericAxiomRewriterFlatSize is `m.values.flatten.size`.
func genericAxiomRewriterFlatSize[K, X any](m rt.Map[K, rt.Set[X]]) int {
	return rt.FoldLeft(m.Values(), 0, func(n int, s rt.Set[X]) int { return n + s.Len() })
}

func (b *GenericAxiomRewriterBase[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T]) Solve(qvarsToInvalidTerms rt.Map[V, rt.Set[E]]) rt.Tuple2[rt.Map[V, rt.Set[rt.Tuple3[E, V, E]]], rt.Map[V, rt.Set[E]]] { b.requireOrdinarySourceAxiomRewriter(); // [XXX] Node instead of Exp?
	self := b.this()

	solved := rt.EmptyMap[V, rt.Set[rt.Tuple3[E, V, E]]]() // [XXX] Node instead of Exp?
	unsolved := rt.EmptyMap[V, rt.Set[E]]()

	for _, entry := range qvarsToInvalidTerms.Entries() {
		qvar, terms := entry.F1, entry.F2
		for _, term := range terms.ToSeq() {

			freshQVar := self.Fresh(self.Var_id(qvar), self.Exp_type(term))

			err := GenericArithmeticSolver_Solve(self.Solver(), freshQVar, term, qvar)
			success, isSuccess := err.(*SolvingSuccess[E, V])
			if isSuccess && rt.Equal(success.Y(), qvar) {
				t := success.Rhs()
				entries := solved.GetOrElse(qvar, rt.EmptySet[rt.Tuple3[E, V, E]]).Plus(rt.T3(term, freshQVar, t)) /* t_i(x_i), u_i, t'_i(u_i) */
				solved = solved.Updated(qvar, entries)
			} else {
				rt.Assert(!isSuccess, func() string { return fmt.Sprintf("Found unexpected success %s", rt.Str(err)) })
				self.Log2("err", err)

				entries := unsolved.GetOrElse(qvar, rt.EmptySet[E]).Plus(term)
				unsolved = unsolved.Updated(qvar, entries)
			}
		}
	}

	rt.Assert(rt.SetOf(rt.Concat(solved.Keys(), unsolved.Keys())...).Len() == len(qvarsToInvalidTerms.Keys()),
		func() string { return "Sum of quantified variables doesn't match" })

	rt.Assert(genericAxiomRewriterFlatSize(solved)+genericAxiomRewriterFlatSize(unsolved) == genericAxiomRewriterFlatSize(qvarsToInvalidTerms),
		func() string { return "Sum of terms doesn't match" })

	return rt.T2(solved, unsolved)
}

func (b *GenericAxiomRewriterBase[Typ, E, V, Q, TEq, TAnd, TImplies, P, M, T]) Rewrite(quantification Q, triggerSets []*TriggerSet[E]) rt.Option[Q] { b.requireOrdinarySourceAxiomRewriter();
	self := b.this()

	/* Step 1: Extract the set of invalid terms that occur in triggers, and
	 * perform a few initial checks to see if we can potentially rewrite them.
	 */

	/* Replacing the invalid trigger terms later on can potentially be improved
	 * w.r.t. performance if we remembered from which trigger set which invalid
	 * terms have been extracted. The performance gain is probably negligible,
	 * though.
	 */
	invalidTerms := rt.SetOf(rt.Flatten(self.ExtractInvalidTermsInTriggerSets(triggerSets))...)

	if invalidTerms.IsEmpty() {
		/* Nothing needs to be rewritten */
		return rt.Some(quantification)
	}

	self.Log(fmt.Sprintf("\n--- --- [AxiomRewriter] --- ---\n%s\n", rt.Str(quantification)))
	self.Log3("invalidTerms", genericAxiomRewriterItems(invalidTerms))

	partitioned := self.PartitionInvalidTerms(invalidTerms, self.Quantification_vars(quantification))
	invalidTermsWithNoQVar, invalidTermsWithMultipleQVars, qvarsToInvalidTerms := partitioned.F1, partitioned.F2, partitioned.F3

	if len(invalidTermsWithNoQVar) != 0 {
		self.Log3("invalidTermsWithNoQVar", genericAxiomRewriterItems(invalidTermsWithNoQVar))
	}
	if len(invalidTermsWithMultipleQVars) != 0 {
		self.Log3("invalidTermsWithMultipleQVars", genericAxiomRewriterItems(invalidTermsWithMultipleQVars))
	}

	if len(invalidTermsWithNoQVar) != 0 || len(invalidTermsWithMultipleQVars) != 0 {
		/* Cannot currently handle these situations */
		return rt.None[Q]()
	}

	self.Log3("qvarsToInvalidTerms", genericAxiomRewriterItems(qvarsToInvalidTerms))

	/* Step 2: Introduce a fresh variable u_i per term t_i(x_i), where x_i
	 * is a quantified variable, and try to solve u_i = t_i(x_i) for x_i,
	 * yielding x_i = x_i = t'_i(u_i), if successful.
	 */

	solution := self.Solve(qvarsToInvalidTerms)
	solved, unsolved := solution.F1, solution.F2

	if unsolved.NonEmpty() {
		/* We could not rewrite all terms. Let's be conservative and not change anything. */
		self.Log3("unsolved", genericAxiomRewriterItems(unsolved))

		return rt.None[Q]()
	}

	rt.Assert(solved.NonEmpty(), nil)
	/* At this point, solved should not be empty. Either there was nothing to
	 * rewrite, in which case we should have exited early on, or there were
	 * terms to rewrite but we couldn't rewrite (some of) them, in which case
	 * we should have exited already.
	 */

	self.Log("Rewrote all invalid terms")
	self.Log3("solved", genericAxiomRewriterItems(solved))

	/* Step 3: Rewrite each occurrence of t_ij(x_i) with u_ij, in the triggers
	 * and in the quantifier body. Note that the rewritten triggers/body may
	 * still contain occurrences of x_i.
	 */

	rewrittenTriggerSets := triggerSets
	rewrittenBody := self.Quantification_body(quantification)

	for _, entries := range solved.Values() {
		for _, entry := range entries.ToSeq() {
			invalidTerm, substVar := entry.F1, rt.As[E](entry.F2)

			/* Replace each occurrence of invalidTerm with substVar */
			rewrittenTriggerSets = rt.Map1(rewrittenTriggerSets, func(trigger *TriggerSet[E]) *TriggerSet[E] {
				return NewTriggerSet(rt.Map1(trigger.Exps(), func(e E) E { return self.Exp_replace(e, invalidTerm, substVar) }))
			})

			rewrittenBody = self.Exp_replace(rewrittenBody, invalidTerm, substVar)
		}
	}

	rt.Assert(len(rewrittenTriggerSets) == len(triggerSets), nil)
	exps := func(t *TriggerSet[E]) []E { return t.Exps() }
	rt.Assert(len(rt.FlatMap(rewrittenTriggerSets, exps)) == len(rt.FlatMap(triggerSets, exps)), nil)

	/* Step 4: Determine quantified variables that are no longer used in the
	 * triggers, and replace potential occurrences of them in the quantifier
	 * body with t'_i1(u_i1).
	 */

	unusedQVars := rt.FilterNot(solved.Keys(), func(qvar V) bool {
		return rt.Exists(rewrittenTriggerSets, func(t *TriggerSet[E]) bool {
			return rt.Exists(t.Exps(), func(e E) bool { return self.Exp_contains(e, rt.As[E](qvar)) })
		})
	})

	for _, entry := range solved.Entries() {
		qvar, entries := entry.F1, entry.F2
		if rt.Contains(unusedQVars, qvar) {
			rewrittenBody = self.Exp_replace(rewrittenBody, rt.As[E](qvar), rt.Head(entries.ToSeq()).F3)
		}
	}

	/* Step 5 - Constrain newly introduced quantified variables:
	 *   - Append conjuncts encoding
	 *       t'_i1(x_i) == t'_i2(x_i) == .. == t'_in(x_i)
	 *     to the body
	 *   - Append conjunct
	 *       x_i == t'_i1(x_i)
	 *     to the body iff  x_i still occurs in the rewritten triggers
	 */

	equalityComponents := rt.FlatMap(solved.Entries(), func(entry rt.Tuple2[V, rt.Set[rt.Tuple3[E, V, E]]]) []E {
		qvar, entries := entry.F1, entry.F2
		var components []E
		if !rt.Contains(unusedQVars, qvar) {
			components = []E{rt.As[E](qvar)}
		}
		// upstream maps over the ListSet, so equal solutions are merged
		return rt.Concat(components, entries.Map(func(t rt.Tuple3[E, V, E]) E { return t.F3 }).ToSeq())
	})

	rt.Assert(len(equalityComponents) != 0, nil) /* Similar to solved not being empty, see comment above */

	var equalities []E
	for i := 0; i+1 < len(equalityComponents); i++ {
		equalities = append(equalities, self.Eq(equalityComponents[i], equalityComponents[i+1]))
	}

	/* Attention: Changing the structure of the body of a quantifier might interfere with
	 * recognising valid quantified permission assertions.
	 */
	rewrittenBody = self.Implies(self.And(equalities), rewrittenBody)

	/* Step 5 - Create rewritten quantification */

	newQVars := rt.Concat(
		rt.FilterNot(self.Quantification_vars(quantification), func(qvar V) bool { return rt.Contains(unusedQVars, qvar) }),
		rt.FlatMap(solved.Values(), func(entries rt.Set[rt.Tuple3[E, V, E]]) []V {
			return entries.Map(func(t rt.Tuple3[E, V, E]) V { return t.F2 }).ToSeq()
		}))

	rewrittenTriggers := rt.Map1(rewrittenTriggerSets, func(set *TriggerSet[E]) T { return self.Trigger(set.Exps()) })

	rewrittenQuantification := self.Quantification_copy(quantification, newQVars, rewrittenBody, rewrittenTriggers)

	self.Log("\nRewritten quantification:")
	self.Log(fmt.Sprintf("  %s", rt.Str(rewrittenQuantification)))

	return rt.Some(rewrittenQuantification)
}
