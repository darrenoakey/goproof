// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/QuantifierSupporter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type QuantifierSupporter interface {
	Is_QuantifierSupporter()
	AutoTrigger(q *Quantification) *Quantification

	//  def makeTriggersHeapIndependent(triggers: Seq[Trigger], fresh: (String, Sort) => Var)
	//                                 : Seq[(Trigger, Iterable[Var])]

	MakeTriggersHeapIndependent(q *Quantification, fresh func(string, Sort, rt.Option[silver.PType]) *Var) []*Quantification
	DetectQuantificationProblems(quantification *Quantification) []string
}

// DefaultQuantifierSupporter is class DefaultQuantifierSupporter(triggerGenerator).
type DefaultQuantifierSupporter struct {
 sourceSupporter *DefaultQuantifierSupporter
	triggerGenerator *TriggerGenerator
}

func NewDefaultQuantifierSupporter(triggerGenerator *TriggerGenerator) *DefaultQuantifierSupporter {
 if triggerGenerator!=nil&&triggerGenerator.sourceGenerator!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected TriggerGenerator native quantifier constructor held"})}
	return &DefaultQuantifierSupporter{triggerGenerator: triggerGenerator}
}

func (*DefaultQuantifierSupporter) Is_QuantifierSupporter() {}

func (x *DefaultQuantifierSupporter) AutoTrigger(q *Quantification) *Quantification {
 if x.sourceSupporter!=nil{if sourceDefaultQuantifierSupporterKnown(x)&&sourceQuantificationKnown(q)&&!q.sourceQuantification.members.triggers.IsEmpty(){return q};panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QuantifierSupporter.autoTrigger held"})}
	if len(q.Triggers()) != 0 {
		/* Triggers were given explicitly */
		return q
	}
	if res, ok := x.triggerGenerator.GenerateTriggerSetGroup(q.Vars(), q.Body()).Unpack(); ok {
		generatedTriggerSets := res.F1
		extraVariables := res.F2
		var generatedTriggers []*Trigger
		for _, set := range generatedTriggerSets {
			generatedTriggers = append(generatedTriggers, TriggerObj.Apply(set.Exps()))
		}
		return QuantificationObj.Apply3(q.Q(), rt.Concat(q.Vars(), extraVariables), q.Body(), generatedTriggers, q.Name())
	}
	return q
}

//  def makeTriggersHeapIndependent(triggers: Seq[Trigger], fresh: (String, Sort) => Var)
//                                 : Seq[(Trigger, Iterable[Var])] = {
//
//    /* TODO: fresh() does not need to declare the new symbols (on the solver level)
//     *       because they'll be bound by the quantifier.
//     */
//    var subst = collection.mutable.Map[Term, Var]()
//
//    val triggersAndVars =
//      triggers map (trigger => {
//        val heapIndepTrigger =
//          Trigger(
//            trigger.p map (_.transform({
//              case app @ App(_: HeapDepFun, args) if args.head != Unit =>
//                val s = subst.getOrElseUpdate(args.head, fresh("s", sorts.Snap))
//                app.copy(args = s +: args.tail)
//              case fvf: Application[_] if fvf.sort.isInstanceOf[sorts.FieldValueFunction] =>
//                val s = subst.getOrElseUpdate(fvf, fresh("fvf", fvf.sort))
//                s
//            })(_ => true)))
//        val snaps = subst.values /* A (lazy) iterable*/
//        subst = subst.empty      /* subst.clear() would also clear the lazy iterable snaps */
//
//        (heapIndepTrigger, snaps)
//      })
//
//    triggersAndVars
//  }

func (x *DefaultQuantifierSupporter) MakeTriggersHeapIndependent(q *Quantification, fresh func(string, Sort, rt.Option[silver.PType]) *Var) []*Quantification { if x.sourceSupporter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QuantifierSupporter native method held"})};
	var computeHeapDeps func(t Term) []Term
	var replaceHeapDeps func(t Term, m rt.Map[Term, *Var]) Term
	// computeHeapDeps: def computeHeapDeps(t: Term): Seq[Term]
	computeHeapDeps = func(t Term) []Term {
		if app, ok := t.(*App); ok {
			if _, ok := app.Applicable().(*HeapDepFun); ok {
				return rt.FlatMap(app.Args(), computeHeapDeps)
			}
		}
		if _, ok := t.(interface{ Is_Application() }); ok {
			switch t.Sort().(type) {
			case *FieldValueFunction, *PredicateSnapFunction:
				return []Term{t}
			}
		}
		return []Term{}
	}

	// replaceHeapDeps: def replaceHeapDeps(t: Term, m: Map[Term, Var]): Term
	replaceHeapDeps = func(t Term, m rt.Map[Term, *Var]) Term {
		if app, ok := t.(*App); ok {
			return AppObj.Apply2(app.Applicable(), rt.Map1(app.Args(), func(a Term) Term { return replaceHeapDeps(a, m) }))
		}
		if _, ok := t.(interface{ Is_Application() }); ok {
			switch t.Sort().(type) {
			case *FieldValueFunction, *PredicateSnapFunction:
				return m.Apply(t)
			}
		}
		return t
	}

	// TODO: Keep all heap-independent triggers under one quantifier instead of splitting
	// Find heap dependencies for each trigger separately
	var pairs []rt.Tuple2[[]Term, []Term]
	for _, trigger := range q.Triggers() {
		ts := trigger.P()
		deps := rt.FlatMap(ts, computeHeapDeps)
		pairs = append(pairs, rt.T2(ts, deps))
	}
	distinctPairs := rt.Distinct(pairs)

	// Map all heap dependencies to fresh variables
	type triggerAndMap struct {
		ts []Term
		m  rt.Map[Term, *Var]
	}
	var mappedPairs []triggerAndMap
	for _, p := range distinctPairs {
		m := rt.EmptyMap[Term, *Var]()
		for _, dep := range p.F2 {
			ptype := rt.None[silver.PType]()
			if Evaluator.DebugOn() {
				ptype = rt.Some[silver.PType](silver.NewPUnknown())
			}
			m = m.Updated(dep, fresh("proj", dep.Sort(), ptype))
		}
		mappedPairs = append(mappedPairs, triggerAndMap{ts: p.F1, m: m})
	}

	// For each trigger, create a new quantifier where all heap dependencies are replaced with the new variables
	var result []*Quantification
	for _, p := range mappedPairs {
		replaced := rt.Map1(p.ts, func(t Term) Term { return replaceHeapDeps(t, p.m) })
		result = append(result, QuantificationObj.Apply5(q.Q(), rt.Concat(q.Vars(), p.m.Values()), q.Body(),
			[]*Trigger{TriggerObj.Apply(replaced)}, q.Name(), q.IsGlobal()))
	}
	return result
}

func (x *DefaultQuantifierSupporter) DetectQuantificationProblems(quantification *Quantification) []string { if x.sourceSupporter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected QuantifierSupporter native method held"})};
	var problems []string
	addProblem := func(s string) { problems = rt.Prepend(s, problems) }

	switch quantification.Q().(type) {
	case *ExistsT:
		/* No checks yet */
	case *ForallT:
		/* 1. Check that triggers are present */
		if len(quantification.Triggers()) == 0 {
			addProblem("No triggers given")
		}

		/* 2. Check that each trigger set mentions all quantified variables */
		for _, trigger := range quantification.Triggers() {
			vars := rt.FoldLeft(trigger.P(), rt.EmptySet[*Var](), func(acc rt.Set[*Var], term Term) rt.Set[*Var] {
				collected := Term_DeepCollect(term, rt.PF[Term, *Var](func(t Term) (*Var, bool) {
					if v, ok := t.(*Var); ok {
						return v, true
					}
					return nil, false
				}))
				return acc.PlusAll(collected)
			})
			if !rt.Forall(quantification.Vars(), func(v *Var) bool { return vars.Contains(v) }) {
				addProblem(fmt.Sprintf("Trigger set %s does not contain all quantified variables", rt.Str(trigger)))
			}
		}

		/* 3. Check that all triggers are valid */
		for _, trigger := range quantification.Triggers() {
			for _, term := range trigger.P() {
				if !x.triggerGenerator.IsPossibleTrigger(term) {
					addProblem(fmt.Sprintf("Trigger %s is not a possible trigger", rt.Str(term)))
				}

				forbidden := Term_DeepCollect(term, rt.PF[Term, Term](func(t Term) (Term, bool) {
					return t, x.triggerGenerator.IsForbiddenInTrigger(t)
				}))
				for _, ft := range forbidden {
					addProblem(fmt.Sprintf("Term %s may not occur in triggers", rt.Str(ft)))
				}
			}
		}
	default:
		panic(rt.NewMatchError(quantification.Q()))
	}

	return rt.Reverse(problems)
}
