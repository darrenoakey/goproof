// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/SnapshotSupporter.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type SnapshotSupporter interface {
	Is_SnapshotSupporter()
	OptimalSnapshotSort(a silver.Exp, program *silver.Program) rt.Tuple2[Sort, bool]
	OptimalSnapshotSort2(r silver.Resource, s *State, v Verifier) Sort
	CreateSnapshotPair(s *State, sf func(Sort, Verifier) Term, a0 silver.Exp, a1 silver.Exp, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[func(Sort, Verifier) Term, func(Sort, Verifier) Term]
	/** The snapshot of an empty sequence of consumed conjuncts. */
	UnitSnapshot() Term
	/** Combines the snapshots of two consumed conjunct sequences into one; `a1` is the
	 * conjunct that produced `snap1`, `a2` the remaining conjuncts that produced `snap2`. */
	CombineSnapshots(s *State, snap1 Term, snap2 Term, a1 silver.Exp, a2 []silver.Exp, v Verifier) Term
	/** Converts the accumulated snapshot of a completed (top-level) consume into the
	 * snapshot representation handed to clients of consume/consumes. `h` is the heap
	 * the assertions were consumed from (before the consume), `as` the consumed
	 * top-level conjuncts. */
	FinalizeConsumedSnapshot(s *State, h Heap, snap Term, as []silver.Exp, v Verifier) Term
	/** The constraint (if any) stating that the given snapshot is empty; assumed when a
	 * produced conjunct contributes no snapshot (e.g. pure assertions, dead branches).
	 * The snapshot is passed by name since evaluating the snapshot function may have
	 * side effects (e.g. creating fresh symbols) that implementations may want to avoid. */
	EmptySnapshotConstraint(snap func() Term) rt.Option[Term]
	/** Adapts the snapshot function passed to a (top-level) produce to the internal
	 * snapshot representation used while producing `as`. */
	AdaptProduceSnapshotFunction(s *State, sf func(Sort, Verifier) Term, as []silver.Exp, v Verifier) func(Sort, Verifier) Term
}

// DefaultSnapshotSupporter is class DefaultSnapshotSupporter(symbolConverter) extends SnapshotSupporter.
type DefaultSnapshotSupporter struct {
 sourceSnapshot *sourceSnapshotSortWitness
	rt.SelfHolder
	symbolConverter SymbolConverter
}

func NewDefaultSnapshotSupporter(symbolConverter SymbolConverter) *DefaultSnapshotSupporter {
 if c,k:=symbolConverter.(*DefaultSymbolConverterImpl);k&&c!=nil&&c.sourceConverter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SnapshotSupporter native constructor held"})}
	x := &DefaultSnapshotSupporter{symbolConverter: symbolConverter}
	x.InitSelf(x)
	return x
}

func (*DefaultSnapshotSupporter) Is_SnapshotSupporter() {}

func (x *DefaultSnapshotSupporter) UnitSnapshot() Term {
 x.requireOrdinarySnapshotSupporter(); return UnitObj }

func (x *DefaultSnapshotSupporter) CombineSnapshots(s *State, snap1 Term, snap2 Term, a1 silver.Exp, a2 []silver.Exp, v Verifier) Term {
 x.requireOrdinarySnapshotSupporter();
	return CombineObj.Apply(rt.T2(snap1, snap2))
}

func (x *DefaultSnapshotSupporter) FinalizeConsumedSnapshot(s *State, h Heap, snap Term, as []silver.Exp, v Verifier) Term {
 x.requireOrdinarySnapshotSupporter();
	return snap
}

func (x *DefaultSnapshotSupporter) EmptySnapshotConstraint(snap func() Term) rt.Option[Term] {
 x.requireOrdinarySnapshotSupporter();
	return rt.Some(EqualsObj.Apply(snap(), UnitObj))
}

func (x *DefaultSnapshotSupporter) AdaptProduceSnapshotFunction(s *State, sf func(Sort, Verifier) Term, as []silver.Exp, v Verifier) func(Sort, Verifier) Term {
 x.requireOrdinarySnapshotSupporter();
	return sf
}

func (x *DefaultSnapshotSupporter) OptimalSnapshotSort(a silver.Exp, program *silver.Program) rt.Tuple2[Sort, bool] {
 x.requireOrdinarySnapshotSupporter();
	return x.optimalSnapshotSort(a, program, []string{})
}

func (x *DefaultSnapshotSupporter) OptimalSnapshotSort2(r silver.Resource, s *State, v Verifier) Sort {
 x.requireOrdinarySnapshotSupporter();
	switch res := r.(type) {
	case *silver.Field:
		return v.SymbolConverter().ToSort(res.Typ())
	case *silver.Predicate:
		if s.PredicateSnapMap().Contains(res.Name()) {
			return s.PredicateSnapMap().Apply(res.Name())
		}
		if body, ok := res.Body().Unpack(); ok {
			return v.SnapshotSupporter().OptimalSnapshotSort(body, s.Program()).F1
		}
		return Snap
	case *silver.MagicWand:
		return MagicWandSnapFunction
	}
	panic(rt.NewMatchError(r))
}

func (x *DefaultSnapshotSupporter) optimalSnapshotSort(a silver.Exp, program *silver.Program, visited []string) rt.Tuple2[Sort, bool] {
 x.requireOrdinarySnapshotSupporter();
	switch e := a.(type) {
	case *silver.And:
		if a.IsPure() {
			return rt.T2[Sort, bool](Snap, false)
		}
		/* At least one of a1, a2 must be impure, otherwise ... */
		return x.getOptimalSnapshotSortFromPair(e.Left(), e.Right(), func() rt.Tuple2[Sort, bool] { return rt.T2[Sort, bool](Snap, false) })

	}

	if a.IsPure() {
		return rt.T2[Sort, bool](Snap, true)
	}

	switch e := a.(type) {
	case *silver.FieldAccessPredicate:
		fa := rt.As[*silver.FieldAccess](e.Loc()).Field()
		return rt.T2[Sort, bool](x.symbolConverter.ToSort(fa.Typ()), false)

	case *silver.PredicateAccessPredicate:
		pa := rt.As[*silver.PredicateAccess](e.Loc())
		if !rt.Contains(visited, pa.PredicateName()) {
			pred := program.FindPredicate(pa.PredicateName())
			if body, ok := pred.Body().Unpack(); ok {
				return x.optimalSnapshotSort(body, program, rt.Prepend(pa.PredicateName(), visited))
			}
			return rt.T2[Sort, bool](Snap, false)
		}
		/* We detected a cycle in the predicate definition and thus stop
		 * inspecting the predicate bodies.
		 */
		return rt.T2[Sort, bool](Snap, false)

	case *silver.MagicWand:
		return rt.T2[Sort, bool](Snap, false)

	case *silver.Implies:
		/* a1 must be impure, otherwise the first case would have applied. */
		return x.optimalSnapshotSort(e.Right(), program, visited)

	case *silver.CondExp:
		/* At least one of a1, a2 must be impure, otherwise ... */
		a1 := e.Thn()
		a2 := e.Els()
		findCommonSort := func() rt.Tuple2[Sort, bool] {
			t1 := x.optimalSnapshotSort(a1, program, visited)
			s1, isPure1 := t1.F1, t1.F2
			t2 := x.optimalSnapshotSort(a2, program, visited)
			s2, isPure2 := t2.F1, t2.F2
			var s Sort = Snap
			if rt.Equal(s1, s2) {
				s = s1
			}
			isPure := isPure1 && isPure2
			rt.Assert(!isPure, nil)
			return rt.T2[Sort, bool](s, isPure)
		}
		return x.getOptimalSnapshotSortFromPair(a1, a2, findCommonSort)

	default:
		if forall, ok := a.(*silver.Forall); ok {
			if m, ok := silver.QuantifiedPermissionAssertion.Unapply(forall).Unpack(); ok {
				if acc, ok := m.F3.(*silver.FieldAccessPredicate); ok {
					field := rt.As[*silver.FieldAccess](acc.Loc()).Field()
					return rt.T2[Sort, bool](NewFieldValueFunction(x.symbolConverter.ToSort(field.Typ()), field.Name()), false)
				}
			}
		}
		return rt.T2[Sort, bool](Snap, false)
	}
}

func (x *DefaultSnapshotSupporter) getOptimalSnapshotSortFromPair(a1 silver.Exp, a2 silver.Exp, fIfBothPure func() rt.Tuple2[Sort, bool]) rt.Tuple2[Sort, bool] {
 x.requireOrdinarySnapshotSupporter();
	if a1.IsPure() && a2.IsPure() {
		return fIfBothPure()
	}
	return rt.T2[Sort, bool](Snap, false)
}

func (x *DefaultSnapshotSupporter) CreateSnapshotPair(s *State,
	sf func(Sort, Verifier) Term,
	a0 silver.Exp,
	a1 silver.Exp,
	v Verifier,
	analysisInfos AnalysisInfos) rt.Tuple2[func(Sort, Verifier) Term, func(Sort, Verifier) Term] {
 x.requireOrdinarySnapshotSupporter();

	snaps := x.createSnapshotPair(s, sf(Snap, v), a0, a1, v, analysisInfos)
	snap0, snap1 := snaps.F1, snaps.F2

	sf0 := UtilsPkg.ToSf(snap0)
	sf1 := UtilsPkg.ToSf(snap1)

	return rt.T2[func(Sort, Verifier) Term, func(Sort, Verifier) Term](sf0, sf1)
}

func (x *DefaultSnapshotSupporter) createSnapshotPair(s *State, snap Term, a0 silver.Exp, a1 silver.Exp, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[Term, Term] {
 x.requireOrdinarySnapshotSupporter();
	/* [2015-11-17 Malte] If both fresh snapshot terms and first/second datatypes
	 * are used, then the overall test suite verifies in 2min 10sec, whereas
	 * it takes 2min 20sec when only first/second datatypes are used. Might be
	 * worth re-benchmarking from time to time.
	 *
	 * [2017-06-30 Nils] The performance difference seems to be negligible.
	 * Using only first/second datatypes causes all/issues/carbon/0122.sil to fail,
	 * though. Silicon produces the same output as Carbon in that case.
	 *
	 * [2019-12-22 Malte] The larger and more complex Silicon's test suite gets, the less
	 * significant the performance difference becomes. I've therefore changed to implementation
	 * to use First(snap)/Second(snap) as the default.
	 */

	if rt.Equal(snap, UnitObj) {
		panic(rt.NewIllegalArgumentException("Unit snapshot cannot be decomposed"))
	}

	/* // [2019-12-22 Malte] Old code kept for documentation purposes
	if (!s.conservingSnapshotGeneration) {
	  val snap0 = mkSnap(a0, Verifier.program, v)
	  val snap1 = mkSnap(a1, Verifier.program, v)

	  (snap0, snap1, snap === Combine(snap0, snap1))
	} else*/
	snap0 := FirstObj.Apply(snap)
	snap1 := SecondObj.Apply(snap)
	snapshotEq := EqualsObj.Apply(snap, CombineObj.Apply(rt.T2(snap0, snap1)))

	debugExp := rt.None[DebugExp]()
	if VerifierObj.Config().EnableDebugging().Apply() {
		debugExp = rt.Some(DebugExpObj.CreateInstance5("Snapshot", true))
	}
	v.Decider().Assume2(snapshotEq, debugExp, analysisInfos)

	return rt.T2[Term, Term](snap0, snap1)
}
