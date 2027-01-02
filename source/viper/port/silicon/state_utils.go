// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/Utils.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// UtilsPkgObjT: package object utils
type UtilsPkgObjT struct{ _ byte }

var UtilsPkgObj = &UtilsPkgObjT{}

// ComputeReferenceDisjointnesses: def computeReferenceDisjointnesses(s: State, ref: Term): Seq[Term]
//
// Note: the method accounts for `ref` occurring in `σ`, i.e. it will not generate the
// unsatisfiable constraint `ref != ref`.
func (u *UtilsPkgObjT) ComputeReferenceDisjointnesses(s *State, ref Term) []Term {
	refs := rt.NewMutSet[Term]()
	refSets := rt.NewMutSet[Term]()
	refSeqs := rt.NewMutSet[Term]()

	collect := func(t Term) {
		switch srt := t.Sort().(type) {
		case *RefT:
			if !rt.Equal(t, ref) {
				refs.Add(t)
			}
		case *Set:
			if rt.Equal(srt.ElementsSort(), Ref) {
				refSets.Add(t)
			}
		case *Seq:
			if rt.Equal(srt.ElementsSort(), Ref) {
				refSeqs.Add(t)
			}
		}
	}

	/* Collect all Ref/Set[Ref]/Seq[Ref]-typed values from the store */
	for _, v := range s.G().TermValues().Values() {
		collect(v)
	}

	/* Collect all Ref/Set[Ref]/Seq[Ref]-typed terms from heap chunks */
	for _, c := range s.H().Values() {
		switch ch := c.(type) {
		case *BasicChunk:
			for _, a := range ch.Args() {
				collect(a)
			}
			collect(ch.Snap())
		case *QuantifiedFieldChunk:
			/* Terms from quantified chunks contain the implicitly quantified receiver `?r`,
			 * hence, they can only be used under quantifiers that bind `?r`.
			 * An exception are quantified chunks that (definitely) provide permissions to
			 * a single location (i.e. for a single receiver) only.
			 */
			if ch.SingletonRcvr().IsDefined() {
				rcvr := ch.SingletonRcvr().Get()
				collect(rcvr)
				collect(ch.ValueAt2(rcvr))
			}
		}
	}

	disjointnessAssumptions := rt.NewBuffer[Term]()

	for _, r := range refs.ToSeq() {
		disjointnessAssumptions.Append(ref.BangEqEq(r))
	}
	for _, rs := range refSets.ToSeq() {
		disjointnessAssumptions.Append(NotObj.Apply(SetInObj.Apply(rt.Tuple2[Term, Term]{F1: ref, F2: rs})))
	}
	for _, rs := range refSeqs.ToSeq() {
		disjointnessAssumptions.Append(NotObj.Apply(SeqInObj.Apply(rt.Tuple2[Term, Term]{F1: rs, F2: ref})))
	}

	return disjointnessAssumptions.ToSeq()
}

// ComputeReferenceDisjointnessesExp: def computeReferenceDisjointnessesExp(s: State, ref: ast.Exp): Seq[ast.Exp]
func (u *UtilsPkgObjT) ComputeReferenceDisjointnessesExp(s *State, ref silver.Exp) []silver.Exp {
	refs := rt.NewMutSet[silver.Exp]()
	refSets := rt.NewMutSet[silver.Exp]()
	refSeqs := rt.NewMutSet[silver.Exp]()

	collect := func(e silver.Exp) {
		switch e.Typ().(type) {
		case *silver.RefT:
			if !rt.Equal(e, ref) {
				refs.Add(e)
			}
		case *silver.SetType:
			if rt.Equal(e.Typ().(*silver.SetType).ElementType(), silver.Ref) {
				refSets.Add(e)
			}
		case *silver.SeqType:
			if rt.Equal(e.Typ().(*silver.SeqType).ElementType(), silver.Ref) {
				refSeqs.Add(e)
			}
		}
	}

	/* Collect all Ref/Set[Ref]/Seq[Ref]-typed values from the store */
	for _, p := range s.G().Values().Values() {
		collect(p.F2.Get())
	}

	/* Collect all Ref/Set[Ref]/Seq[Ref]-typed terms from heap chunks */
	for _, c := range s.H().Values() {
		switch ch := c.(type) {
		case *BasicChunk:
			for _, e := range ch.ArgsExp().Get() {
				collect(e)
			}
		case *QuantifiedFieldChunk:
			if ch.SingletonRcvrExp().IsDefined() {
				collect(ch.SingletonRcvrExp().Get())
			}
		}
	}

	disjointnessAssumptions := rt.NewBuffer[silver.Exp]()

	for _, r := range refs.ToSeq() {
		disjointnessAssumptions.Append(silver.NewNeCmp(ref, r, silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	for _, rs := range refSets.ToSeq() {
		disjointnessAssumptions.Append(silver.NewNot(
			silver.NewAnySetContains(ref, rs, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	for _, rs := range refSeqs.ToSeq() {
		disjointnessAssumptions.Append(silver.NewNot(
			silver.NewSeqContains(ref, rs, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}

	return disjointnessAssumptions.ToSeq()
}

// Subterms: def subterms(t: Term): Seq[Term]
func (u *UtilsPkgObjT) Subterms(t Term) []Term {
	switch x := t.(type) {
	case Symbol:
		return nil
	case Literal:
		return nil
	case *MagicWandChunkTerm:
		return nil
	// case op: BinaryOp[Term]: every term class that mixes in BinaryOp[Term]
	case *Plus, *Minus, *Times, *Div, *Mod, *Implies,
		*Iff, *BuiltinEquals, *CustomEquals, *Less, *AtMost, *Greater,
		*AtLeast, *PermTimes, *IntPermTimes, *PermIntDiv, *PermPermDiv, *PermPlus,
		*PermMinus, *PermLess, *PermAtMost, *PermMin, *SeqAppend, *SeqDrop,
		*SeqTake, *SeqAt, *SeqIn, *SeqInTrigger, *SetAdd, *SetUnion,
		*SetIntersection, *SetSubset, *SetDisjoint, *SetDifference, *SetIn, *MultisetAdd,
		*MultisetUnion, *MultisetIntersection, *MultisetSubset, *MultisetDifference, *MultisetCount, *MapLookup,
		*Combine, *MWSFLookup, *MagicWandToken:
		op := t.(interface {
			P0() Term
			P1() Term
		})
		return []Term{op.P0(), op.P1()}
	// case op: UnaryOp[Term]: every term class that mixes in UnaryOp[Term]
	case *Not, *PermNegation, *SeqLength, *SetCardinality, *MultisetCardinality, *MapCardinality,
		*MapDomain, *MapRange, *First, *Second:
		op := t.(interface{ P() Term })
		return []Term{op.P()}
	case *Ite:
		return []Term{x.T0(), x.T1(), x.T2()}
	case *And:
		return x.Ts()
	case *Or:
		return x.Ts()
	case PermLiteral:
		return nil
	case *FractionPerm:
		return []Term{x.N(), x.D()}
	case *IsValidPermVal:
		return []Term{x.t}
	case *IsReadPermVar:
		return []Term{x.V()}
	case Application[Applicable]:
		return x.Args()
	case *SeqRanged:
		return []Term{x.P0(), x.P1()}
	case *SeqSingleton:
		return []Term{x.P()}
	case *SeqUpdate:
		return []Term{x.T0(), x.T1(), x.T2()}
	case *MapUpdate:
		return []Term{x.Base(), x.Key(), x.Value()}
	case *SingletonSet:
		return []Term{x.P()}
	case *SingletonMultiset:
		return []Term{x.P()}
	case *SortWrapper:
		return []Term{x.T()}
	case *Distinct:
		// d.ts.toList: Seq.empty in the source (commented out)
		return []Term{}
	case *Quantification:
		out := []Term{}
		for _, v := range x.Vars() {
			out = append(out, v)
		}
		out = append(out, x.Body())
		for _, trg := range x.Triggers() {
			out = append(out, trg.P()...)
		}
		return out
	case *Let:
		out := []Term{}
		for _, e := range x.Bindings().Entries() {
			out = append(out, e.F1)
		}
		for _, e := range x.Bindings().Entries() {
			out = append(out, e.F2)
		}
		out = append(out, x.Body())
		return out
	case *Domain:
		return []Term{x.Fvf()}
	case *HasDomain:
		return []Term{x.Fvf()}
	case *Lookup:
		return []Term{x.Fvf(), x.At()}
	case *PermLookup:
		return []Term{x.Pm(), x.At()}
	case *PredicateDomain:
		return []Term{x.Psf()}
	case *HasPredicateDomain:
		return []Term{x.Psf()}
	case *PredicateLookup:
		return append([]Term{x.Psf()}, x.Args()...)
	case *PredicatePermLookup:
		return append([]Term{x.Pm()}, x.Args()...)
	case *FieldTrigger:
		return []Term{x.Fvf(), x.At()}
	case *PredicateTrigger:
		return append([]Term{x.Psf()}, x.Args()...)
	case *MagicWandSnapshot:
		return []Term{x.Mwsf()}
	case *HeapLookup:
		return []Term{x.Heap(), x.At()}
	case *HeapUpdate:
		return []Term{x.Heap(), x.At(), x.Value()}
	case *IdenticalOnKnownLocations:
		return []Term{x.OldHeap(), x.NewHeap(), x.Mask()}
	case *GoodMask:
		return []Term{x.Mask()}
	case *GoodFieldMask:
		return []Term{x.Mask()}
	case *SnapToHeap:
		return []Term{x.Snap()}
	case *HeapToSnap:
		return []Term{x.Heap(), x.Mask()}
	case *HeapSingleton:
		return []Term{x.At(), x.Value()}
	case *MergeSingle:
		return []Term{x.Heap(), x.Mask(), x.Value()}
	case *DummyHeap:
		return nil
	case *MaskSum:
		return []Term{x.M1(), x.M2()}
	case *MaskDiff:
		return []Term{x.M1(), x.M2()}
	case *MaskAdd:
		return []Term{x.Mask(), x.At(), x.Addition()}
	case *MergeHeaps:
		return []Term{x.H1(), x.M1(), x.H2(), x.M2()}
	case *HeapsOverlap:
		return []Term{x.H1(), x.M1(), x.H2(), x.M2()}
	}
	panic(rt.NewMatchError(t))
}

// Transform: def transform[T <: Term](term: T, pre, recursive, post): T
//
// @see [[viper.silver.ast.utility.Simplifier.simplify]]
func (u *UtilsPkgObjT) Transform[T Term](term T, pre rt.PF[Term, Term], recursive func(Term) bool, post rt.PF[Term, Term]) Term {
	var goFn func(t Term) Term
	var recurse func(t Term) Term

	goTriggers := func(trigger *Trigger) *Trigger {
		mapped := []Term{}
		for _, t := range trigger.P() {
			mapped = append(mapped, goFn(t))
		}
		return TriggerObj.Apply(mapped)
	}

	recurse = func(term Term) Term {
		switch x := term.(type) {
		case *Var:
			return term
		case Function:
			return term
		case Literal:
			return term
		case *MagicWandChunkTerm:
			return term
		case *Distinct:
			return term
		case *AppHint:
			return term
		case *Quantification:
			vars := make([]*Var, 0, len(x.Vars()))
			for _, v := range x.Vars() {
				vars = append(vars, goFn(v).(*Var))
			}
			triggers := make([]*Trigger, 0, len(x.Triggers()))
			for _, trg := range x.Triggers() {
				triggers = append(triggers, goTriggers(trg))
			}
			return QuantificationObj.Apply6(x.Q(), vars, goFn(x.Body()), triggers, x.Name(), x.IsGlobal(), x.Weight())
		case *Plus:
			return PlusObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *Minus:
			return MinusObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *Times:
			return TimesObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *Div:
			return DivObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *Mod:
			return ModObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *Not:
			return NotObj.Apply(goFn(x.P()))
		case *Or:
			mapped := make([]Term, 0, len(x.Ts()))
			for _, t := range x.Ts() {
				mapped = append(mapped, goFn(t))
			}
			return OrObj.Apply(mapped...)
		case *And:
			mapped := make([]Term, 0, len(x.Ts()))
			for _, t := range x.Ts() {
				mapped = append(mapped, goFn(t))
			}
			return AndObj.Apply(mapped...)
		case *Implies:
			return ImpliesObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *Iff:
			return IffObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *Ite:
			return IteObj.Apply(rt.Tuple3[Term, Term, Term]{F1: goFn(x.T0()), F2: goFn(x.T1()), F3: goFn(x.T2())})
		case *BuiltinEquals:
			t0New := goFn(x.P0())
			t1New := goFn(x.P1())
			/* Rewriting equalities is potentially ambiguous: if the sort of the arguments of a
			 * built-in equality changes from a primitive to a non-primitive sort, e.g. from Int
			 * to Set[E], then users might or might not expect that the built-in equality is
			 * replaced by the sort-specific, custom equality.
			 *
			 * For now, such potentially ambiguous transformations are rejected by the following
			 * assertions.
			 */
			rt.Assert(rt.Equal(t0New.Sort(), x.P0().Sort()), func() string {
				return fmt.Sprintf("Unexpected sort change: from %s to %s", rt.Str(x.P0().Sort()), rt.Str(t0New.Sort()))
			})
			return BuiltinEqualsObj.Apply(rt.Tuple2[Term, Term]{F1: t0New, F2: t1New})
		case *CustomEquals:
			t0New := goFn(x.P0())
			t1New := goFn(x.P1())
			/* See comments for built-in equality.
			 *
			 * Difference here: instead of creating a new CustomEquality instance directly, the
			 * factory method Equals.apply could be used to create, depending on the new sort of the
			 * arguments, either a built-in or a custom equality.
			 */
			rt.Assert(rt.Equal(t0New.Sort(), x.P0().Sort()), func() string {
				return fmt.Sprintf("Unexpected sort change: from %s to %s", rt.Str(x.P0().Sort()), rt.Str(t0New.Sort()))
			})
			return CustomEqualsObj.Apply(rt.Tuple2[Term, Term]{F1: t0New, F2: t1New})
		case *Less:
			return LessObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *AtMost:
			return AtMostObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *Greater:
			return GreaterObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *AtLeast:
			return AtLeastObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case PermLiteral:
			return term
		case *FractionPerm:
			return FractionPermObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.N()), F2: goFn(x.D())})
		case *IsValidPermVal:
			return IsValidPermValObj.Apply(goFn(x.t))
		case *IsReadPermVar:
			return IsReadPermVarObj.Apply(goFn(x.V()).(*Var))
		case *PermTimes:
			return PermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *IntPermTimes:
			return IntPermTimesObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *PermIntDiv:
			return PermIntDivObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *PermPermDiv:
			return PermPermDivObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *PermPlus:
			return PermPlusObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *PermMinus:
			return PermMinusObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *PermLess:
			return PermLessObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *PermAtMost:
			return PermAtMostObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *PermMin:
			return PermMinObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *App:
			args := make([]Term, 0, len(x.Args()))
			for _, a := range x.Args() {
				args = append(args, goFn(a))
			}
			return AppObj.Apply2(x.Applicable(), args)
		case *SeqRanged:
			return SeqRangedObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SeqSingleton:
			return SeqSingletonObj.Apply(goFn(x.P()))
		case *SeqAppend:
			return SeqAppendObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SeqDrop:
			return SeqDropObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SeqTake:
			return SeqTakeObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SeqLength:
			return SeqLengthObj.Apply(goFn(x.P()))
		case *SeqAt:
			return SeqAtObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SeqIn:
			return SeqInObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SeqInTrigger:
			return SeqInTriggerObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SeqUpdate:
			return SeqUpdateObj.Apply(rt.Tuple3[Term, Term, Term]{F1: goFn(x.T0()), F2: goFn(x.T1()), F3: goFn(x.T2())})
		case *SingletonSet:
			return SingletonSetObj.Apply(goFn(x.P()))
		case *SetAdd:
			return SetAddObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SetUnion:
			return SetUnionObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SetIntersection:
			return SetIntersectionObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SetSubset:
			return SetSubsetObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SetDifference:
			return SetDifferenceObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SetIn:
			return SetInObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SetCardinality:
			return SetCardinalityObj.Apply(goFn(x.P()))
		case *SetDisjoint:
			return SetDisjointObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *SingletonMultiset:
			return SingletonMultisetObj.Apply(goFn(x.P()))
		case *MultisetUnion:
			return MultisetUnionObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *MultisetIntersection:
			return MultisetIntersectionObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *MultisetSubset:
			return MultisetSubsetObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *MultisetDifference:
			return MultisetDifferenceObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *MultisetCardinality:
			return MultisetCardinalityObj.Apply(goFn(x.P()))
		case *MultisetCount:
			return MultisetCountObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *MultisetAdd:
			return MultisetAddObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *MapLookup:
			return MapLookupObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *MapCardinality:
			return MapCardinalityObj.Apply(goFn(x.P()))
		case *MapUpdate:
			return MapUpdateObj.Apply(rt.Tuple3[Term, Term, Term]{F1: goFn(x.Base()), F2: goFn(x.Key()), F3: goFn(x.Value())})
		case *MapDomain:
			return MapDomainObj.Apply(goFn(x.P()))
		case *MapRange:
			return MapRangeObj.Apply(goFn(x.P()))
		case *MagicWandSnapshot:
			return MagicWandSnapshotObj.Apply(goFn(x.Mwsf()))
		case *MWSFLookup:
			return MWSFLookupObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.Mwsf()), F2: goFn(x.Snap())})
		case *MagicWandToken:
			return MagicWandTokenObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.Mwsf()), F2: goFn(x.SnapLhs())})
		case *Combine:
			return CombineObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.P0()), F2: goFn(x.P1())})
		case *First:
			return FirstObj.Apply(goFn(x.P()))
		case *Second:
			return SecondObj.Apply(goFn(x.P()))
		case *SortWrapper:
			return SortWrapperObj.Apply(rt.Tuple2[Term, Sort]{F1: goFn(x.T()), F2: x.To()})
		// case Distinct(ts) => Distinct(ts map go)  -- commented out in the source
		case *Let:
			m := rt.EmptyMap[*Var, Term]()
			for _, e := range x.Bindings().Entries() {
				m = m.Updated(goFn(e.F1).(*Var), goFn(e.F2))
			}
			return LetObj.Apply(rt.Tuple2[rt.Map[*Var, Term], Term]{F1: m, F2: goFn(x.Body())})
		case *Domain:
			return DomainObj.Apply(rt.Tuple2[string, Term]{F1: x.Field(), F2: goFn(x.Fvf())})
		case *HasDomain:
			return HasDomainObj.Apply(rt.Tuple3[string, Term, bool]{F1: x.Field(), F2: goFn(x.Fvf()), F3: x.IsGlobal()})
		case *Lookup:
			return LookupObj.Apply(rt.Tuple3[string, Term, Term]{F1: x.Field(), F2: goFn(x.Fvf()), F3: goFn(x.At())})
		case *PermLookup:
			return PermLookupObj.Apply(rt.Tuple3[string, Term, Term]{F1: x.Field(), F2: goFn(x.Pm()), F3: goFn(x.At())})
		case *FieldTrigger:
			return FieldTriggerObj.Apply(rt.Tuple3[string, Term, Term]{F1: x.Field(), F2: goFn(x.Fvf()), F3: goFn(x.At())})
		case *PredicateDomain:
			return PredicateDomainObj.Apply(rt.Tuple2[string, Term]{F1: x.Predname(), F2: goFn(x.Psf())})
		case *HasPredicateDomain:
			return HasPredicateDomainObj.Apply(rt.Tuple3[string, Term, bool]{F1: x.Predname(), F2: goFn(x.Psf()), F3: x.IsGlobal()})
		case *PredicateLookup:
			args := make([]Term, 0, len(x.Args()))
			for _, a := range x.Args() {
				args = append(args, goFn(a))
			}
			return PredicateLookupObj.Apply(rt.Tuple3[string, Term, []Term]{F1: x.Predname(), F2: goFn(x.Psf()), F3: args})
		case *PredicatePermLookup:
			args := make([]Term, 0, len(x.Args()))
			for _, a := range x.Args() {
				args = append(args, goFn(a))
			}
			return PredicatePermLookupObj.Apply(rt.Tuple3[string, Term, []Term]{F1: x.Predname(), F2: goFn(x.Pm()), F3: args})
		case *PredicateTrigger:
			args := make([]Term, 0, len(x.Args()))
			for _, a := range x.Args() {
				args = append(args, goFn(a))
			}
			return PredicateTriggerObj.Apply(rt.Tuple3[string, Term, []Term]{F1: x.Predname(), F2: goFn(x.Psf()), F3: args})
		case *HeapLookup:
			return HeapLookupObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.Heap()), F2: goFn(x.At())})
		case *HeapUpdate:
			return HeapUpdateObj.Apply(rt.Tuple3[Term, Term, Term]{F1: goFn(x.Heap()), F2: goFn(x.At()), F3: goFn(x.Value())})
		case *ZeroMaskT:
			return ZeroMask
		case *PredZeroMaskT:
			return PredZeroMask
		case *MaskSum:
			return MaskSumObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.M1()), F2: goFn(x.M2())})
		case *MaskAdd:
			return MaskAddObj.Apply(rt.Tuple3[Term, Term, Term]{F1: goFn(x.Mask()), F2: goFn(x.At()), F3: goFn(x.Addition())})
		case *MaskDiff:
			return MaskDiffObj.Apply(rt.Tuple2[Term, Term]{F1: goFn(x.M1()), F2: goFn(x.M2())})
		case *SnapToHeap:
			return SnapToHeapObj.Apply(rt.Tuple3[Term, any, Sort]{F1: goFn(x.Snap()), F2: x.R(), F3: x.Sort()})
		case *HeapSingleton:
			return HeapSingletonObj.Apply(rt.Tuple3[Term, Term, Sort]{F1: goFn(x.At()), F2: goFn(x.Value()), F3: x.Sort()})
		case *HeapToSnap:
			return HeapToSnapObj.Apply(rt.Tuple3[Term, Term, any]{F1: goFn(x.Heap()), F2: goFn(x.Mask()), F3: x.R()})
		case *MergeHeaps:
			return MergeHeapsObj.Apply(rt.Tuple4[Term, Term, Term, Term]{F1: goFn(x.H1()), F2: goFn(x.M1()), F3: goFn(x.H2()), F4: goFn(x.M2())})
		case *MergeSingle:
			return MergeSingleObj.Apply(rt.Tuple4[Term, Term, Term, Term]{F1: goFn(x.Heap()), F2: goFn(x.Mask()), F3: goFn(x.Location()), F4: goFn(x.Value())})
		case *IdenticalOnKnownLocations:
			return IdenticalOnKnownLocationsObj.Apply(rt.Tuple3[Term, Term, Term]{F1: goFn(x.OldHeap()), F2: goFn(x.NewHeap()), F3: goFn(x.Mask())})
		case *GoodMask:
			return GoodMaskObj.Apply(goFn(x.Mask()))
		case *GoodFieldMask:
			return GoodFieldMaskObj.Apply(rt.Tuple2[Term, bool]{F1: goFn(x.Mask()), F2: x.Upper()})
		case *DummyHeap:
			return term
		case *PermNegation:
			return PermNegationObj.Apply(goFn(x.P()))
		}
		panic(rt.NewMatchError(term))
	}

	goFn = func(t Term) Term {
		return u.Transform(t, pre, recursive, post)
	}

	beforeRecursion := applyOrElse(term, pre)
	if recursive(term) {
		return applyOrElse(recurse(beforeRecursion), post)
	}
	return applyOrElse(beforeRecursion, post)
}

// applyOrElse applies a PartialFunction, returning the input when it is not defined.
func applyOrElse(term Term, pf rt.PF[Term, Term]) Term {
	if pf == nil {
		return term
	}
	if v, ok := pf(term); ok {
		return v
	}
	return term
}
