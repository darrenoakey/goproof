// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silicon src/main/scala/rules/MaskHeapSupporter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// MaskHeapSupporterT: object maskHeapSupporter extends SymbolicExecutionRules with StatefulComponent with HeapSupportRules
type MaskHeapSupporterT struct {
 sourceMask *sourceMaskHeapOwner
 sourceNativeAccess bool
	SymbolicExecutionRulesBase
	assumeGoodMask    bool
	simplifyOnConsume rt.Lazy[bool]
	resCache          *rt.MutMap[[]silver.Exp, []any]
}

var MaskHeapSupporter = newMaskHeapSupporterT()

func newMaskHeapSupporterT() *MaskHeapSupporterT {
	x := &MaskHeapSupporterT{}
	x.InitSelf(x)
	x.InitSymbolicExecutionRules()
	x.assumeGoodMask = true
	x.resCache = rt.NewMutMap[[]silver.Exp, []any]()
	return x
}

func (*MaskHeapSupporterT) Is_HeapSupportRules() {}

// AssumeGoodMask: val assumeGoodMask = true
func (mhs *MaskHeapSupporterT) AssumeGoodMask() bool { if mhs.sourceMask!=nil{if !sourceMaskHeapKnown(mhs){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected maskHeapSupporter field held"})};return mhs.sourceMask.assumeGoodMask};mhs.requireOrdinarySourceMask();return mhs.assumeGoodMask }

// SimplifyOnConsume: lazy val simplifyOnConsume: Boolean = Verifier.config.simplifyOnConsume()
func (mhs *MaskHeapSupporterT) SimplifyOnConsume() bool { mhs.requireOrdinarySourceMask();
	return mhs.simplifyOnConsume.Get(func() bool { return VerifierObj.Config().SimplifyOnConsume().Apply() })
}

// ResCache: val resCache = mutable.HashMap[Seq[ast.Exp], Seq[Any]]()
func (mhs *MaskHeapSupporterT) ResCache() *rt.MutMap[[]silver.Exp, []any] { mhs.requireOrdinarySourceMask(); return mhs.resCache }

func (mhs *MaskHeapSupporterT) Start() {if mhs.sourceMask!=nil{if !sourceMaskHeapKnown(mhs){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected maskHeapSupporter owner held"})};return};mhs.requireOrdinarySourceMask()}
func (mhs *MaskHeapSupporterT) Stop() {if mhs.sourceMask!=nil{if !sourceMaskHeapKnown(mhs){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected maskHeapSupporter owner held"})};return};mhs.requireOrdinarySourceMask()}
func (mhs *MaskHeapSupporterT) Reset() {
 if mhs.sourceMask!=nil{if !sourceMaskHeapKnown(mhs){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected maskHeapSupporter reset held"})};mhs.sourceMask.cache.Clear();return};mhs.requireOrdinarySourceMask()
	mhs.resCache.Clear()
}

// maskHeapResourceName is the match shared by r1Name and r2Name in getResourceSeq.
func maskHeapResourceName(r any) string {
	switch x := r.(type) {
	case *silver.Field:
		return x.Name()
	case *silver.Predicate:
		return x.Name()
	case *MagicWandIdentifier:
		return x.String()
	}
	panic(rt.NewMatchError(r))
}

// maskHeapZeroMaskFor is `if (resource.isInstanceOf[ast.Field]) ZeroMask else PredZeroMask`.
func maskHeapZeroMaskFor(resource any) Term {
	if _, isField := resource.(*silver.Field); isField {
		return ZeroMask
	}
	return PredZeroMask
}

func (mhs *MaskHeapSupporterT) GetResourceSeq(tlcs []silver.Exp, program *silver.Program) []any { mhs.requireOrdinarySourceMask();
	key := tlcs
	current := mhs.resCache.Get(key)
	if current.IsDefined() {
		return current.Get()
	}
	collected := rt.FlatMap(tlcs, func(tlc silver.Exp) []any {
		return silver.Node_ShallowCollect[any](tlc, func(n silver.Node) (any, bool) {
			switch x := n.(type) {
			case *silver.PredicateAccessPredicate:
				return x.Loc().(*silver.PredicateAccess).Loc(program), true
			case *silver.FieldAccessPredicate:
				return x.Loc().(*silver.FieldAccess).Loc(program), true
			case *silver.MagicWand:
				return MagicWandIdentifierObj.Apply(x, program), true
			}
			return nil, false
		})
	})
	resources := rt.SortWith(rt.Distinct(collected), func(r1 any, r2 any) bool {
		r1Name := maskHeapResourceName(r1)
		r2Name := maskHeapResourceName(r2)
		return r1Name < r2Name
	})
	mhs.resCache.Put(key, resources)
	return resources
}

func (mhs *MaskHeapSupporterT) MergePreservingFirstOrder(fst rt.Map[any, Term], snd rt.Map[any, Term]) rt.Map[any, Term] { mhs.requireOrdinarySourceMask();
	if fst.IsEmpty() {
		return snd
	}
	if snd.IsEmpty() {
		return fst
	}

	merged := rt.NewMutMap[any, Term]()
	for _, kv := range fst.Entries() {
		merged.Put(kv.F1, kv.F2)
	}
	for _, kv := range snd.Entries() {
		k, v := kv.F1, kv.F2
		if merged.Contains(k) {
			merged.Put(k, MaskSumObj.Apply(rt.T2[Term, Term](merged.Apply(k), v)))
		} else {
			merged.Put(k, v)
		}
	}
	return merged.ToMap()
}

func (mhs *MaskHeapSupporterT) FindMaskHeapChunk(h Heap, r any) *BasicMaskHeapChunk { mhs.requireOrdinarySourceMask();
	return mhs.FindMaskHeapChunkOptionally(h, r).Get()
}

func (mhs *MaskHeapSupporterT) FindMaskHeapChunkOptionally(h Heap, r any) rt.Option[*BasicMaskHeapChunk] { mhs.requireOrdinarySourceMask();
	return rt.Find(h.Values(), func(c Chunk) bool {
		return rt.Equal(c.(MaskHeapChunk).Resource(), r)
	}).Map(func(c Chunk) *BasicMaskHeapChunk { return c.(*BasicMaskHeapChunk) })
}

func (mhs *MaskHeapSupporterT) FindOrCreateMaskHeapChunk(h Heap, res any, s *State, v Verifier) (Heap, *BasicMaskHeapChunk) { mhs.requireOrdinarySourceMask();
	found := rt.Find(h.Values(), func(c Chunk) bool {
		return rt.Equal(c.(MaskHeapChunk).Resource(), res)
	})
	if ch, ok := found.Unpack(); ok {
		if c, isBasic := ch.(*BasicMaskHeapChunk); isBasic {
			return h, c
		}
		panic(rt.NewMatchError(found))
	}
	switch mwi := res.(type) {
	case *MagicWandIdentifier:
		heapSort := WandHeapSort
		newHeap := v.Decider().Fresh("mwHeap", heapSort, OptionWhenDeciderDecider(mhs.DebugOn(), func() silver.PType { return silver.NewPUnknown() }))
		newChunk := NewBasicMaskHeapChunk(MagicWandID, mwi, PredZeroMask, newHeap)
		return h.Plus(newChunk), newChunk
	}
	panic(rt.NewMatchError(res))
}

func (mhs *MaskHeapSupporterT) MergeWandHeaps(h Heap, newH Heap, v Verifier, s rt.Option[*State], analysisInfos AnalysisInfos) Heap { mhs.requireOrdinarySourceMask();
	resourceOf := func(c Chunk) any { return c.(*BasicMaskHeapChunk).Resource() }
	resources := rt.Distinct(rt.Concat(rt.Map1(h.Values(), resourceOf), rt.Map1(newH.Values(), resourceOf)))

	mergedChunks := rt.Map1(resources, func(r any) Chunk {
		oldChunk := mhs.FindMaskHeapChunkOptionally(h, r)
		newChunk := mhs.FindMaskHeapChunkOptionally(newH, r)
		c1, hasOld := oldChunk.Unpack()
		c2, hasNew := newChunk.Unpack()
		switch {
		case hasOld && hasNew:
			newMask := MaskSumObj.Apply(rt.T2[Term, Term](c1.Mask(), c2.Mask()))
			newHeap := v.Decider().CreateAlias(MergeHeapsObj.Apply(rt.T4[Term, Term, Term, Term](c1.Heap(), c1.Mask(), c2.Heap(), c2.Mask())), s.Get())
			if _, isField := r.(*silver.Field); isField && s.IsDefined() && s.Get().MayAssumeUpperBounds() {
				if !rt.Equal(newMask, c1.Mask()) && !rt.Equal(newMask, c2.Mask()) {
					v.Decider().Assume2(mhs.UpperBoundAssertion(newMask, v),
						OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp {
							return DebugExpObj.CreateInstance4("Upper bound assertion for merged field mask")
						}), analysisInfos)
				}
			}
			return c1.Copy2(newMask, newHeap)
		case hasOld:
			return c1
		case hasNew:
			return c2
		}
		panic(rt.NewMatchError(rt.T2(oldChunk, newChunk)))
	})

	mergedHeap := HeapObj.Apply2(mergedChunks)
	return mergedHeap
}

func (mhs *MaskHeapSupporterT) ConvertFromSnapshot(as []silver.Exp, snap Term, s *State, v Verifier) rt.Map[any, Term] { mhs.requireOrdinarySourceMask();
	resources := mhs.GetResourceSeq(as, s.Program())
	return mhs.ConvertFromSnapshot2(snap, resources, s, v)
}

func (mhs *MaskHeapSupporterT) ConvertFromSnapshot2(snap Term, resources []any, s *State, v Verifier) rt.Map[any, Term] { mhs.requireOrdinarySourceMask();
	snapParts := FromSnapTree.Apply2(snap, len(resources))
	heapParts := rt.Map1(rt.Zip(snapParts, resources), func(tpl rt.Tuple2[Term, any]) rt.Tuple2[any, Term] {
		if hts, ok := tpl.F1.(*HeapToSnap); ok {
			return rt.T2[any, Term](tpl.F2, hts.Mask())
		}
		// Upstream has two cases with the same result here: `case terms.Unit` and `case _`.
		return rt.T2[any, Term](tpl.F2, maskHeapZeroMaskFor(tpl.F2))
	})
	return rt.MapOf(heapParts...)
}

func (mhs *MaskHeapSupporterT) ConvertToSnapshot(masks rt.Map[any, Term], resources []any, h Heap, s *State, d Decider) Term { mhs.requireOrdinarySourceMask();
	snapTerms := rt.Map1(resources, func(r any) Term {
		chunk := mhs.FindMaskHeapChunkOptionally(h, r)
		if chunk.IsEmpty() {
			return UnitObj
		} else if _, isDummy := chunk.Get().Heap().(*DummyHeap); isDummy {
			return UnitObj
		}
		return d.CreateAlias(HeapToSnapObj.Apply(rt.T3[Term, Term, any](chunk.Get().Heap(), masks.Apply(r), r)), s)
	})
	return ToSnapTree.Apply(snapTerms)
}

func (mhs *MaskHeapSupporterT) UpperBoundAssertion(mask Term, v Verifier) Term { mhs.requireOrdinarySourceMask();
	receivers := rt.NewMutSet[Term]()
	masks := rt.NewMutSet[Term]()

	var traverse func(mask Term)
	traverse = func(mask Term) {
		switch t := mask.(type) {
		case *MaskAdd:
			receivers.Add(t.At())
			traverse(t.Mask())
		case *MaskSum:
			traverse(t.M1())
			traverse(t.M2())
		case *MaskDiff:
			masks.Add(t.M2())
			traverse(t.M1())
		case *ZeroMaskT:
		case *PredZeroMaskT:
		default:
			masks.Add(mask)
		}
	}

	traverse(mask)

	individualAssumes := AndObj.Apply2(rt.Distinct(rt.Map1(receivers.ToSeq(), func(r Term) Term {
		return PermAtMostObj.Apply(rt.T2[Term, Term](HeapLookupObj.Apply(rt.T2[Term, Term](mask, r)), FullPerm))
	})))
	qvar := v.Decider().Fresh3(Ref, OptionWhenDeciderDecider(mhs.DebugOn(), func() silver.PType { return silver.NewPUnknown() }))
	allMasks := rt.Distinct(rt.Append(masks.ToSeq(), mask))
	triggers := rt.Distinct(rt.Map1(allMasks, func(m Term) *Trigger {
		return TriggerObj.Apply2(HeapLookupObj.Apply(rt.T2[Term, Term](m, qvar)))
	}))
	maskAssume := Forall.Apply4(qvar, PermAtMostObj.Apply(rt.T2[Term, Term](HeapLookupObj.Apply(rt.T2[Term, Term](mask, qvar)), FullPerm)), triggers)
	return AndObj.Apply(individualAssumes, maskAssume)
}

func (mhs *MaskHeapSupporterT) RemoveSingleAdd(origMask Term, at Term, amount Term, s *State, v Verifier, analysisInfos AnalysisInfos) Term { mhs.requireOrdinarySourceMask();
	if !mhs.SimplifyOnConsume() {
		return v.Decider().CreateAlias(MaskAddObj.Apply(rt.T3[Term, Term, Term](origMask, at, PermNegationObj.Apply(amount))), s)
	}

	termAdditions := rt.NewMutMap[Term, Term]()
	termRemovals := rt.NewMutMap[Term, Term]()
	maskAdditions := rt.NewMutSet[Term]()
	maskRemovals := rt.NewMutSet[Term]()

	remainingAmount := amount
	done := false

	var traverse func(mask Term)
	traverse = func(mask Term) {
		switch t := mask.(type) {
		case *MaskAdd:
			if neg, ok := t.Addition().(*PermNegation); ok {
				termRemovals.Put(t.At(), neg.P())
				traverse(t.Mask())
			} else {
				termAdditions.Put(t.At(), t.Addition())
				traverse(t.Mask())
			}
		case *MaskSum:
			traverse(t.M1())
			traverse(t.M2())
		case *MaskDiff:
			maskRemovals.Add(t.M2())
			traverse(t.M1())
		case *ZeroMaskT:
		case *PredZeroMaskT:
		default:
			maskAdditions.Add(mask)
		}
	}
	traverse(origMask)

	syntacticAdditions := termAdditions.ToMap().Filter(func(r Term, _ Term) bool { return rt.Equal(r, at) })
	directMatch := syntacticAdditions.Find(func(_ Term, add Term) bool { return rt.Equal(add, amount) })

	toReplace := rt.NewMutMap[rt.Tuple2[Term, Term], Term]()
	if directMatch.IsDefined() {
		remainingAmount = NoPerm
		toReplace.Put(directMatch.Get(), NoPerm)
	} else {
		// Upstream compares the *amount* (`_._2`) with `at` in the filterNot below; kept as is.
		additions := rt.Distinct(syntacticAdditions.PlusPlus(
			termAdditions.ToMap().Filter(func(_ Term, add Term) bool { return !rt.Equal(add, at) })).Entries())
		result := rt.NewBuffer[rt.Tuple2[rt.Tuple2[Term, Term], Term]]()
		for _, addition := range additions {
			r, add := addition.F1, addition.F2
			if !done {
				if v.Decider().Check(at.EqEqEq(r), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
					toTake := PermMinObj.Apply(rt.T2[Term, Term](add, remainingAmount))
					remainingAmount = PermMinusObj.Apply(rt.T2[Term, Term](remainingAmount, toTake))
					chunkLeft := PermMinusObj.Apply(rt.T2[Term, Term](add, toTake))
					result.Append(rt.T2[rt.Tuple2[Term, Term], Term](rt.T2[Term, Term](r, add), chunkLeft))

					if v.Decider().Check(remainingAmount.EqEqEq(NoPerm), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
						done = true
					}
				}
			}
		}
		toReplace.PutAll(result.ToSeq())
	}

	if toReplace.NonEmpty() {
		var replace func(mask Term) Term
		replace = func(mask Term) Term {
			if toReplace.IsEmpty() {
				return mask
			}
			switch t := mask.(type) {
			case *MaskAdd:
				key := rt.T2[Term, Term](t.At(), t.Addition())
				if toReplace.Contains(key) {
					newVal := toReplace.Apply(key)
					toReplace.Remove(key)
					return v.Decider().CreateAlias(MaskAddObj.Apply(rt.T3[Term, Term, Term](replace(t.Mask()), t.At(), newVal)), s)
				}
				return MaskAddObj.Apply(rt.T3[Term, Term, Term](replace(t.Mask()), t.At(), t.Addition()))
			case *MaskSum:
				m1 := replace(t.M1())
				m2 := replace(t.M2())
				return MaskSumObj.Apply(rt.T2[Term, Term](m1, m2))
			case *MaskDiff:
				return MaskDiffObj.Apply(rt.T2[Term, Term](replace(t.M1()), t.M2()))
			case *ZeroMaskT:
				return mask
			case *PredZeroMaskT:
				return mask
			}
			return mask
		}
		replaced := replace(origMask)
		res := MaskAddObj.Apply(rt.T3[Term, Term, Term](replaced, at, PermNegationObj.Apply(remainingAmount)))
		return res
	}
	return v.Decider().CreateAlias(MaskAddObj.Apply(rt.T3[Term, Term, Term](origMask, at, PermNegationObj.Apply(amount))), s)
}

func (mhs *MaskHeapSupporterT) SubtractMask(origMask Term, removedMask Term, resource any, program *silver.Program, v Verifier, analysisInfos AnalysisInfos) Term { mhs.requireOrdinarySourceMask();
	if !mhs.SimplifyOnConsume() {
		return MaskDiffObj.Apply(rt.T2[Term, Term](origMask, removedMask))
	}

	termAdditions := rt.NewMutMap[Term, Term]()
	termRemovals := rt.NewMutMap[Term, Term]()
	maskAdditions := rt.NewMutSet[Term]()
	maskRemovals := rt.NewMutSet[Term]()

	done := false
	foundTerm := rt.None[Term]()

	var traverse func(mask Term)
	traverse = func(mask Term) {
		switch t := mask.(type) {
		case *MaskAdd:
			if neg, ok := t.Addition().(*PermNegation); ok {
				termRemovals.Put(t.At(), neg.P())
				traverse(t.Mask())
			} else {
				termAdditions.Put(t.At(), t.Addition())
				traverse(t.Mask())
			}
		case *MaskSum:
			traverse(t.M1())
			traverse(t.M2())
		case *MaskDiff:
			maskRemovals.Add(t.M2())
			traverse(t.M1())
		case *ZeroMaskT:
		case *PredZeroMaskT:
		default:
			maskAdditions.Add(mask)
		}
	}

	traverse(origMask)

	foundTerm = rt.Find(maskAdditions.ToSeq(), func(t Term) bool { return rt.Equal(t, removedMask) })

	if !foundTerm.IsDefined() {
		additions := rt.Distinct(maskAdditions.ToSeq())

		var argSorts []Sort
		switch r := resource.(type) {
		case *silver.Field:
			argSorts = []Sort{Ref}
		case *silver.Predicate:
			argSorts = rt.Map1(r.FormalArgs(), func(l silver.AnyLocalVarDecl) Sort { return v.SymbolConverter().ToSort(l.Typ()) })
		case *MagicWandIdentifier:
			argSorts = rt.Map1(r.GhostFreeWand().SubexpressionsToEvaluate(program), func(e silver.Exp) Sort { return v.SymbolConverter().ToSort(e.Typ()) })
		default:
			panic(rt.NewMatchError(resource))
		}
		args := rt.Map1(rt.ZipWithIndex(argSorts), func(s rt.Tuple2[Sort, int]) *Var {
			return VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply(fmt.Sprintf("arg_v%d", s.F2)), s.F1, false))
		})
		var argTerm Term
		if _, isField := resource.(*silver.Field); isField {
			argTerm = args[0]
		} else {
			argTerm = ToSnapTree.Apply(rt.Up[Term](args))
		}
		removedMaskLookup := HeapLookupObj.Apply(rt.T2[Term, Term](removedMask, argTerm))

		for _, add := range additions {
			if !done {
				equality := Forall.Apply7(args, HeapLookupObj.Apply(rt.T2[Term, Term](add, argTerm)).EqEqEq(removedMaskLookup), TriggerObj.Apply2(removedMaskLookup))
				if v.Decider().Check(equality, 0, analysisInfos) {
					foundTerm = rt.Some[Term](add)
					done = true
				}
			}
		}
	}

	if foundTerm.IsDefined() {
		var replace func(mask Term) Term
		replace = func(mask Term) Term {
			if foundTerm.IsEmpty() {
				return mask
			}
			switch t := mask.(type) {
			case *MaskAdd:
				return MaskAddObj.Apply(rt.T3[Term, Term, Term](replace(t.Mask()), t.At(), t.Addition()))
			case *MaskSum:
				if rt.Equal(t.M1(), foundTerm.Get()) {
					foundTerm = rt.None[Term]()
					return t.M2()
				}
				if rt.Equal(t.M2(), foundTerm.Get()) {
					foundTerm = rt.None[Term]()
					return t.M1()
				}
				m1 := replace(t.M1())
				m2 := replace(t.M2())
				return MaskSumObj.Apply(rt.T2[Term, Term](m1, m2))
			case *MaskDiff:
				return MaskDiffObj.Apply(rt.T2[Term, Term](replace(t.M1()), t.M2()))
			case *ZeroMaskT:
				return mask
			case *PredZeroMaskT:
				return mask
			}
			if rt.Equal(mask, foundTerm.Get()) {
				foundTerm = rt.None[Term]()
				if rt.Equal(origMask.Sort(), MaskSort) {
					return ZeroMask
				}
				return PredZeroMask
			}
			return mask
		}
		replaced := replace(origMask)
		return replaced
	}
	return MaskDiffObj.Apply(rt.T2[Term, Term](origMask, removedMask))
}

func (mhs *MaskHeapSupporterT) ConsumeSingleLocation(s *State,
	h Heap,
	codomainQVars []*Var, /* rs := r_1, ..., r_m */
	arguments []Term, // es := e_1, ..., e_n
	argumentsExp rt.Option[[]silver.Exp],
	resourceAccess silver.ResourceAccess,
	permissions Term, /* p */
	permissionsExp rt.Option[silver.Exp],
	pve silver.PartialVerificationError,
	returnSnap bool,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	resource := resourceAccess.Res(s.Program())

	var resourceToFind any
	if mw, ok := resource.(*silver.MagicWand); ok {
		resourceToFind = MagicWandIdentifierObj.Apply(mw, s.Program())
	} else {
		resourceToFind = resource
	}

	var argTerm Term
	switch resource.(type) {
	case *silver.Field:
		argTerm = arguments[0]
	case *silver.Predicate:
		argTerm = ToSnapTree.Apply(arguments)
	case *silver.MagicWand:
		argTerm = ToSnapTree.Apply(arguments)
	default:
		panic(rt.NewMatchError(resource))
	}

	if s.ExhaleExt() {
		var failure *Failure
		switch acc := resourceAccess.(type) {
		case silver.LocationAccess:
			failure = mhs.CreateFailure3(pve.DueTo(silver.NewInsufficientPermission(acc)), v, s, "single QP consume inside package")
		case *silver.MagicWand:
			failure = mhs.CreateFailure3(pve.DueTo(silver.NewMagicWandChunkNotFound(acc)), v, s, "single QP consume inside package")
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Found resource %s, which is not yet supported as a quantified resource.", rt.Str(resourceAccess))))
		}
		return MagicWandSupporter_Transfer[*BasicMaskHeapChunk](MagicWandSupporter, s, permissions, permissionsExp, failure, []*Var{}, v, analysisInfos,
			func(s1 *State, h1a Heap, rPerm Term, rPermExp rt.Option[silver.Exp], v1 Verifier) rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[*BasicMaskHeapChunk]] {
				var h1 Heap
				var resChunk *BasicMaskHeapChunk
				switch r := resourceToFind.(type) {
				case *MagicWandIdentifier:
					h1, resChunk = mhs.FindOrCreateMaskHeapChunk(h1a, r, s1, v1)
				case silver.Resource:
					h1, resChunk = h1a, mhs.FindMaskHeapChunk(h1a, r)
				default:
					panic(rt.NewMatchError(resourceToFind))
				}

				consumeExact := Utils.ConsumeExactRead(rPerm, s1.ConstrainableARPs())

				maskValue := HeapLookupObj.Apply(rt.T2[Term, Term](resChunk.Mask(), argTerm))

				var hasAll Term
				if consumeExact {
					hasAll = AtLeastObj.Apply(rt.T2[Term, Term](maskValue, rPerm))
				} else {
					hasAll = GreaterObj.Apply(rt.T2[Term, Term](maskValue, NoPerm))
				}
				hasNone := AtMostObj.Apply(rt.T2[Term, Term](maskValue, NoPerm))

				if !v.Decider().Check(hasNone, VerifierObj.Config().SplitTimeout().Apply(), analysisInfos) {
					if !consumeExact {
						// constrain wildcard
						v.Decider().Assume2(PermLessObj.Apply(rt.T2[Term, Term](rPerm, maskValue)),
							OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp {
								return DebugExpObj.CreateInstance4("Constrain wildcard permission")
							}), analysisInfos)
					}
					taken := PermMinObj.Apply(rt.T2[Term, Term](maskValue, rPerm))
					var newMask Term
					if s.AssertReadAccessOnly() {
						newMask = resChunk.Mask()
					} else {
						added := v1.Decider().CreateAlias(MaskAddObj.Apply(rt.T3[Term, Term, Term](resChunk.Mask(), argTerm, PermNegationObj.Apply(taken))), s1)
						newMask = added
						// case MaskAdd(resChunk.mask, argTerm, PermNegation(taken)): the mask is compared, argTerm and taken are bound afresh.
						if ma, ok := added.(*MaskAdd); ok && rt.Equal(ma.Mask(), resChunk.Mask()) {
							if neg, ok := ma.Addition().(*PermNegation); ok {
								newMask = mhs.RemoveSingleAdd(resChunk.Mask(), ma.At(), neg.P(), s, v, analysisInfos)
							}
						}
					}

					remainingChunk := resChunk.Copy2(newMask, resChunk.Heap())
					consumedChunk := resChunk.Copy2(v1.Decider().CreateAlias(MaskAddObj.Apply(rt.T3[Term, Term, Term](maskHeapZeroMaskFor(resourceToFind), argTerm, taken)), s1), resChunk.Heap())
					if v.Decider().Check(hasAll, 0, analysisInfos) {
						return rt.T4[ConsumptionResult, *State, Heap, rt.Option[*BasicMaskHeapChunk]](
							NewComplete(), s1, h1.Minus(resChunk).Plus(remainingChunk), rt.Some(consumedChunk))
					}
					return rt.T4[ConsumptionResult, *State, Heap, rt.Option[*BasicMaskHeapChunk]](
						NewIncomplete(PermMinusObj.Apply(rt.T2[Term, Term](rPerm, taken)), rt.None[silver.Exp]()), s1, h1.Minus(resChunk).Plus(remainingChunk), rt.Some(consumedChunk))
				}
				remaining := rPerm
				return rt.T4[ConsumptionResult, *State, Heap, rt.Option[*BasicMaskHeapChunk]](
					NewIncomplete(remaining, rt.None[silver.Exp]()), s1, h1, rt.None[*BasicMaskHeapChunk]())
			},
			func(s4 *State, chs []*BasicMaskHeapChunk, v2 Verifier) VerificationResult {
				switch {
				case len(chs) != 0 && returnSnap:
					/* The permissions may have been taken from several heaps; the consumed mask is
					 * the sum of the individual heaps' consumed masks. */
					consumedMask := rt.ReduceLeft(rt.Map1(chs, func(ch *BasicMaskHeapChunk) Term { return ch.Mask() }),
						func(m1 Term, m2 Term) Term { return MaskSumObj.Apply(rt.T2[Term, Term](m1, m2)) })
					snap := MaskMapTermObj.Apply(rt.MapOf(rt.T2[any, Term](resourceToFind, consumedMask)))
					return Q(s4, s4.H(), rt.Some[Term](snap), v2)
				case len(chs) != 0:
					return Q(s4, s4.H(), rt.None[Term](), v2)
				default:
					emptyMask := maskHeapZeroMaskFor(resourceToFind)
					return Q(s4, s4.H(), OptionWhenDeciderDecider(returnSnap, func() Term {
						return MaskMapTermObj.Apply(rt.MapOf(rt.T2[any, Term](resourceToFind, emptyMask)))
					}), v2)
				}
			})
	}

	hp, resChunk := mhs.FindOrCreateMaskHeapChunk(h, resourceToFind, s, v)

	consumeExact := Utils.ConsumeExactRead(permissions, s.ConstrainableARPs())

	maskValue := HeapLookupObj.Apply(rt.T2[Term, Term](resChunk.Mask(), argTerm))

	var sufficientPermCheck Term
	if s.AssertReadAccessOnly() {
		sufficientPermCheck = ImpliesObj.Apply(rt.T2[Term, Term](
			GreaterObj.Apply(rt.T2[Term, Term](permissions, NoPerm)),
			GreaterObj.Apply(rt.T2[Term, Term](maskValue, NoPerm))))
	} else {
		if consumeExact {
			sufficientPermCheck = AtLeastObj.Apply(rt.T2[Term, Term](maskValue, permissions))
		} else {
			sufficientPermCheck = GreaterObj.Apply(rt.T2[Term, Term](maskValue, NoPerm))
		}
	}
	completeSufficientPermCheck := ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(sufficientPermCheck, s.Program()), sufficientPermCheck))
	return v.Decider().Assert(completeSufficientPermCheck, analysisInfos, func(holds bool) VerificationResult {
		if holds {
			if !consumeExact {
				// constrain wildcard
				v.Decider().Assume2(PermLessObj.Apply(rt.T2[Term, Term](permissions, maskValue)),
					OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance4("Wildcard constraint") }), analysisInfos)
			}
			var newMask Term
			if s.AssertReadAccessOnly() {
				newMask = resChunk.Mask()
			} else {
				added := v.Decider().CreateAlias(MaskAddObj.Apply(rt.T3[Term, Term, Term](resChunk.Mask(), argTerm, PermNegationObj.Apply(permissions))), s)
				newMask = added
				// case MaskAdd(resChunk.mask, argTerm, PermNegation(permissions)): the mask is compared, argTerm and permissions are bound afresh.
				if ma, ok := added.(*MaskAdd); ok && rt.Equal(ma.Mask(), resChunk.Mask()) {
					if neg, ok := ma.Addition().(*PermNegation); ok {
						newMask = mhs.RemoveSingleAdd(resChunk.Mask(), ma.At(), neg.P(), s, v, analysisInfos)
					}
				}
			}

			if mhs.AssumeGoodMask() {
				var goodMask Term
				if _, isField := resource.(*silver.Field); isField {
					goodMask = GoodFieldMaskObj.Apply(rt.T2[Term, bool](newMask, s.MayAssumeUpperBounds()))
				} else {
					goodMask = GoodMaskObj.Apply(newMask)
				}
				v.Decider().Assume2(goodMask,
					OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance4("Valid mask") }), analysisInfos)
			}

			var newChunk *BasicMaskHeapChunk
			if !rt.Equal(s.FunctionRecorder(), NoopFunctionRecorder) || s.AssertReadAccessOnly() {
				// no need to havoc
				newChunk = resChunk.Copy2(newMask, resChunk.Heap())
			} else {
				freshHeap := v.Decider().Fresh("heap", resChunk.Heap().Sort(), OptionWhenDeciderDecider(mhs.DebugOn(), func() silver.PType { return silver.NewPUnknown() }))
				v.Decider().AssumeDefinition2(IdenticalOnKnownLocationsObj.Apply(rt.T3[Term, Term, Term](resChunk.Heap(), freshHeap, newMask)),
					OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance5("Framing heap", true) }), analysisInfos)
				newChunk = resChunk.Copy2(newMask, freshHeap)
			}

			var snapPermTerm Term
			if !consumeExact && s.AssertReadAccessOnly() {
				snapPermTerm = FullPerm
			} else {
				snapPermTerm = permissions
			}
			emptyMask := maskHeapZeroMaskFor(resourceToFind)
			newSnapMask := v.Decider().CreateAlias(MaskAddObj.Apply(rt.T3[Term, Term, Term](emptyMask, argTerm, snapPermTerm)), s)
			snap := OptionWhenDeciderDecider(returnSnap, func() Term {
				return MaskMapTermObj.Apply(rt.MapOf(rt.T2[any, Term](resourceToFind, newSnapMask)))
			})
			// set up partially consumed heap
			return Q(s, hp.Minus(resChunk).Plus(newChunk), snap, v)
		}
		var failure *Failure
		switch acc := resourceAccess.(type) {
		case silver.LocationAccess:
			failure = mhs.CreateFailure2(pve.DueTo(silver.NewInsufficientPermission(acc)), v, s, completeSufficientPermCheck, "single QP consume")
		case *silver.MagicWand:
			failure = mhs.CreateFailure2(pve.DueTo(silver.NewMagicWandChunkNotFound(acc)), v, s, completeSufficientPermCheck, "single QP consume")
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Found resource %s, which is not yet supported as a quantified resource.", rt.Str(resourceAccess))))
		}
		return failure
	})
}

func (mhs *MaskHeapSupporterT) Consume(s *State,
	h Heap,
	resource any,
	qvars []*Var,
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	formalQVars []*Var,
	formalQVarsExp rt.Option[[]*silver.LocalVarDecl],
	qid string,
	optTrigger rt.Option[[]*silver.Trigger],
	tTriggers []*Trigger,
	auxGlobals []Term,
	auxNonGlobals []*Quantification,
	auxGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	auxNonGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	tCond Term,
	eCond rt.Option[silver.Exp],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	pve silver.PartialVerificationError,
	negativePermissionReason func() silver.ErrorReason,
	notInjectiveReason func() silver.ErrorReason,
	insufficientPermissionReason func() silver.ErrorReason,
	returnSnap bool,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	inverseFunctions, imagesOfCodomain := QuantifiedChunkSupporter.GetFreshInverseFunctions(
		qvars,
		qvarExps,
		AndObj.Apply(tCond, Perms.IsPositive(tPerm)),
		tArgs,
		eArgs,
		formalQVars,
		formalQVarsExp,
		rt.Map1(s.RelevantQuantifiedVariables2(tArgs), func(x rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return x.F1 }),
		OptionWhenDeciderDecider(mhs.DebugOn(), func() []silver.AbstractLocalVar {
			return rt.Map1(s.RelevantQuantifiedVariables2(tArgs), func(x rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) silver.AbstractLocalVar { return x.F2.Get() })
		}),
		rt.Filter(rt.Map1(s.QuantifiedVariables(), func(x rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return x.F1 }), func(qvar *Var) bool {
			return rt.Exists(rt.Append(tArgs, tCond), func(t Term) bool { return t.Contains(qvar) })
		}),
		optTrigger.Map(func([]*silver.Trigger) []*Trigger { return tTriggers }),
		qid,
		v)
	var effectiveTriggers []*Trigger
	var effectiveTriggersQVars []*Var
	if optTrigger.IsDefined() {
		/* Explicit triggers were provided */
		effectiveTriggers, effectiveTriggersQVars = tTriggers, qvars
	} else {
		/* No explicit triggers were provided and we resort to those from the inverse
		 * function axiom inv-of-rcvr, i.e. from `inv(e(x)) = x`.
		 * Note that the trigger generation code might have added quantified variables
		 * to that axiom.
		 */
		effectiveTriggers, effectiveTriggersQVars = inverseFunctions.AxiomInversesOfInvertibles().Triggers(),
			inverseFunctions.AxiomInversesOfInvertibles().Vars()
	}

	comment := "Nested auxiliary terms: globals"
	v.Decider().Prover().Comment(func() string { return comment })
	v.Decider().Assume4(auxGlobals, OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance3(comment, auxGlobalsExp.Get()) }),
		false, analysisInfos)

	comment2 := "Nested auxiliary terms: non-globals"
	v.Decider().Prover().Comment(func() string { return comment2 })
	if optTrigger.IsEmpty() {
		/* No explicit triggers provided */
		v.Decider().Assume4(
			rt.Map1(auxNonGlobals, func(q *Quantification) Term {
				return q.Copy(func(c *QuantificationFields) {
					c.vars = effectiveTriggersQVars
					c.triggers = effectiveTriggers
				})
			}), OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance3(comment2, auxNonGlobalsExp.Get()) }), false, analysisInfos)
	} else {
		/* Explicit triggers were provided. */
		v.Decider().Assume4(rt.Up[Term](auxNonGlobals), OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance3(comment2, auxNonGlobalsExp.Get()) }),
			false, analysisInfos)
	}

	nonNegImplication := ImpliesObj.Apply(rt.T2[Term, Term](tCond, Perms.IsNonNegative(tPerm)))
	nonNegImplicationExp := eCond.Map(func(c silver.Exp) silver.Exp {
		return silver.NewImplies(c,
			silver.NewPermGeCmp(ePerm.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			c.Pos(), c.Info(), c.ErrT())
	})
	nonNegTerm := Forall.Apply10(qvars, ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(nonNegImplication, s.Program()), nonNegImplication)), []*Trigger{})
	nonNegExp := qvarExps.Map(func(qv []*silver.LocalVarDecl) silver.Exp {
		return silver.NewForall(qv, []*silver.Trigger{}, nonNegImplicationExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})

	return v.Decider().Assert(nonNegTerm, analysisInfos, func(nonNegHolds bool) VerificationResult {
		if !nonNegHolds {
			return mhs.CreateFailure5(pve.DueTo(negativePermissionReason()), v, s, nonNegTerm, nonNegExp)
		}
		loss := PermTimesObj.Apply(rt.T2[Term, Term](tPerm, s.PermissionScalingFactor()))
		lossExp := ePerm.Map(func(p silver.Exp) silver.Exp {
			return silver.NewPermMul(p, s.PermissionScalingFactorExp().Get(), p.Pos(), p.Info(), p.ErrT())
		})

		constrainPermissions := !Utils.ConsumeExactRead(loss, s.ConstrainableARPs())

		receiverInjectivityCheck := QuantifiedChunkSupporter.InjectivityAxiom(
			qvars,        // qvars
			tCond,        // condition
			tPerm,        // perms
			tArgs,        // arguments
			[]*Trigger{},  // triggers
			qid,          // qidPrefix
			s.Program())  // program
		v.Decider().Prover().Comment(func() string { return "Check receiver injectivity" })
		completeReceiverInjectivityCheck := ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(receiverInjectivityCheck, s.Program()),
			receiverInjectivityCheck))
		return v.Decider().Assert(completeReceiverInjectivityCheck, analysisInfos, func(injectivityHolds bool) VerificationResult {
			if !injectivityHolds {
				return mhs.CreateFailure2(pve.DueTo(notInjectiveReason()), v, s, completeReceiverInjectivityCheck, "QP receiver is injective")
			}
			qvarsToInvOfLoc := rt.EmptyMap[Term, Term]()
			for _, kv := range inverseFunctions.QvarsToInversesOf2(rt.Up[Term](formalQVars)).Entries() {
				qvarsToInvOfLoc = qvarsToInvOfLoc.Updated(kv.F1, kv.F2)
			}
			condOfInvOfLoc := AndObj.Apply(AndObj.Apply2(imagesOfCodomain), tCond).Replace3(qvarsToInvOfLoc)
			lossOfInvOfLoc := loss.Replace3(qvarsToInvOfLoc)

			v.Decider().Prover().Comment(func() string { return "Definitional axioms for inverse functions" })
			v.Decider().AssumeDefinition(rt.Map1(inverseFunctions.DefinitionalAxioms(), func(a *Quantification) Term { return FunctionPreconditionTransformer.Transform(a, s.Program()) }),
				OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance5("Inverse Function Axioms", true) }), analysisInfos)
			v.Decider().AssumeDefinition(rt.Up[Term](inverseFunctions.DefinitionalAxioms()),
				OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance5("Inverse Function Axioms", true) }), analysisInfos)

			var resourceToFind any
			if mw, ok := resource.(*silver.MagicWand); ok {
				resourceToFind = MagicWandIdentifierObj.Apply(mw, s.Program())
			} else {
				resourceToFind = resource
			}

			var argTerm Term
			switch resource.(type) {
			case *silver.Field:
				argTerm = formalQVars[0]
			case *silver.Predicate:
				argTerm = ToSnapTree.Apply(rt.Up[Term](formalQVars))
			default:
				argTerm = ToSnapTree.Apply(rt.Up[Term](formalQVars))
			}

			var qpMaskSort Sort
			if _, isField := resource.(*silver.Field); isField {
				qpMaskSort = MaskSort
			} else {
				qpMaskSort = PredMaskSort
			}

			if s.ExhaleExt() {
				failure := mhs.CreateFailure3(pve.DueTo(insufficientPermissionReason()), v, s, "consuming QP")
				return MagicWandSupporter_Transfer[*BasicMaskHeapChunk](MagicWandSupporter, s, lossOfInvOfLoc, lossExp, failure, formalQVars, v, analysisInfos,
					func(s1 *State, h1a Heap, rPerm Term, rPermExp rt.Option[silver.Exp], v1 Verifier) rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[*BasicMaskHeapChunk]] {
						var hp Heap
						var currentChunk *BasicMaskHeapChunk
						switch r := resourceToFind.(type) {
						case *MagicWandIdentifier:
							hp, currentChunk = mhs.FindOrCreateMaskHeapChunk(h1a, r, s1, v)
						case silver.Resource:
							hp, currentChunk = h1a, mhs.FindMaskHeapChunk(h1a, r)
						default:
							panic(rt.NewMatchError(resourceToFind))
						}

						// assert enough permissions
						currentPerm := HeapLookupObj.Apply(rt.T2[Term, Term](currentChunk.Mask(), argTerm))

						if rt.Equal(currentPerm, NoPerm) {
							return rt.T4[ConsumptionResult, *State, Heap, rt.Option[*BasicMaskHeapChunk]](
								NewIncomplete(rPerm, rt.None[silver.Exp]()), s1, hp, rt.None[*BasicMaskHeapChunk]())
						}
						var allPerms Term
						if constrainPermissions {
							allPerms = Forall.Apply11(formalQVars, ImpliesObj.Apply(rt.T2[Term, Term](condOfInvOfLoc, PermLessObj.Apply(rt.T2[Term, Term](NoPerm, currentPerm)))), []*Trigger{}, "sufficientPerms")
						} else {
							allPerms = Forall.Apply11(formalQVars, ImpliesObj.Apply(rt.T2[Term, Term](condOfInvOfLoc, PermAtMostObj.Apply(rt.T2[Term, Term](rPerm, currentPerm)))), []*Trigger{}, "sufficientPerms")
						}

						// remove permissions
						qpMask := v.Decider().Fresh("qpMask", qpMaskSort, OptionWhenDeciderDecider(mhs.DebugOn(), func() silver.PType { return silver.NewPUnknown() }))
						qpMaskGet := HeapLookupObj.Apply(rt.T2[Term, Term](qpMask, argTerm))
						conditionalizedPermissions := IteObj.Apply(rt.T3[Term, Term, Term](condOfInvOfLoc, PermMinObj.Apply(rt.T2[Term, Term](rPerm, currentPerm)), NoPerm))
						qpMaskConstraint := Forall.Apply11(formalQVars, qpMaskGet.EqEqEq(conditionalizedPermissions), []*Trigger{TriggerObj.Apply2(qpMaskGet)}, "qpMaskdef")
						v.Decider().AssumeDefinition2(qpMaskConstraint, OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance4("QP mask definition") }), analysisInfos)
						newFr := s.FunctionRecorder().RecordFieldInv(inverseFunctions).RecordConstrainedVar(qpMask, qpMaskConstraint)

						remainingMask := MaskDiffObj.Apply(rt.T2[Term, Term](currentChunk.Mask(), qpMask))
						consumedChunk := currentChunk.Copy2(qpMask, currentChunk.Heap())
						remainingChunk := currentChunk.Copy2(remainingMask, currentChunk.Heap())

						s1p := s1.Copy(func(c *StateFields) { c.functionRecorder = newFr })

						if v.Decider().Check(allPerms, 0, analysisInfos) {
							return rt.T4[ConsumptionResult, *State, Heap, rt.Option[*BasicMaskHeapChunk]](
								NewComplete(), s1p, hp.Minus(currentChunk).Plus(remainingChunk), rt.Some(consumedChunk))
						}
						return rt.T4[ConsumptionResult, *State, Heap, rt.Option[*BasicMaskHeapChunk]](
							NewIncomplete(PermMinusObj.Apply(rt.T2[Term, Term](rPerm, qpMaskGet)), rt.None[silver.Exp]()), s1p, hp.Minus(currentChunk).Plus(remainingChunk), rt.Some(consumedChunk))
					},
					func(s4 *State, chs []*BasicMaskHeapChunk, v2 Verifier) VerificationResult {
						switch {
						case len(chs) != 0 && returnSnap:
							/* See the single-location case: sum the consumed masks of all heaps. */
							consumedMask := rt.ReduceLeft(rt.Map1(chs, func(ch *BasicMaskHeapChunk) Term { return ch.Mask() }),
								func(m1 Term, m2 Term) Term { return MaskSumObj.Apply(rt.T2[Term, Term](m1, m2)) })
							snap := MaskMapTermObj.Apply(rt.MapOf(rt.T2[any, Term](resourceToFind, consumedMask)))
							return Q(s4, s4.H(), rt.Some[Term](snap), v2)
						case len(chs) != 0:
							return Q(s4, s4.H(), rt.None[Term](), v2)
						default:
							emptyMask := maskHeapZeroMaskFor(resourceToFind)
							return Q(s4, s4.H(), OptionWhenDeciderDecider(returnSnap, func() Term {
								return MaskMapTermObj.Apply(rt.MapOf(rt.T2[any, Term](resourceToFind, emptyMask)))
							}), v2)
						}
					})
			}

			// TODO: adapt tCond to include And(imagesOfCodomain)?

			var hp Heap
			var currentChunk *BasicMaskHeapChunk
			switch r := resourceToFind.(type) {
			case *MagicWandIdentifier:
				hp, currentChunk = mhs.FindOrCreateMaskHeapChunk(h, r, s, v)
			case silver.Resource:
				hp, currentChunk = h, mhs.FindMaskHeapChunk(h, r)
			default:
				panic(rt.NewMatchError(resourceToFind))
			}

			// assert enough permissions
			currentPerm := HeapLookupObj.Apply(rt.T2[Term, Term](currentChunk.Mask(), argTerm))

			// Term.replace(originals: Seq[Term], replacements: Seq[Term]) = replace(toMap(originals.zip(replacements)))
			tCondP := AndObj.Apply(AndObj.Apply2(imagesOfCodomain), tCond).Replace3(rt.MapOf(rt.Zip(rt.Up[Term](formalQVars), tArgs)...))

			var argTermQvars Term
			switch resource.(type) {
			case *silver.Field:
				argTermQvars = tArgs[0]
			case *silver.Predicate:
				argTermQvars = ToSnapTree.Apply(tArgs)
			default:
				argTermQvars = ToSnapTree.Apply(tArgs)
			}
			currentPermQvars := HeapLookupObj.Apply(rt.T2[Term, Term](currentChunk.Mask(), argTermQvars))

			var sufficientPerm Term
			if s.AssertReadAccessOnly() {
				sufficientPerm = Forall.Apply11(qvars, ImpliesObj.Apply(rt.T2[Term, Term](tCondP, ImpliesObj.Apply(rt.T2[Term, Term](
					PermLessObj.Apply(rt.T2[Term, Term](NoPerm, loss)), PermLessObj.Apply(rt.T2[Term, Term](NoPerm, currentPermQvars)))))), tTriggers, "sufficientPerms")
			} else {
				if constrainPermissions {
					sufficientPerm = Forall.Apply11(qvars, ImpliesObj.Apply(rt.T2[Term, Term](tCondP, PermLessObj.Apply(rt.T2[Term, Term](NoPerm, currentPermQvars)))), tTriggers, "sufficientPerms")
				} else {
					sufficientPerm = Forall.Apply11(qvars, ImpliesObj.Apply(rt.T2[Term, Term](tCondP, PermAtMostObj.Apply(rt.T2[Term, Term](loss, currentPermQvars)))), tTriggers, "sufficientPerms")
				}
			}
			completeSufficientPerm := ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(sufficientPerm, s.Program()), sufficientPerm))
			return v.Decider().Assert(completeSufficientPerm, analysisInfos, func(r bool) VerificationResult {
				if !r {
					return mhs.CreateFailure2(pve.DueTo(insufficientPermissionReason()), v, s, completeSufficientPerm, "QP consume")
				}
				if constrainPermissions {
					// constrain wildcards
					permissionConstraint := Forall.Apply11(formalQVars, ImpliesObj.Apply(rt.T2[Term, Term](condOfInvOfLoc, PermLessObj.Apply(rt.T2[Term, Term](lossOfInvOfLoc, currentPerm)))), []*Trigger{}, "qpConstrainWildcard")
					v.Decider().Assume2(permissionConstraint, OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance4("Constrain wildcard") }), analysisInfos)
				}

				// remove permissions
				qpMask := v.Decider().Fresh("qpMask", qpMaskSort, OptionWhenDeciderDecider(mhs.DebugOn(), func() silver.PType { return silver.NewPUnknown() }))
				qpMaskGet := HeapLookupObj.Apply(rt.T2[Term, Term](qpMask, argTerm))
				conditionalizedPermissions := IteObj.Apply(rt.T3[Term, Term, Term](condOfInvOfLoc, lossOfInvOfLoc, NoPerm))
				qpMaskConstraint := Forall.Apply11(formalQVars, qpMaskGet.EqEqEq(conditionalizedPermissions), []*Trigger{TriggerObj.Apply2(qpMaskGet)}, "qpMaskdef")
				v.Decider().AssumeDefinition2(qpMaskConstraint, OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance4("QP mask definition") }), analysisInfos)
				newFr := s.FunctionRecorder().RecordFieldInv(inverseFunctions).RecordConstrainedVar(qpMask, qpMaskConstraint)

				// simplify only if this mask will be used later
				var newMask Term
				if s.AssertReadAccessOnly() {
					newMask = currentChunk.Mask()
				} else {
					newMask = mhs.SubtractMask(currentChunk.Mask(), qpMask, resource, s.Program(), v, analysisInfos)
				}
				if mhs.AssumeGoodMask() {
					var goodMask Term
					if _, isField := resource.(*silver.Field); isField {
						goodMask = GoodFieldMaskObj.Apply(rt.T2[Term, bool](newMask, s.MayAssumeUpperBounds()))
					} else {
						goodMask = GoodMaskObj.Apply(newMask)
					}
					v.Decider().Assume2(goodMask,
						OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance4("Valid mask") }), analysisInfos)
				}

				var newChunk *BasicMaskHeapChunk
				if !rt.Equal(s.FunctionRecorder(), NoopFunctionRecorder) || s.AssertReadAccessOnly() {
					// no need to havoc
					newChunk = currentChunk.Copy2(newMask, currentChunk.Heap())
				} else {
					freshHeap := v.Decider().Fresh("heap", currentChunk.Heap().Sort(), OptionWhenDeciderDecider(mhs.DebugOn(), func() silver.PType { return silver.NewPUnknown() }))
					v.Decider().AssumeDefinition2(IdenticalOnKnownLocationsObj.Apply(rt.T3[Term, Term, Term](currentChunk.Heap(), freshHeap, newMask)),
						OptionWhenDeciderDecider(mhs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance5("Framing heap", true) }), analysisInfos)
					newChunk = currentChunk.Copy2(newMask, freshHeap)
				}

				// continue
				newHeap := hp.Minus(currentChunk).Plus(newChunk)
				s2 := s.Copy(func(c *StateFields) {
					c.functionRecorder = newFr
					c.partiallyConsumedHeap = rt.Some[Heap](newHeap)
				})
				snap := OptionWhenDeciderDecider(returnSnap, func() Term {
					return MaskMapTermObj.Apply(rt.MapOf(rt.T2[any, Term](resource, qpMask)))
				})
				return Q(s2, newHeap, snap, v)
			})
		})
	})
}

// mhsDescribe is Option.when(debugOn)(DebugExp.createInstance(description)).
func (mhs *MaskHeapSupporterT) mhsDescribe(description string) rt.Option[DebugExp] { mhs.requireOrdinarySourceMask();
	if mhs.DebugOn() {
		return rt.Some[DebugExp](DebugExpObj.CreateInstance4(description))
	}
	return rt.None[DebugExp]()
}

// mhsDescribeInternal is Option.when(debugOn)(DebugExp.createInstance(description, isInternal_ = true)).
func (mhs *MaskHeapSupporterT) mhsDescribeInternal(description string) rt.Option[DebugExp] { mhs.requireOrdinarySourceMask();
	if mhs.DebugOn() {
		return rt.Some[DebugExp](DebugExpObj.CreateInstance5(description, true))
	}
	return rt.None[DebugExp]()
}

// mhsUnknownType is Option.when(debugOn)(PUnknown()).
func (mhs *MaskHeapSupporterT) mhsUnknownType() rt.Option[silver.PType] { mhs.requireOrdinarySourceMask();
	if mhs.DebugOn() {
		return rt.Some[silver.PType](silver.NewPUnknown())
	}
	return rt.None[silver.PType]()
}

// mhsGoodMask is if (resource.isInstanceOf[ast.Field]) GoodFieldMask(mask, s.mayAssumeUpperBounds) else GoodMask(mask).
func mhsGoodMask(resource any, mask Term, s *State) Term {
	if _, isField := resource.(*silver.Field); isField {
		return GoodFieldMaskObj.Apply(rt.T2[Term, bool](mask, s.MayAssumeUpperBounds()))
	}
	return GoodMaskObj.Apply(mask)
}

// ProduceSingleLocation is maskHeapSupporter.produceSingleLocation.
func (mhs *MaskHeapSupporterT) ProduceSingleLocation(s *State,
	resource any,
	tArgs []Term,
	tPerm Term,
	v Verifier,
	snap Term,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	resId := resource
	if mw, ok := resource.(*silver.MagicWand); ok {
		resId = MagicWandIdentifierObj.Apply(mw, s.Program())
	}
	h0, resChunk := mhs.FindOrCreateMaskHeapChunk(s.H(), resId, s, v)

	var argTerm Term
	switch resId.(type) {
	case *silver.Field:
		argTerm = tArgs[0]
	case *silver.Predicate:
		argTerm = ToSnapTree.Apply(tArgs)
	case *MagicWandIdentifier:
		argTerm = ToSnapTree.Apply(tArgs)
	default:
		panic(rt.NewMatchError(resId))
	}
	newMask := v.Decider().CreateAlias(MaskAddObj.Apply(rt.T3[Term, Term, Term](resChunk.Mask(), argTerm, tPerm)), s)
	if mhs.AssumeGoodMask() {
		v.Decider().Assume2(mhsGoodMask(resource, newMask, s), mhs.mhsDescribe("Valid mask"), analysisInfos)
	}

	snapVal := snap
	if hmt, ok := snap.(*HeapMapTerm); ok {
		snapVal = HeapLookupObj.Apply(rt.T2[Term, Term](hmt.Heaps().Apply(resId), argTerm))
	}

	newHeap := v.Decider().CreateAlias(MergeSingleObj.Apply(rt.Tuple4[Term, Term, Term, Term]{F1: resChunk.Heap(), F2: resChunk.Mask(), F3: argTerm, F4: snapVal}), s)
	ch := resChunk.Copy2(newMask, newHeap)
	h1 := h0.Minus(resChunk).Plus(ch)

	var permConstraint Term
	if _, isField := resource.(*silver.Field); isField && s.MayAssumeUpperBounds() {
		permConstraint = AndObj.Apply(
			ImpliesObj.Apply(rt.T2[Term, Term](Perms.IsPositive(tPerm), argTerm.BangEqEq(NullObj))),
			PermAtMostObj.Apply(rt.T2[Term, Term](HeapLookupObj.Apply(rt.T2[Term, Term](ch.Mask(), argTerm)), FullPerm)))
	} else {
		permConstraint = TrueObj
	}
	v.Decider().Assume2(permConstraint, mhs.mhsDescribe("Permission upper bound"), analysisInfos)

	s1 := s.Copy(func(c *StateFields) { c.h = h1 })
	return Q(s1, v)
}

// Produce is maskHeapSupporter.produce.
func (mhs *MaskHeapSupporterT) Produce(s *State,
	forall *silver.Forall,
	resource any,
	qvars []*Var,
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	formalQVars []*Var,
	formalQVarExps rt.Option[[]*silver.LocalVarDecl],
	qid string,
	optTrigger rt.Option[[]*silver.Trigger],
	tTriggers []*Trigger,
	auxGlobals []Term,
	auxNonGlobals []*Quantification,
	auxGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	auxNonGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	tCond Term,
	eCond rt.Option[silver.Exp],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tSnap Term,
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	pve silver.PartialVerificationError,
	negativePermissionReason func() silver.ErrorReason,
	notInjectiveReason func() silver.ErrorReason,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	gain := PermTimesObj.Apply(rt.T2[Term, Term](tPerm, s.PermissionScalingFactor()))

	additionalInvArgs := rt.Map1(s.RelevantQuantifiedVariables2(tArgs),
		func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return p.F1 })
	additionalInvArgExps := rt.None[[]silver.AbstractLocalVar]()
	if mhs.DebugOn() {
		additionalInvArgExps = rt.Some(rt.Map1(s.RelevantQuantifiedVariables2(tArgs),
			func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) silver.AbstractLocalVar { return p.F2.Get() }))
	}
	stateQVars := rt.Filter(
		rt.Map1(s.QuantifiedVariables(),
			func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return p.F1 }),
		func(qvar *Var) bool {
			return rt.Exists(rt.Append(tArgs, tCond), func(t Term) bool { return t.Contains(qvar) })
		})
	userProvidedTriggers := rt.None[[]*Trigger]()
	if optTrigger.IsDefined() {
		userProvidedTriggers = rt.Some(tTriggers)
	}

	inverseFunctions, imagesOfCodomain := QuantifiedChunkSupporter.GetFreshInverseFunctions(
		qvars,
		qvarExps,
		AndObj.Apply(tCond, Perms.IsPositive(tPerm)),
		tArgs,
		eArgs,
		formalQVars,
		formalQVarExps,
		additionalInvArgs,
		additionalInvArgExps,
		stateQVars,
		userProvidedTriggers,
		qid,
		v)

	qvarsToInversesOfCodomain := qcsReplacements(inverseFunctions.QvarsToInversesOf2(rt.Up[Term](formalQVars)))

	conditionalizedPermissions := IteObj.Apply(rt.T3[Term, Term, Term](
		AndObj.Apply(AndObj.Apply2(imagesOfCodomain), tCond.Replace3(qvarsToInversesOfCodomain)),
		gain.Replace3(qvarsToInversesOfCodomain),
		NoPerm))

	snapHeapMap := rt.As[*HeapMapTerm](tSnap).Heaps()

	_, resourceIsField := resource.(*silver.Field)
	var qpMaskSort Sort
	if resourceIsField {
		qpMaskSort = MaskSort
	} else {
		qpMaskSort = PredMaskSort
	}
	// Upstream destructures (qpMask, qpMaskFunc, constraintVars) = (.., None, Seq()); the last two are never used.
	qpMask := v.Decider().Fresh("qpMask", qpMaskSort, mhs.mhsUnknownType())

	// forall r :: { get(qpMask, r) } get(qpMask, r) == conditionalizedPermissions
	var argTerm Term
	if resourceIsField {
		argTerm = formalQVars[0]
	} else {
		argTerm = ToSnapTree.Apply(rt.Up[Term](formalQVars))
	}
	qpMaskGet := HeapLookupObj.Apply(rt.T2[Term, Term](qpMask, argTerm))
	qpMaskConstraint := Forall.Apply11(formalQVars, qpMaskGet.EqEqEq(conditionalizedPermissions), []*Trigger{TriggerObj.Apply2(qpMaskGet)}, "qpMaskdef")

	resourceToFind := resource
	if mw, ok := resource.(*silver.MagicWand); ok {
		resourceToFind = MagicWandIdentifierObj.Apply(mw, s.Program())
	}

	var hp Heap
	var currentChunk *BasicMaskHeapChunk
	switch r := resourceToFind.(type) {
	case *MagicWandIdentifier:
		hp, currentChunk = mhs.FindOrCreateMaskHeapChunk(s.H(), r, s, v)
	case silver.Resource:
		hp, currentChunk = s.H(), mhs.FindMaskHeapChunk(s.H(), r)
	default:
		panic(rt.NewMatchError(resourceToFind))
	}
	newMask := MaskSumObj.Apply(rt.T2[Term, Term](currentChunk.Mask(), qpMask))

	newHeap := MergeHeapsObj.Apply(rt.Tuple4[Term, Term, Term, Term]{F1: currentChunk.Heap(), F2: currentChunk.Mask(), F3: snapHeapMap.Apply(resource), F4: qpMask})
	newChunk := currentChunk.Copy2(newMask, newHeap)
	newMaskGet := HeapLookupObj.Apply(rt.T2[Term, Term](newMask, argTerm))

	var permBoundConstraint Term
	if resourceIsField {
		permBoundConstraint = AndObj.Apply(
			Forall.Apply11(formalQVars, PermAtMostObj.Apply(rt.T2[Term, Term](newMaskGet, FullPerm)), []*Trigger{TriggerObj.Apply2(newMaskGet)}, "qp_produce_upper_bound"),
			Forall.Apply11(formalQVars,
				ImpliesObj.Apply(rt.T2[Term, Term](
					AndObj.Apply(
						AndObj.Apply(AndObj.Apply2(imagesOfCodomain), tCond.Replace3(qvarsToInversesOfCodomain)),
						PermLessObj.Apply(rt.T2[Term, Term](NoPerm, gain.Replace3(qvarsToInversesOfCodomain)))),
					formalQVars[0].BangEqEq(NullObj))),
				[]*Trigger{}, "qp_recvr_non_null"))
	} else {
		permBoundConstraint = TrueObj
	}

	var effectiveTriggers []*Trigger
	var effectiveTriggersQVars []*Var
	if optTrigger.IsDefined() {
		// triggers were translated with the old heap and mask, but we actually want to trigger on accesses on the new heap and mask.
		newHeapTriggers := rt.Map1(tTriggers, func(t *Trigger) *Trigger {
			newTerms := rt.Map1(t.P(), func(trm Term) Term {
				if hl, ok := trm.(*HeapLookup); ok {
					if rt.Equal(hl.Heap(), currentChunk.Heap()) {
						return HeapLookupObj.Apply(rt.T2[Term, Term](newHeap, hl.At()))
					}
					if rt.Equal(hl.Heap(), currentChunk.Mask()) {
						return HeapLookupObj.Apply(rt.T2[Term, Term](qpMask, hl.At()))
					}
				}
				return trm
			})

			return TriggerObj.Apply(newTerms)
		})
		effectiveTriggers, effectiveTriggersQVars = newHeapTriggers, qvars
	} else {
		/* No explicit triggers were provided and we resort to those from the inverse
		 * function axiom inv-of-rcvr, i.e. from `inv(e(x)) = x`.
		 * Note that the trigger generation code might have added quantified variables
		 * to that axiom.
		 */
		effectiveTriggers, effectiveTriggersQVars = inverseFunctions.AxiomInversesOfInvertibles().Triggers(),
			inverseFunctions.AxiomInversesOfInvertibles().Vars()
	}

	if len(effectiveTriggers) == 0 {
		msg := fmt.Sprintf("No triggers available for quantifier at %s", rt.Str(forall.Pos()))
		v.Reporter().Report(silver.NewInternalWarningMessage(msg))
		v.Logger().Warn(msg)
	}

	commentGlobals := "Nested auxiliary terms: globals"
	v.Decider().Prover().Comment(func() string { return commentGlobals })
	globalsDebugExp := rt.None[DebugExp]()
	if mhs.DebugOn() {
		globalsDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance3(commentGlobals, auxGlobalsExp.Get()))
	}
	v.Decider().Assume4(auxGlobals, globalsDebugExp, false, analysisInfos)

	commentNonGlobals := "Nested auxiliary terms: non-globals"
	v.Decider().Prover().Comment(func() string { return commentNonGlobals })
	auxNonGlobalsWithEffectiveTriggers := rt.Map1(auxNonGlobals, func(q *Quantification) Term {
		return q.Copy(func(c *QuantificationFields) {
			c.vars = effectiveTriggersQVars
			c.triggers = effectiveTriggers
		})
	})
	nonGlobalsDebugExp := rt.None[DebugExp]()
	if mhs.DebugOn() {
		nonGlobalsDebugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance3(commentNonGlobals, auxNonGlobalsExp.Get()))
	}
	v.Decider().Assume4(auxNonGlobalsWithEffectiveTriggers, nonGlobalsDebugExp, false, analysisInfos)

	nonNegImplication := ImpliesObj.Apply(rt.T2[Term, Term](tCond, Perms.IsNonNegative(tPerm)))
	nonNegImplicationExp := eCond.Map(func(c silver.Exp) silver.Exp {
		return silver.NewImplies(c,
			silver.NewPermGeCmp(ePerm.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			c.Pos(), c.Info(), c.ErrT())
	})
	nonNegTerm := Forall.Apply10(qvars,
		ImpliesObj.Apply(rt.T2[Term, Term](FunctionPreconditionTransformer.Transform(nonNegImplication, s.Program()), nonNegImplication)), []*Trigger{})
	nonNegExp := qvarExps.Map(func(qv []*silver.LocalVarDecl) silver.Exp {
		return silver.NewForall(qv, []*silver.Trigger{}, nonNegImplicationExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
	return v.Decider().Assert(nonNegTerm, analysisInfos, func(nonNeg bool) VerificationResult {
		if !nonNeg {
			return mhs.CreateFailure5(pve.DueTo(negativePermissionReason()), v, s, nonNegTerm, nonNegExp)
		}

		/* TODO: Can we omit/simplify the injectivity check in certain situations? */
		var receiverInjectivityCheck Term
		if !VerifierObj.Config().AssumeInjectivityOnInhale().Apply() {
			receiverInjectivityCheck = QuantifiedChunkSupporter.InjectivityAxiom(
				qvars, // qvars
				// TODO: Adding ResourceTriggerFunction requires a summarising snapshot map of the current heap
				tCond,       // condition: And(tCond, ResourceTriggerFunction(resource, smDef1.sm, tArgs)),
				tPerm,       // perms
				tArgs,       // arguments
				[]*Trigger{}, // triggers
				qid,         // qidPrefix
				s.Program()) // program
		} else {
			receiverInjectivityCheck = TrueObj
		}
		v.Decider().Prover().Comment(func() string { return "Check receiver injectivity" })
		completeReceiverInjectivityCheck := ImpliesObj.Apply(rt.T2[Term, Term](
			FunctionPreconditionTransformer.Transform(receiverInjectivityCheck, s.Program()),
			receiverInjectivityCheck))
		return v.Decider().Assert(completeReceiverInjectivityCheck, analysisInfos, func(injective bool) VerificationResult {
			if !injective {
				return mhs.CreateFailure2(pve.DueTo(notInjectiveReason()), v, s, completeReceiverInjectivityCheck, "QP receiver is injective")
			}

			v.Decider().AssumeDefinition2(qpMaskConstraint, mhs.mhsDescribe("QP mask definition"), analysisInfos)

			if mhs.AssumeGoodMask() {
				v.Decider().Assume2(mhsGoodMask(resource, newMask, s), mhs.mhsDescribe("Valid mask"), analysisInfos)
			}

			ax := inverseFunctions.AxiomInversesOfInvertibles()
			inv := inverseFunctions.Copy(func(c *InverseFunctionsFields) {
				c.axiomInversesOfInvertibles = Forall.Apply10(ax.Vars(), ax.Body(), effectiveTriggers)
			})

			comment := "Definitional axioms for inverse functions"
			v.Decider().Prover().Comment(func() string { return comment })
			v.Decider().AssumeDefinition(
				rt.Map1(rt.Up[Term](inv.DefinitionalAxioms()), func(a Term) Term { return FunctionPreconditionTransformer.Transform(a, s.Program()) }),
				mhs.mhsDescribeInternal(comment), analysisInfos)
			v.Decider().AssumeDefinition(rt.Up[Term](inv.DefinitionalAxioms()),
				mhs.mhsDescribeInternal(comment), analysisInfos)

			h1 := hp.Minus(currentChunk).Plus(newChunk)
			v.Decider().Assume2(permBoundConstraint, mhs.mhsDescribe("Permission upper bound"), analysisInfos)
			newFr := s.FunctionRecorder().RecordFieldInv(inv).RecordConstrainedVar(qpMask, qpMaskConstraint)

			s1 := s.Copy(func(c *StateFields) {
				c.h = h1
				c.functionRecorder = newFr
			})
			return Q(s1, v)
		})
	})
}

// EvalFieldAccess is maskHeapSupporter.evalFieldAccess.
func (mhs *MaskHeapSupporterT) EvalFieldAccess(s *State,
	fa *silver.FieldAccess,
	tRcvr Term,
	eRcvr rt.Option[silver.Exp],
	ve silver.VerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	resChunk := rt.As[*BasicMaskHeapChunk](rt.Find(s.H().Values(),
		func(c Chunk) bool { return rt.Equal(rt.As[MaskHeapChunk](c).Resource(), fa.Field()) }).Get())
	maskValue := HeapLookupObj.Apply(rt.T2[Term, Term](resChunk.Mask(), tRcvr))
	permCheck := Perms.IsPositive(maskValue)
	return v.Decider().Assert(permCheck, analysisInfos, func(holds bool) VerificationResult {
		if holds {
			heapValue := HeapLookupObj.Apply(rt.T2[Term, Term](resChunk.Heap(), tRcvr))
			tSnap := heapValue.Convert(Snap)
			fr := s.FunctionRecorder().RecordSnapshot(fa, v.Decider().Pcs().BranchConditions(), tSnap)
			s2 := s.Copy(func(c *StateFields) { c.functionRecorder = fr })
			return Q(s2, heapValue, v)
		}
		permCheckExp := rt.None[silver.Exp]()
		if mhs.DebugOn() {
			permCheckExp = rt.Some[silver.Exp](Perms.IsPositive2(silver.NewCurrentPerm(fa, fa.Pos(), fa.Info(), fa.ErrT()), fa.Pos(), fa.Info(), fa.ErrT()))
		}
		return mhs.CreateFailure5(ve, v, s, permCheck, permCheckExp)
	})
}

// CollectForPermConditions is maskHeapSupporter.collectForPermConditions.
func (mhs *MaskHeapSupporterT) CollectForPermConditions(s *State,
	resource silver.Resource,
	qVars []rt.Tuple2[*Var, *silver.LocalVar],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp]) []rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger] { mhs.requireOrdinarySourceMask();

	var resId any = resource
	if mw, ok := resource.(*silver.MagicWand); ok {
		resId = MagicWandIdentifierObj.Apply(mw, s.Program())
	}
	chunk := mhs.FindMaskHeapChunkOptionally(s.H(), resId)
	if chunk.IsEmpty() {
		return []rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger]{}
	}
	mask := chunk.Get().Mask()
	var arg Term
	if _, isField := resource.(*silver.Field); isField {
		arg = tArgs[0]
	} else {
		arg = ToSnapTree.Apply(tArgs)
	}
	perm := HeapLookupObj.Apply(rt.T2[Term, Term](mask, arg))
	tCond := PermLessObj.Apply(rt.T2[Term, Term](NoPerm, perm))
	eCond := silver.NewLocalVar("chunk has non-zero permission", silver.Bool, silver.NoPosition, silver.NoInfo, silver.NoTrafos) // TODO
	tQvars := rt.Map1(qVars, func(p rt.Tuple2[*Var, *silver.LocalVar]) *Var { return p.F1 })
	tTrigger := TriggerObj.Apply2(perm)
	return []rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger]{{
		F1: tCond,
		F2: rt.T2[silver.Exp, rt.Option[silver.Exp]](eCond, rt.None[silver.Exp]()),
		F3: tQvars,
		F4: StoreObj.Apply(),
		F5: []*Trigger{tTrigger},
	}}
}

// HavocResource is maskHeapSupporter.havocResource.
func (mhs *MaskHeapSupporterT) HavocResource(s *State,
	lhs Term,
	resource silver.Resource,
	condInfo HavocHelperData,
	v Verifier,
	analysisInfos AnalysisInfos) Heap { mhs.requireOrdinarySourceMask();

	var resourceId any = resource
	if mw, ok := resource.(*silver.MagicWand); ok {
		resourceId = MagicWandIdentifierObj.Apply(mw, s.Program())
	}
	chunk := mhs.FindMaskHeapChunk(s.H(), resourceId)
	switch condData := condInfo.(type) {
	case *HavocOneData:
		args := condData.Args()
		var at Term
		var valueSort Sort
		switch hs := chunk.Heap().Sort().(type) {
		case HeapSort: // field: location is $Ref, value is field element sort
			at, valueSort = args[0], hs.ValueSort()
		case *WandHeapSortT: // wand: value is MWSF
			at, valueSort = ToSnapTree.Apply(args), MagicWandSnapFunction
		default: // predicate: location is $Snap, value is $Snap
			at, valueSort = ToSnapTree.Apply(args), Snap
		}
		fresh := v.Decider().Fresh3(valueSort, rt.None[silver.PType]())
		oldVal := HeapLookupObj.Apply(rt.T2[Term, Term](chunk.Heap(), at))
		newHeap := HeapUpdateObj.Apply(rt.T3[Term, Term, Term](chunk.Heap(), at, IteObj.Apply(rt.T3[Term, Term, Term](lhs, fresh, oldVal))))
		return s.H().Minus(chunk).Plus(chunk.Copy2(chunk.Mask(), newHeap))

	case *HavocallData:
		newHeapVar := v.Decider().Fresh3(chunk.Heap().Sort(), rt.None[silver.PType]())
		formalQVars := condData.CodomainQVars()
		var atFormal Term
		if _, isHeapSort := chunk.Heap().Sort().(HeapSort); isHeapSort {
			atFormal = formalQVars[0]
		} else {
			atFormal = ToSnapTree.Apply(rt.Up[Term](formalQVars))
		}
		inverseFunctions := condData.InverseFunctions()
		replaceMap := qcsReplacements(inverseFunctions.QvarsToInversesOf2(rt.Up[Term](formalQVars)))
		cond := AndObj.Apply(lhs.Replace3(replaceMap), AndObj.Apply2(condData.ImagesOfCodomain()))
		lookupNew := HeapLookupObj.Apply(rt.T2[Term, Term](newHeapVar, atFormal))
		lookupOld := HeapLookupObj.Apply(rt.T2[Term, Term](chunk.Heap(), atFormal))
		framingAxiom := Forall.Apply11(formalQVars,
			ImpliesObj.Apply(rt.T2[Term, Term](NotObj.Apply(cond), lookupNew.EqEqEq(lookupOld))),
			[]*Trigger{TriggerObj.Apply2(lookupNew)}, "havocall.framing")
		v.Decider().Assume2(framingAxiom, rt.None[DebugExp](), analysisInfos)
		return s.H().Minus(chunk).Plus(chunk.Copy2(chunk.Mask(), newHeapVar))

	default:
		panic(rt.NewMatchError(condInfo))
	}
}

// ProduceSingle is maskHeapSupporter.produceSingle.
func (mhs *MaskHeapSupporterT) ProduceSingle(s *State,
	resource silver.Resource,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tSnap Term,
	eSnap rt.Option[silver.Exp],
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	pve silver.PartialVerificationError,
	mergeAndTrigger bool,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	return mhs.ProduceSingleLocation(s, resource, tArgs, tPerm, v, tSnap, analysisInfos, Q)
}

// ConsumeSingle is maskHeapSupporter.consumeSingle.
func (mhs *MaskHeapSupporterT) ConsumeSingle(s *State,
	h Heap,
	resAcc silver.ResourceAccess,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	returnSnap bool,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	codomainQVars := s.GetFormalArgVars(resAcc.Res(s.Program()), v)
	return mhs.ConsumeSingleLocation(s, h, codomainQVars, tArgs, eArgs, resAcc, tPerm, ePerm, pve, returnSnap, v, analysisInfos, Q)
}

// ProduceQuantified is maskHeapSupporter.produceQuantified.
func (mhs *MaskHeapSupporterT) ProduceQuantified(s *State,
	sf func(Sort, Verifier) Term,
	forall *silver.Forall,
	resource silver.Resource,
	qvars []*Var,
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	tFormalArgs []*Var,
	eFormalArgs rt.Option[[]*silver.LocalVarDecl],
	qid string,
	optTrigger rt.Option[[]*silver.Trigger],
	tTriggers []*Trigger,
	auxGlobals []Term,
	auxNonGlobals []*Quantification,
	auxGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	auxNonGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	tCond Term,
	eCond rt.Option[silver.Exp],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	pve silver.PartialVerificationError,
	negativePermissionReason func() silver.ErrorReason,
	notInjectiveReason func() silver.ErrorReason,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	tSnap := sf(nil, v)
	var resId any = resource
	if mw, ok := resource.(*silver.MagicWand); ok {
		resId = MagicWandIdentifierObj.Apply(mw, s.Program())
	}
	return mhs.Produce(s, forall, resId, qvars, qvarExps, tFormalArgs, eFormalArgs, qid, optTrigger, tTriggers, auxGlobals,
		auxNonGlobals, auxGlobalsExp, auxNonGlobalsExp, tCond, eCond, tArgs, eArgs, tSnap, tPerm, ePerm, pve,
		negativePermissionReason, notInjectiveReason, v, analysisInfos, Q)
}

// ConsumeQuantified is maskHeapSupporter.consumeQuantified.
func (mhs *MaskHeapSupporterT) ConsumeQuantified(s *State,
	h Heap,
	resource silver.Resource,
	qvars []*Var,
	qvarExps rt.Option[[]*silver.LocalVarDecl],
	tFormalArgs []*Var,
	eFormalArgs rt.Option[[]*silver.LocalVarDecl],
	qid string,
	optTrigger rt.Option[[]*silver.Trigger],
	tTriggers []*Trigger,
	auxGlobals []Term,
	auxNonGlobals []*Quantification,
	auxGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	auxNonGlobalsExp rt.Option[*InsertionOrderedSet[DebugExp]],
	tCond Term,
	eCond rt.Option[silver.Exp],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	returnSnap bool,
	pve silver.PartialVerificationError,
	negativePermissionReason func() silver.ErrorReason,
	notInjectiveReason func() silver.ErrorReason,
	insufficientPermissionReason func() silver.ErrorReason,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	return mhs.Consume(s, h, resource, qvars, qvarExps, tFormalArgs, eFormalArgs, qid, optTrigger, tTriggers, auxGlobals,
		auxNonGlobals, auxGlobalsExp, auxNonGlobalsExp, tCond, eCond, tArgs, eArgs, tPerm, ePerm, pve,
		negativePermissionReason, notInjectiveReason, insufficientPermissionReason, returnSnap, v, analysisInfos, Q)
}

// GetEmptyHeap is maskHeapSupporter.getEmptyHeap.
func (mhs *MaskHeapSupporterT) GetEmptyHeap(program *silver.Program, v Verifier, mayDefineNewVars bool) Heap { mhs.requireOrdinarySourceMask();
	if !mayDefineNewVars {
		fieldChunks := rt.Map1(program.Fields(), func(f *silver.Field) Chunk {
			return BasicMaskHeapChunkObj.Apply(FieldID, f, ZeroMask, DummyHeapObj.Apply(NewHeapSort(v.SymbolConverter().ToSort(f.Typ()))))
		})
		predChunks := rt.Map1(program.Predicates(), func(p *silver.Predicate) Chunk {
			return BasicMaskHeapChunkObj.Apply(PredicateID, p, PredZeroMask, DummyHeapObj.Apply(PredHeapSort))
		})
		return HeapObj.Apply2(rt.Concat(fieldChunks, predChunks))
	}
	fieldChunks := rt.Map1(program.Fields(), func(f *silver.Field) Chunk {
		return BasicMaskHeapChunkObj.Apply(FieldID, f, ZeroMask, v.Decider().Fresh("hInit", NewHeapSort(v.SymbolConverter().ToSort(f.Typ())), mhs.mhsUnknownType()))
	})
	predChunks := rt.Map1(program.Predicates(), func(p *silver.Predicate) Chunk {
		return BasicMaskHeapChunkObj.Apply(PredicateID, p, PredZeroMask, v.Decider().Fresh("hInit", PredHeapSort, mhs.mhsUnknownType()))
	})
	return HeapObj.Apply2(rt.Concat(fieldChunks, predChunks))
}

// EvalCurrentPerm is maskHeapSupporter.evalCurrentPerm.
func (mhs *MaskHeapSupporterT) EvalCurrentPerm(s *State,
	h Heap,
	resAcc silver.ResourceAccess,
	identifier ChunkIdentifer,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	var res any
	if w, ok := resAcc.(*silver.MagicWand); ok {
		res = MagicWandIdentifierObj.Apply(w, s.Program())
	} else {
		res = resAcc.Res(s.Program())
	}
	var argTerm Term
	switch res.(type) {
	case *silver.Field:
		argTerm = tArgs[0]
	case *silver.Predicate:
		argTerm = ToSnapTree.Apply(tArgs)
	case *MagicWandIdentifier:
		argTerm = ToSnapTree.Apply(tArgs)
	default:
		panic(rt.NewMatchError(res))
	}
	if chunk, ok := mhs.FindMaskHeapChunkOptionally(h, res).Unpack(); ok {
		result := HeapLookupObj.Apply(rt.T2[Term, Term](chunk.Mask(), argTerm))
		return Q(s, result, v)
	}
	return Q(s, NoPerm, v)
}

// ExecFieldAssign is maskHeapSupporter.execFieldAssign.
func (mhs *MaskHeapSupporterT) ExecFieldAssign(s *State,
	ass *silver.FieldAssign,
	tRcvr Term,
	eRcvrNew rt.Option[silver.Exp],
	tRhs Term,
	eRhsNew rt.Option[silver.Exp],
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult { mhs.requireOrdinarySourceMask();

	// silver.FieldAssign.Lhs is typed as the trait Lhs in Go; upstream it is a FieldAccess.
	lhs := rt.As[*silver.FieldAccess](ass.Lhs())
	resChunk := rt.As[*BasicMaskHeapChunk](rt.Find(s.H().Values(),
		func(c Chunk) bool { return rt.Equal(rt.As[MaskHeapChunk](c).Resource(), lhs.Field()) }).Get())
	ve := pve.DueTo(silver.NewInsufficientPermission(lhs))
	maskValue := HeapLookupObj.Apply(rt.T2[Term, Term](resChunk.Mask(), tRcvr))
	havePerm := AtLeastObj.Apply(rt.T2[Term, Term](maskValue, FullPerm))
	return v.Decider().Assert(havePerm, analysisInfos, func(holds bool) VerificationResult {
		if holds {
			heapUpdated := HeapUpdateObj.Apply(rt.T3[Term, Term, Term](resChunk.Heap(), tRcvr, tRhs))
			newChunk := resChunk.Copy(heapUpdated)
			return Q(s.Copy(func(c *StateFields) { c.h = s.H().Minus(resChunk).Plus(newChunk) }), v)
		}
		return mhs.CreateFailure2(ve, v, s, havePerm, "sufficient permission")
	})
}

// IsPossibleTrigger is maskHeapSupporter.isPossibleTrigger.
func (mhs *MaskHeapSupporterT) IsPossibleTrigger(s *State, fa *silver.FieldAccess) bool { mhs.requireOrdinarySourceMask();
	return true
}

// TriggerResourceIfNeeded is maskHeapSupporter.triggerResourceIfNeeded.
func (mhs *MaskHeapSupporterT) TriggerResourceIfNeeded(s *State,
	resAcc silver.ResourceAccess,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	v Verifier,
	analysisInfos AnalysisInfos) *State { mhs.requireOrdinarySourceMask();

	return s
}

// CreateWandChunk is maskHeapSupporter.createWandChunk.
func (mhs *MaskHeapSupporterT) CreateWandChunk(s *State,
	wand *silver.MagicWand,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	snapshot *MagicWandSnapshot,
	v Verifier,
	analysisInfos AnalysisInfos) (Chunk, []Term, rt.Option[[]DebugExp]) { mhs.requireOrdinarySourceMask();

	argTerm := ToSnapTree.Apply(tArgs)
	newMask := MaskAddObj.Apply(rt.T3[Term, Term, Term](PredZeroMask, argTerm, FullPerm))
	newHeap := HeapSingletonObj.Apply(rt.T3[Term, Term, Sort](argTerm, snapshot.Mwsf(), WandHeapSort))
	newChunk := v.ChunkFactory().CreateBasicMaskHeapChunk(MagicWandID, MagicWandIdentifierObj.Apply(wand, s.Program()), newMask, newHeap, analysisInfos.ForChunk())
	debugExps := rt.None[[]DebugExp]()
	if mhs.DebugOn() {
		debugExps = rt.Some([]DebugExp{})
	}
	return newChunk, []Term{}, debugExps
}

// TriggerWandIfNeeded is maskHeapSupporter.triggerWandIfNeeded.
func (mhs *MaskHeapSupporterT) TriggerWandIfNeeded(s *State, wand *silver.MagicWand, chWand Chunk, v Verifier, analysisInfos AnalysisInfos) *State { mhs.requireOrdinarySourceMask();
	/* Wand chunks are BasicMaskHeapChunks in maskHeapMode; there is no quantified wand
	 * chunk variant that would require triggering. */
	return s
}

// PredicateTriggerSort is maskHeapSupporter.predicateTriggerSort.
func (mhs *MaskHeapSupporterT) PredicateTriggerSort() Sort { mhs.requireOrdinarySourceMask(); return PredHeapSort }

// PredicateTriggerSnapArg is maskHeapSupporter.predicateTriggerSnapArg.
func (mhs *MaskHeapSupporterT) PredicateTriggerSnapArg(s *State, predicate *silver.Predicate, snap Term, hLookup Heap) Term { mhs.requireOrdinarySourceMask();
	return mhs.FindMaskHeapChunk(hLookup, predicate).Heap()
}

// FoldedPredicateSnapshot is maskHeapSupporter.foldedPredicateSnapshot.
func (mhs *MaskHeapSupporterT) FoldedPredicateSnapshot(s *State, predicate *silver.Predicate, tArgs []Term, snap Term) Term { mhs.requireOrdinarySourceMask();
	// SnapToHeap(HeapToSnap(hp, _, r), r, _) simplifies at the Scala level to hp,
	// so this becomes HeapMapTerm({predicate -> HeapSingleton(tArgs, snap, PredHeapSort)}).
	// HeapLookup(HeapSingleton(r, v, _), r) then simplifies to snap (the body consume snap),
	// allowing Scala-level simplification chains to connect fold and unfold snapshots.
	return HeapMapTermObj.Apply(rt.MapOf(rt.T2[any, Term](predicate,
		SnapToHeapObj.Apply(rt.T3[Term, any, Sort](
			HeapToSnapObj.Apply(rt.T3[Term, Term, any](
				HeapSingletonObj.Apply(rt.T3[Term, Term, Sort](ToSnapTree.Apply(tArgs), snap, PredHeapSort)),
				HeapUpdateObj.Apply(rt.T3[Term, Term, Term](PredZeroMask, ToSnapTree.Apply(tArgs), FullPerm)),
				predicate)),
			predicate,
			PredHeapSort)))))
}

// UnfoldedBodySnapshotFunction is maskHeapSupporter.unfoldedBodySnapshotFunction.
func (mhs *MaskHeapSupporterT) UnfoldedBodySnapshotFunction(s *State, predicate *silver.Predicate, tArgs []Term, snap Term, hLookup Heap, v Verifier) func(Sort, Verifier) Term { mhs.requireOrdinarySourceMask();
	var predSnap Term
	switch t := snap.(type) {
	case *MaskMapTerm:
		packedSnap := mhs.ConvertToSnapshot(t.Masks(), []any{predicate},
			MagicWandSupporter.GetEvalHeap(s.Copy(func(c *StateFields) { c.h = hLookup }), v), s, v.Decider())
		switch p := packedSnap.(type) {
		case *HeapMapTerm:
			predSnap = HeapLookupObj.Apply(rt.T2[Term, Term](p.Heaps().Apply(predicate), ToSnapTree.Apply(tArgs)))
		case *HeapToSnap:
			predSnap = HeapLookupObj.Apply(rt.T2[Term, Term](p.Heap(), ToSnapTree.Apply(tArgs)))
		default:
			predSnap = HeapLookupObj.Apply(rt.T2[Term, Term](
				v.Decider().CreateAlias(SnapToHeapObj.Apply(rt.T3[Term, any, Sort](snap, predicate, PredHeapSort)), s),
				ToSnapTree.Apply(tArgs)))
		}
	case *HeapMapTerm:
		predSnap = HeapLookupObj.Apply(rt.T2[Term, Term](t.Heaps().Apply(predicate), ToSnapTree.Apply(tArgs)))
	case *HeapToSnap:
		predSnap = HeapLookupObj.Apply(rt.T2[Term, Term](t.Heap(), ToSnapTree.Apply(tArgs)))
	default:
		predSnap = HeapLookupObj.Apply(rt.T2[Term, Term](
			v.Decider().CreateAlias(SnapToHeapObj.Apply(rt.T3[Term, any, Sort](snap, predicate, PredHeapSort)), s),
			ToSnapTree.Apply(tArgs)))
	}
	return func(Sort, Verifier) Term { return predSnap }
}

// FunctionAppSnapArgs is maskHeapSupporter.functionAppSnapArgs.
func (mhs *MaskHeapSupporterT) FunctionAppSnapArgs(s *State, fn *silver.Function, tArgs []Term, snap Term, v Verifier) ([]Term, Term) { mhs.requireOrdinarySourceMask();
	resources := mhs.GetResourceSeq(fn.Pres(), s.Program())
	args := rt.Map1(resources, func(r any) Term { return mhs.FindMaskHeapChunk(s.H(), r).Heap() })
	return args, HeapMapTermObj.Apply(rt.MapOf(rt.Zip(resources, args)...))
}

// HandlesResourceTrigger is maskHeapSupporter.handlesResourceTrigger.
func (mhs *MaskHeapSupporterT) HandlesResourceTrigger(ra silver.ResourceAccess, s *State) bool { mhs.requireOrdinarySourceMask();
	return true
}

// ResourceTriggerVariants is maskHeapSupporter.resourceTriggerVariants.
func (mhs *MaskHeapSupporterT) ResourceTriggerVariants(ra silver.ResourceAccess, s *State, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos) (
	[]Term, [][]Term, []*SnapshotMapDefinition, *State) { mhs.requireOrdinarySourceMask();

	resource := ra.Res(s.Program())
	var chunk rt.Option[*BasicMaskHeapChunk]
	if mw, ok := resource.(*silver.MagicWand); ok {
		chunk = mhs.FindMaskHeapChunkOptionally(s.H(), MagicWandIdentifierObj.Apply(mw, s.Program()))
	} else {
		chunk = rt.Some(mhs.FindMaskHeapChunk(s.H(), resource))
	}
	variants := [][]Term{{}}
	if chunk.IsDefined() {
		Evaluator.Evals(s.Copy(func(c *StateFields) { c.triggerExp = true }), ra.ArgsP(s.Program()),
			func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
			func(_ *State, tArgs []Term, _ rt.Option[[]silver.Exp], _ Verifier) VerificationResult {
				var tRcv Term
				if _, isField := resource.(*silver.Field); isField {
					tRcv = rt.Head(tArgs)
				} else {
					tRcv = ToSnapTree.Apply(tArgs)
				}
				heapAccess := HeapLookupObj.Apply(rt.T2[Term, Term](chunk.Get().Heap(), tRcv))
				maskAccess := HeapLookupObj.Apply(rt.T2[Term, Term](chunk.Get().Mask(), tRcv))
				variants = [][]Term{{heapAccess}, {maskAccess}}
				return NewSuccess()
			})
	}
	return []Term{}, variants, []*SnapshotMapDefinition{}, s
}

// AdaptTriggerTerms is maskHeapSupporter.adaptTriggerTerms.
func (mhs *MaskHeapSupporterT) AdaptTriggerTerms(terms []Term, s *State) []Term { mhs.requireOrdinarySourceMask();
	pre := func(t Term) (Term, bool) {
		app, ok := t.(*App)
		if !ok {
			return nil, false
		}
		hdf, ok := app.Applicable().(*HeapDepFun)
		if !ok {
			return nil, false
		}
		args := app.Args()
		heapArgs, otherArgs := rt.Partition(args, func(a Term) bool {
			if rt.Equal(a.Sort(), PredHeapSort) || rt.Equal(a.Sort(), WandHeapSort) {
				return true
			}
			_, isHeapSort := a.Sort().(HeapSort)
			return isHeapSort
		})
		if len(heapArgs) == 0 {
			return AppObj.Apply2(hdf, args), true
		}
		var funcName string
		if suffixed, ok := hdf.Id().(*SuffixedIdentifier); ok {
			funcName = suffixed.Prefix().Name()
		} else {
			funcName = hdf.Id().Name()
		}
		fdOpt := s.Program().FindFunctionOptionally(funcName).FlatMap(func(f *silver.Function) rt.Option[*FunctionData] {
			return s.FunctionData().Get(f.Name())
		})
		if fd, ok := fdOpt.Unpack(); ok {
			frameFunc := FunctionSupporter.FrameVersion(hdf, len(heapArgs))
			frame := rt.As[*MaskHeapFunctionEncoding](fd.FunctionEncoding()).GetFrameVersion(fd, otherArgs, heapArgs)
			return AppObj.Apply2(frameFunc, rt.Prepend(frame, otherArgs)), true
		}
		return AppObj.Apply2(hdf, args), true
	}
	return rt.Map1(terms, func(t Term) Term {
		return t.Transform(pre, func(Term) bool { return true }, rt.EmptyPF[Term, Term]())
	})
}

// MergeReserveHeaps is maskHeapSupporter.mergeReserveHeaps.
func (mhs *MaskHeapSupporterT) MergeReserveHeaps(hUsed Heap, hOps Heap, hLhs Heap, s *State, v Verifier, analysisInfos AnalysisInfos) Heap { mhs.requireOrdinarySourceMask();
	return mhs.MergeWandHeaps(mhs.MergeWandHeaps(hUsed, hOps, v, rt.Some(s), analysisInfos), hLhs, v, rt.Some(s), analysisInfos)
}

// MergeTransferredChunks is maskHeapSupporter.mergeTransferredChunks.
func (mhs *MaskHeapSupporterT) MergeTransferredChunks(fr FunctionRecorder, s *State, h Heap, usedChunks []Chunk, v Verifier,
	analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] { mhs.requireOrdinarySourceMask();

	return rt.T2[FunctionRecorder, Heap](fr, rt.FoldLeft(usedChunks, h, func(cur Heap, chnk Chunk) Heap {
		return mhs.MergeWandHeaps(cur, HeapObj.Apply2([]Chunk{chnk}), v, rt.Some(s), analysisInfos)
	}))
}

// AddWandChunk is maskHeapSupporter.addWandChunk.
func (mhs *MaskHeapSupporterT) AddWandChunk(h Heap, chWand Chunk, s *State, v Verifier) Heap { mhs.requireOrdinarySourceMask();
	newChunk := rt.As[*BasicMaskHeapChunk](chWand)
	curChunk, ok := mhs.FindMaskHeapChunkOptionally(h, newChunk.Resource()).Unpack()
	if !ok {
		return h.Plus(chWand)
	}
	mergedMask := MaskSumObj.Apply(rt.T2[Term, Term](curChunk.Mask(), newChunk.Mask()))
	mergedHeap := MergeHeapsObj.Apply(rt.Tuple4[Term, Term, Term, Term]{F1: curChunk.Heap(), F2: curChunk.Mask(), F3: newChunk.Heap(), F4: newChunk.Mask()})
	mergedChunk := curChunk.Copy2(mergedMask, mergedHeap)
	return h.Minus(curChunk).Plus(mergedChunk)
}

// AppliedWandSnapshot is maskHeapSupporter.appliedWandSnapshot.
func (mhs *MaskHeapSupporterT) AppliedWandSnapshot(snapWand Term, snapLhs Term, s *State, v Verifier) Term { mhs.requireOrdinarySourceMask();
	if h2s, ok := snapWand.(*HeapToSnap); ok {
		if ma, ok := h2s.Mask().(*MaskAdd); ok {
			return MagicWandSnapshotObj.Apply(HeapLookupObj.Apply(rt.T2[Term, Term](h2s.Heap(), ma.At()))).ApplyToMWSF(snapLhs)
		}
	}
	if snapshot, ok := snapWand.(*MagicWandSnapshot); ok {
		return snapshot.ApplyToMWSF(snapLhs)
	}
	if sw, ok := snapWand.(*SortWrapper); ok {
		if snapshot, ok := sw.T().(*MagicWandSnapshot); ok {
			return snapshot.ApplyToMWSF(snapLhs)
		}
	}
	if rt.Equal(snapWand.Sort(), MagicWandSnapFunction) {
		return MWSFLookupObj.Apply(rt.T2[Term, Term](snapWand, snapLhs))
	}
	return snapWand
}

// CheckEmptyExhaleExtState is maskHeapSupporter.checkEmptyExhaleExtState.
func (mhs *MaskHeapSupporterT) CheckEmptyExhaleExtState(s *State) { mhs.requireOrdinarySourceMask();}
