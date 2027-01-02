// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/supporters/MaskHeapSnapshotSupporter.scala

package silicon

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/** Snapshot format of the maskHeap encoding: while consuming, snapshots are per-resource
 * masks describing the consumed footprint (MaskMapTerm); a completed consume packs them
 * into a snap tree of heap-restricted-to-mask leaves (HeapToSnap). While producing,
 * snapshots are per-resource heaps (HeapMapTerm) from which values are looked up. */
// MaskHeapSnapshotSupporter is class MaskHeapSnapshotSupporter(symbolConverter)
// extends DefaultSnapshotSupporter(symbolConverter).
type MaskHeapSnapshotSupporter struct {
	DefaultSnapshotSupporter
}

func NewMaskHeapSnapshotSupporter(symbolConverter SymbolConverter) *MaskHeapSnapshotSupporter {
	x := &MaskHeapSnapshotSupporter{}
	x.InitSelf(x)
	x.symbolConverter = symbolConverter
	return x
}

func (*MaskHeapSnapshotSupporter) Is_SnapshotSupporter() {}

func (x *MaskHeapSnapshotSupporter) UnitSnapshot() Term {
	return MaskMapTermObj.Apply(rt.EmptyMap[any, Term]())
}

// toMaskMap has result type the Scala immutable.ListMap[Any, Term], represented as rt.Map[any, Term].
func (x *MaskHeapSnapshotSupporter) toMaskMap(snap Term, as []silver.Exp, s *State, v Verifier) rt.Map[any, Term] {
	switch t := snap.(type) {
	case *MaskMapTerm:
		return t.Masks()
	case *HeapToSnap:
		return rt.MapOf[any, Term](rt.T2[any, Term](t.R(), t.Mask()))
	default:
		return MaskHeapSupporter.ConvertFromSnapshot2(snap, MaskHeapSupporter.GetResourceSeq(as, s.Program()), s, v)
	}
}

func (x *MaskHeapSnapshotSupporter) CombineSnapshots(s *State, snap1 Term, snap2 Term, a1 silver.Exp, a2 []silver.Exp, v Verifier) Term {
	fst := x.toMaskMap(snap1, []silver.Exp{a1}, s, v)
	snd := x.toMaskMap(snap2, a2, s, v)
	return MaskMapTermObj.Apply(MaskHeapSupporter.MergePreservingFirstOrder(fst, snd))
}

func (x *MaskHeapSnapshotSupporter) FinalizeConsumedSnapshot(s *State, h Heap, snap Term, as []silver.Exp, v Verifier) Term {
	resources := MaskHeapSupporter.GetResourceSeq(as, s.Program())
	var zeroMap rt.Map[any, Term] = rt.EmptyMap[any, Term]()
	for _, r := range resources {
		var mask Term
		if _, ok := r.(*silver.Field); ok {
			mask = ZeroMask
		} else {
			mask = PredZeroMask
		}
		zeroMap = zeroMap.Updated(r, mask)
	}
	masks := x.toMaskMap(snap, as, s, v)
	newMap := MaskHeapSupporter.MergePreservingFirstOrder(zeroMap, masks)
	stateForEval := s
	if !s.ExhaleExt() {
		stateForEval = s.Copy(func(c *StateFields) { c.h = h })
	}
	hEval := MagicWandSupporter.GetEvalHeap(stateForEval, v)
	return MaskHeapSupporter.ConvertToSnapshot(newMap, resources, hEval, s, v.Decider())
}

func (x *MaskHeapSnapshotSupporter) EmptySnapshotConstraint(snap func() Term) rt.Option[Term] {
	return rt.None[Term]()
}

func (x *MaskHeapSnapshotSupporter) AdaptProduceSnapshotFunction(s *State,
	sf func(Sort, Verifier) Term,
	as []silver.Exp,
	v Verifier) func(Sort, Verifier) Term {

	givenSnap := sf(Snap, v)
	var fakeTerm Term
	if _, ok := givenSnap.(*HeapMapTerm); !ok {
		resources := MaskHeapSupporter.GetResourceSeq(as, s.Program())
		snapParts := FromSnapTree.Apply2(givenSnap, len(resources))
		var heapParts rt.Map[any, Term] = rt.EmptyMap[any, Term]()
		for _, tpl := range rt.Zip(snapParts, resources) {
			sp, res := tpl.F1, tpl.F2
			var sort Sort
			switch r := res.(type) {
			case *silver.Field:
				sort = NewHeapSort(v.SymbolConverter().ToSort(r.Typ()))
			case *MagicWandIdentifier:
				sort = WandHeapSort
			default:
				sort = PredHeapSort
			}
			heapParts = heapParts.Updated(res, v.Decider().CreateAlias(SnapToHeapObj.Apply(rt.T3[Term, any, Sort](sp, res, sort)), s))
		}
		fakeTerm = HeapMapTermObj.Apply(heapParts)
	} else {
		fakeTerm = givenSnap
	}

	return func(Sort, Verifier) Term { return fakeTerm }
}

/* The maskHeap encoding does not split snapshots per conjunct: all conjuncts are
 * produced from the same per-resource heap map. */
func (x *MaskHeapSnapshotSupporter) CreateSnapshotPair(s *State,
	sf func(Sort, Verifier) Term,
	a0 silver.Exp,
	a1 silver.Exp,
	v Verifier,
	analysisInfos AnalysisInfos) rt.Tuple2[func(Sort, Verifier) Term, func(Sort, Verifier) Term] {

	return rt.T2[func(Sort, Verifier) Term, func(Sort, Verifier) Term](sf, sf)
}
