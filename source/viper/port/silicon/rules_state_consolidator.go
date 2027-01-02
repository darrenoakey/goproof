// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/StateConsolidator.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type StateConsolidationRules interface {
	SymbolicExecutionRules
	Is_StateConsolidationRules()
	Consolidate(s *State, v Verifier) *State
	ConsolidateOptionally(s *State, v Verifier) *State
	Merge(fr FunctionRecorder, s *State, h Heap, newH Heap, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap]
	Merge2(fr FunctionRecorder, s *State, h Heap, ch NonQuantifiedChunk, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap]
	AssumeUpperPermissionBoundForQPFields(s *State, v Verifier, analysisInfos AnalysisInfos) *State
	AssumeUpperPermissionBoundForQPFields2(s *State, heaps []Heap, v Verifier, analysisInfos AnalysisInfos) *State
}

/** Performs the minimal work necessary for any consolidator: merging two heaps combines the chunk
 * collections, but does not merge any chunks or deduce any additional information, e.g. from
 * permission values. All other operations (state consolidation, assuming QP permission bounds)
 * are no-ops.
 */
type MinimalStateConsolidator struct {
	SymbolicExecutionRulesBase
 sourceMinimal *sourceMinimalConsolidatorOwner
}

var _ StateConsolidationRules = &MinimalStateConsolidator{}

func NewMinimalStateConsolidator() *MinimalStateConsolidator {
	x := &MinimalStateConsolidator{}
	x.InitSelf(x)
	return x
}

func (*MinimalStateConsolidator) Is_StateConsolidationRules() {}

func (mc *MinimalStateConsolidator) Consolidate(s *State, v Verifier) *State { if mc.sourceMinimal!=nil{if !sourceMinimalConsolidatorKnown(mc){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Minimal consolidation owner held"})}};return s }
func (mc *MinimalStateConsolidator) ConsolidateOptionally(s *State, v Verifier) *State { return mc.Consolidate(s,v) }

func (mc *MinimalStateConsolidator) Merge(fr FunctionRecorder, s *State, h Heap, newH Heap, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] { mc.requireOrdinaryMinimalConsolidator();
	return rt.T2[FunctionRecorder, Heap](fr, HeapObj.Apply2(rt.Concat(h.Values(), newH.Values())))
}

func (mc *MinimalStateConsolidator) Merge2(fr FunctionRecorder, s *State, h Heap, ch NonQuantifiedChunk, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] { mc.requireOrdinaryMinimalConsolidator();
	return rt.T2[FunctionRecorder, Heap](fr, h.Plus(ch))
}

func (mc *MinimalStateConsolidator) AssumeUpperPermissionBoundForQPFields(s *State, v Verifier, analysisInfos AnalysisInfos) *State { mc.requireOrdinaryMinimalConsolidator();
	return s
}

func (mc *MinimalStateConsolidator) AssumeUpperPermissionBoundForQPFields2(s *State, heaps []Heap, v Verifier, analysisInfos AnalysisInfos) *State { mc.requireOrdinaryMinimalConsolidator();
	return s
}

/** Default implementation that merges as many known-alias chunks as possible, and deduces various
 * additional properties from and about permissions, (non)aliasing, and field values.
 */
type DefaultStateConsolidator struct {
 sourceDefault *sourceDefaultConsolidatorOwner
	SymbolicExecutionRulesBase
	config *Config
}

var _ StateConsolidationRules = &DefaultStateConsolidator{}

func NewDefaultStateConsolidator(config *Config) *DefaultStateConsolidator {
	x := &DefaultStateConsolidator{config: config}
	x.InitSelf(x)
	return x
}

func (*DefaultStateConsolidator) Is_StateConsolidationRules() {}

// Config is the protected val config.
func (dc *DefaultStateConsolidator) Config() *Config { dc.requireOrdinaryDefaultConsolidator();return dc.config }

func (dc *DefaultStateConsolidator) Consolidate(s *State, v Verifier) *State { dc.requireOrdinaryDefaultConsolidator();
	if v.Decider().IsPathMarkedInfeasible() {
		return s
	}

	comLog := NewCommentRecord(rt.Some("state consolidation"), s, v.Decider().Pcs())
	sepIdentifier := v.SymbExLog().OpenScope(comLog)
	analysisInfos := v.Decider().DefaultAnalysisInfos().WithInfo2(
		silver.StringDependencyAnalysisSourceInfoObj.CreateUnique("state consolidation", silver.NoPosition), silver.InternalObj)
	v.Decider().Prover().Comment(func() string { return "[state consolidation]" })
	v.Decider().Prover().Saturate2(dc.Config().ProverSaturationTimeouts().BeforeIteration())

	initialHeaps := rt.Prepend(s.H(), s.ReserveHeaps())

	fr, mergedHeaps := s.FunctionRecorder(), []Heap{}
	for _, h := range initialHeaps {
		shouldContinue := false

		var mergedChunks []Chunk = []Chunk{}
		var destChunks []Chunk = []Chunk{}
		newChunks := h.Values()
		functionRecorder := fr

		fixedPointRound := 0
		for {
			roundLog := NewCommentRecord(rt.Some(fmt.Sprintf("Round %d", fixedPointRound)), s, v.Decider().Pcs())
			roundSepIdentifier := v.SymbExLog().OpenScope(roundLog)

			qvars := rt.Map1(rt.Concat(s.FunctionRecorderQuantifiedVariables(), s.PackagingWandSnapshots()),
				func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return p.F1 })

			_functionRecorder, _mergedChunks, _, snapEqs := dc.singleMerge(functionRecorder, s, destChunks, newChunks, qvars, v, analysisInfos)

			for _, t := range snapEqs.ToSeq() {
				var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
				if dc.DebugOn() {
					debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Snapshot Equations", true))
				}
				v.Decider().Assume2(t, debugExp, analysisInfos)
			}

			functionRecorder = _functionRecorder
			mergedChunks = _mergedChunks
			destChunks = []Chunk{}
			newChunks = mergedChunks
			shouldContinue = snapEqs.NonEmpty()

			v.SymbExLog().CloseScope(roundSepIdentifier)
			fixedPointRound = fixedPointRound + 1
			if !shouldContinue {
				break
			}
		}

		interpreter := NewNonQuantifiedPropertyInterpreter(mergedChunks, v)

		for _, c := range mergedChunks {
			if ch, ok := c.(*BasicChunk); ok {
				resource := Resources.ResourceDescriptions().Apply(ch.ResourceID())
				pathCond := interpreter.BuildPathConditionsForChunk2(ch, resource.InstanceProperties(s.MayAssumeUpperBounds()))
				for _, p := range pathCond {
					var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
					if dc.DebugOn() {
						debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance8(p.F2, p.F2))
					}
					v.Decider().Assume2(v.Decider().AnalysisHooks().WithLabel(p.F1, rt.None[int]()), debugExp, analysisInfos)
				}
			}
		}

		Resources.ResourceDescriptions().Foreach(func(id ResourceID, desc ResourceDescription) {
			pathCond := interpreter.BuildPathConditionsForResource(id, desc.DelayedProperties(s.MayAssumeUpperBounds()))
			for _, p := range pathCond {
				var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
				if dc.DebugOn() {
					debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance8(p.F2, p.F2))
				}
				v.Decider().Assume2(p.F1, debugExp, analysisInfos)
			}
		})

		v.SymbExLog().CloseScope(sepIdentifier)
		fr = functionRecorder
		mergedHeaps = rt.Append(mergedHeaps, HeapObj.Apply2(mergedChunks))
	}

	alreadyRecording := s.IsRecordingHeaps()
	var s1 *State
	if dc.DebugOn() && !alreadyRecording {
		s1 = v.StartKeyHeap(s, v.GetDebugHeapLabel(s, rt.None[Heap]()).GetOrElse(func() string { return "preConsolidateHeapMissing" }), StateConsolidation)
	} else {
		s1 = s
	}
	/* While packaging a wand (s.exhaleExt), the reserve heaps [hUsed, hOps, hLhs, ...] consist of the
	 * three heaps that belong to the package operation, followed by the heaps of the surrounding
	 * state. The facts derived from consolidating the latter (e.g. permission bounds) are sound under the
	 * assumptions made while packaging, and thus useful, but the merged heaps themselves must not be kept:
	 * they are still used after the package operation, where these assumptions (in particular, those
	 * about the wand's LHS) do not necessarily hold.
	 */
	mergedHeapsTail := rt.Tail(mergedHeaps)
	var reserveHeaps []Heap
	if s.ExhaleExt() {
		reserveHeaps = rt.Concat(rt.Take(mergedHeapsTail, 3), rt.Drop(s.ReserveHeaps(), 3))
	} else {
		reserveHeaps = mergedHeapsTail
	}

	s2 := s1.Copy(func(c *StateFields) {
		c.functionRecorder = fr
		c.h = rt.Head(mergedHeaps)
		c.reserveHeaps = reserveHeaps
	})

	s3 := dc.Self().(StateConsolidationRules).AssumeUpperPermissionBoundForQPFields2(s2, mergedHeaps, v, analysisInfos)
	if dc.DebugOn() && !alreadyRecording {
		return v.FinishKeyHeap(s3)
	}
	return s3
}

func (dc *DefaultStateConsolidator) ConsolidateOptionally(s *State, v Verifier) *State { dc.requireOrdinaryDefaultConsolidator();
	if s.Retrying() {
		return dc.Self().(StateConsolidationRules).Consolidate(s, v)
	}
	return s
}

func (dc *DefaultStateConsolidator) Merge2(fr FunctionRecorder, s *State, h Heap, ch NonQuantifiedChunk, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] { dc.requireOrdinaryDefaultConsolidator();
	return dc.Self().(StateConsolidationRules).Merge(fr, s, h, HeapObj.Apply2([]Chunk{ch}), v, analysisInfos)
}

func (dc *DefaultStateConsolidator) Merge(fr1 FunctionRecorder, s *State, h Heap, newH Heap, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] { dc.requireOrdinaryDefaultConsolidator();
	if v.Decider().IsPathMarkedInfeasible() {
		return rt.T2[FunctionRecorder, Heap](fr1, h)
	}

	analysisInfos1 := analysisInfos.AddInfo3("merge", silver.NoPosition, silver.InternalObj.AsDepType())

	mergeLog := NewCommentRecord(rt.Some("Merge"), nil, v.Decider().Pcs())
	sepIdentifier := v.SymbExLog().OpenScope(mergeLog)
	qvars := rt.Map1(rt.Concat(s.FunctionRecorderQuantifiedVariables(), s.PackagingWandSnapshots()),
		func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return p.F1 })
	fr2, mergedChunks, newlyAddedChunks, snapEqs := dc.singleMerge(fr1, s, h.Values(), newH.Values(), qvars, v, analysisInfos1)

	var snapDebug rt.Option[DebugExp] = rt.None[DebugExp]()
	if dc.DebugOn() {
		snapDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Snapshot", true))
	}
	v.Decider().Assume4(snapEqs.ToSeq(), snapDebug, false, analysisInfos1.OverrideDependencyType2(silver.InternalObj))

	interpreter := NewNonQuantifiedPropertyInterpreter(mergedChunks, v)
	for _, c := range newlyAddedChunks {
		if ch, ok := c.(*BasicChunk); ok {
			resource := Resources.ResourceDescriptions().Apply(ch.ResourceID())
			pathCond := interpreter.BuildPathConditionsForChunk2(ch, resource.InstanceProperties(s.MayAssumeUpperBounds()))
			for _, p := range pathCond {
				var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
				if dc.DebugOn() {
					debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance8(p.F2, p.F2))
				}
				v.Decider().Assume2(p.F1, debugExp, analysisInfos1.OverrideDependencyType2(silver.InternalObj))
			}
		}
	}

	v.SymbExLog().CloseScope(sepIdentifier)
	return rt.T2[FunctionRecorder, Heap](fr2, HeapObj.Apply2(mergedChunks))
}

func (dc *DefaultStateConsolidator) singleMerge(fr FunctionRecorder,
	s *State,
	destChunks []Chunk,
	newChunks []Chunk,
	qvars []*Var,
	v Verifier,
	analysisInfos AnalysisInfos) (FunctionRecorder, []Chunk, []Chunk, *InsertionOrderedSet[Term]) {

	mergeLog := NewSingleMergeRecord(rt.Some(destChunks), rt.Some(newChunks), v.Decider().Pcs())
	sepIdentifier := v.SymbExLog().OpenScope(mergeLog)
	// bookkeeper.heapMergeIterations += 1

	fr1 := fr
	accMergedChunks := destChunks
	accNewChunks := []Chunk{}
	accSnapEqs := InsertionOrderedSetObj_Empty[Term]()

	for _, nextChunk := range newChunks {
		/* accMergedChunks: already merged chunks
		 * accNewChunks: newly added chunks
		 * accSnapEqs: collected snapshot equalities
		 * nextChunk: current chunk from the sequence of new chunks/of chunks to merge into the
		 *           sequence of destination chunks
		 */
		infos := v.Decider().DefaultAnalysisInfos().WithInfo2(
			silver.StringDependencyAnalysisSourceInfoObj.CreateUnique("state_consolidation", silver.NoPosition), silver.InternalObj)
		if ch, ok := dc.findMatchingChunk(accMergedChunks, nextChunk, v, infos).Unpack(); ok {
			if res, ok := dc.mergeChunks(fr1, s, ch, nextChunk, qvars, v, infos).Unpack(); ok {
				fr2, newChunk, snapEq := res.F1, res.F2, res.F3
				filtered := []Chunk{}
				for _, c := range accMergedChunks {
					if !rt.Equal(c, ch) {
						filtered = rt.Append(filtered, c)
					}
				}
				fr1 = fr2
				accMergedChunks = rt.Prepend(newChunk, filtered)
				accNewChunks = rt.Prepend(newChunk, accNewChunks)
				for _, se := range snapEq {
					accSnapEqs = accSnapEqs.Incl(se)
				}
			} else {
				accMergedChunks = rt.Prepend(nextChunk, accMergedChunks)
				accNewChunks = rt.Prepend(nextChunk, accNewChunks)
			}
		} else {
			accMergedChunks = rt.Prepend(nextChunk, accMergedChunks)
			accNewChunks = rt.Prepend(nextChunk, accNewChunks)
		}
	}
	v.SymbExLog().CloseScope(sepIdentifier)
	return fr1, accMergedChunks, accNewChunks, accSnapEqs
}

func (dc *DefaultStateConsolidator) findMatchingChunk(chunks []Chunk, chunk Chunk, v Verifier, analysisInfos AnalysisInfos) rt.Option[Chunk] {
	switch c := chunk.(type) {
	case *BasicChunk:
		found := ChunkSupporter.FindChunk(chunks, c.Id(), c.Args(), v, analysisInfos)
		if b, ok := found.Unpack(); ok {
			return rt.Some[Chunk](b)
		}
		return rt.None[Chunk]()
	case QuantifiedChunk:
		found := QuantifiedChunkSupporter.FindChunk(chunks, c, v, analysisInfos)
		if q, ok := found.Unpack(); ok {
			return rt.Some[Chunk](q)
		}
		return rt.None[Chunk]()
	}
	return rt.None[Chunk]()
}

// Merges two chunks that are aliases (i.e. that have the same id and the args are proven to be equal)
// and returns the merged chunk or None, if the chunks could not be merged
func (dc *DefaultStateConsolidator) mergeChunks(fr1 FunctionRecorder, s *State, chunk1 Chunk, chunk2 Chunk, qvars []*Var, v Verifier,
	analysisInfos AnalysisInfos) rt.Option[rt.Tuple3[FunctionRecorder, Chunk, []Term]] {

	result := dc.mergeChunks1(fr1, s, chunk1, chunk2, qvars, v, analysisInfos)
	return result.Map(func(r rt.Tuple3[FunctionRecorder, Chunk, []Term]) rt.Tuple3[FunctionRecorder, Chunk, []Term] {
		return rt.T3(r.F1, r.F2, rt.Map1(r.F3, func(se Term) Term {
			return v.Decider().AnalysisHooks().WithLabel(se, rt.None[int]())
		}))
	})
}

func (dc *DefaultStateConsolidator) mergeChunks1(fr1 FunctionRecorder, s *State, chunk1 Chunk, chunk2 Chunk, qvars []*Var, v Verifier,
	analysisInfos AnalysisInfos) rt.Option[rt.Tuple3[FunctionRecorder, Chunk, []Term]] {

	if l, ok := chunk1.(*BasicChunk); ok {
		if r, ok := chunk2.(*BasicChunk); ok {
			fr2, combinedSnap, snapEq := dc.combineSnapshots(fr1, l.Snap(), r.Snap(), l.Perm(), r.Perm(), qvars, v)

			return rt.Some(rt.T3[FunctionRecorder, Chunk, []Term](fr2, v.ChunkFactory().CreateBasicChunk(l.ResourceID().(BaseID), l.Id().(*BasicChunkIdentifier),
				l.Args(), l.ArgsExp(), combinedSnap, l.SnapExp(), PermPlusObj.Apply(rt.T2[Term, Term](l.Perm(), r.Perm())),
				l.PermExp().Map(func(p1 silver.Exp) silver.Exp {
					return silver.NewPermAdd(p1, r.PermExp().Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
				}), l.Tag(), analysisInfos.OverrideDependencyType2(silver.InternalObj).ForChunk()), []Term{snapEq}))
		}
	}
	/* In the standard QP mode, quantified chunks are only matched by findChunkWithProvenAliases,
	 * i.e. they provably denote the same location(s) and have equal conditions. They can therefore
	 * be merged cheaply by summing their permissions and combining their snapshot maps, without
	 * emitting new summarisation axioms. */
	if l, ok := chunk1.(*QuantifiedFieldChunk); ok {
		if r, ok := chunk2.(*QuantifiedFieldChunk); ok && rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete) {
			rt.Assert(rt.Equal(l.QuantifiedVars(), []*Var{Predef.Qr()}), nil)
			rt.Assert(rt.Equal(r.QuantifiedVars(), []*Var{Predef.Qr()}), nil)
			// We need to use l.perm/r.perm here instead of perm1 and r.permValue since the permission
			// amount might be dependent on the condition/domain
			id1 := l.Id().(*BasicChunkIdentifier)
			fr2, combinedSnap, snapEq := QuantifiedChunkSupporter.CombineFieldSnapshotMaps(fr1, id1.Name(), qvars, l.Fvf(), r.Fvf(), l.Perm(), r.Perm(), v)
			permSum := PermPlusObj.Apply(rt.T2[Term, Term](l.PermValue(), r.PermValue()))
			permSumExp := l.PermValueExp().Map(func(p1 silver.Exp) silver.Exp {
				return silver.NewPermAdd(p1, r.PermValueExp().Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
			bestHints := r.Hints()
			if len(l.Hints()) != 0 {
				bestHints = l.Hints()
			}
			return rt.Some(rt.T3[FunctionRecorder, Chunk, []Term](fr2, v.ChunkFactory().CreateQuantifiedFieldChunk(id1, combinedSnap, l.OrgCondition(),
				l.Condition(), l.ConditionExp(), permSum, permSumExp, l.Invs(), l.SingletonRcvr(), l.SingletonRcvrExp(), l.Tag(), bestHints,
				analysisInfos.OverrideDependencyType2(silver.InternalObj).ForChunk()), []Term{snapEq}))
		}
	}
	if l, ok := chunk1.(*QuantifiedPredicateChunk); ok {
		if r, ok := chunk2.(*QuantifiedPredicateChunk); ok && rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete) {
			id1 := l.Id().(*BasicChunkIdentifier)
			qVars1, qVars2 := rt.Up[Term](l.QuantifiedVars()), rt.Up[Term](r.QuantifiedVars())
			fr2, combinedSnap, snapEq := QuantifiedChunkSupporter.CombinePredicateSnapshotMaps(fr1, id1.Name(), r.QuantifiedVars(), qvars, l.Psf(), r.Psf(),
				Term_Replace2(l.Perm(), qVars1, qVars2), r.Perm(), v)
			permSum := PermPlusObj.Apply(rt.T2[Term, Term](Term_Replace2(l.PermValue(), qVars1, qVars2), r.PermValue()))
			permSumExp := l.PermValueExp().Map(func(p1 silver.Exp) silver.Exp {
				return silver.NewPermAdd(replaceQuantifiedVarExps(p1, l.QuantifiedVarExps().Get(), r.QuantifiedVarExps().Get()), r.PermValueExp().Get(),
					silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
			return rt.Some(rt.T3[FunctionRecorder, Chunk, []Term](fr2, v.ChunkFactory().CreateQuantifiedPredicateChunk(id1, r.QuantifiedVars(),
				r.QuantifiedVarExps(), combinedSnap, r.OrgCondition(), r.Condition(), r.ConditionExp(), permSum, permSumExp, r.Invs(),
				r.SingletonArgs(), r.SingletonArgExps(), r.Tag(), r.Hints(),
				analysisInfos.OverrideDependencyType2(silver.InternalObj).ForChunk()), []Term{snapEq}))
		}
	}
	l, ok1 := chunk1.(QuantifiedBasicChunk)
	r, ok2 := chunk2.(QuantifiedBasicChunk)
	if !ok1 || !ok2 {
		panic(rt.NewMatchError(rt.T2(chunk1, chunk2)))
	}
	if rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete) {
		return rt.None[rt.Tuple3[FunctionRecorder, Chunk, []Term]]()
	}

	replacedPerm := Term_Replace2(r.Perm(), rt.Up[Term](r.QuantifiedVars()), rt.Up[Term](l.QuantifiedVars()))
	replacedPermExp := r.PermExp().Map(func(p2 silver.Exp) silver.Exp {
		return replaceQuantifiedVarExps(p2, r.QuantifiedVarExps().Get(), l.QuantifiedVarExps().Get())
	})
	permSum := PermPlusObj.Apply(rt.T2[Term, Term](l.Perm(), replacedPerm))
	permSumExp := l.PermExp().Map(func(p1 silver.Exp) silver.Exp {
		return silver.NewPermAdd(p1, replacedPermExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
	combinedHints := rt.Concat(l.Hints(), r.Hints())
	condExp := l.PermExp().Map(func(_ silver.Exp) silver.Exp {
		return silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
	/* The merged chunk retains the inverse functions of both origin chunks; see the
	 * documentation of InverseFunctions. */
	combinedInvs := rt.Concat(l.Invs(), r.Invs())
	/* The merged chunk may only be considered a singleton chunk if both parts syntactically
	 * denote the same single location. In all other cases (e.g. a singleton merged into a
	 * genuinely quantified chunk via a tag or original-condition match, which does not guarantee
	 * equal receivers), the result must be treated as a general quantified chunk: downstream
	 * code (e.g. NonQuantifiedPropertyInterpreter, chunk order heuristics) relies on
	 * singletonArguments being a single argument tuple that covers the chunk's entire
	 * permission footprint. */
	combinedRecvr := rt.None[[]Term]()
	if lsa, ok := l.SingletonArguments().Unpack(); ok {
		if rsa, ok := r.SingletonArguments().Unpack(); ok && rt.Equal(lsa, rsa) {
			combinedRecvr = rt.Some(lsa)
		}
	}
	combinedRecvrExp := rt.None[[]silver.Exp]()
	if lsae, ok := l.SingletonArgumentExps().Unpack(); ok && r.SingletonArgumentExps().IsDefined() && combinedRecvr.IsDefined() {
		combinedRecvrExp = rt.Some(lsae)
	}
	var resource silver.Resource
	var formalQVars []*Var
	switch l.ResourceID().(type) {
	case *FieldIDT:
		resource, formalQVars = s.Program().FindField(rt.Str(l.Id())), []*Var{Predef.Qr()}
	case *PredicateIDT:
		predicate := s.Program().FindPredicate(rt.Str(l.Id()))
		resource, formalQVars = predicate, s.PredicateFormalVarMap().Apply(predicate.Name())
	case *MagicWandIDT:
		wand := s.Program().MagicWandStructures()[l.Id().(*MagicWandIdentifier).HashCode()]
		bodyVars := wand.SubexpressionsToEvaluate(s.Program())
		formalVars := make([]*Var, 0, len(bodyVars))
		for i := range bodyVars {
			formalVars = append(formalVars, VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply(fmt.Sprintf("x%d", i)), v.SymbolConverter().ToSort(bodyVars[i].Typ()), false)))
		}
		resource, formalQVars = wand, formalVars
	default:
		panic(rt.NewMatchError(l.ResourceID()))
	}
	sm, valueDefinitions_, optSmDomainDefinition := QuantifiedChunkSupporter.Summarise(s, []QuantifiedBasicChunk{l, r}, formalQVars, resource, rt.None[Term](), v)
	valueDefinitions := rt.Up[Term](valueDefinitions_)
	fr3 := s.FunctionRecorder().RecordFvfAndDomain(NewSnapshotMapDefinition(resource, sm, valueDefinitions, optSmDomainDefinition))
	switch l.ResourceID().(type) {
	case *FieldIDT:
		return rt.Some(rt.T3[FunctionRecorder, Chunk, []Term](fr3, v.ChunkFactory().CreateQuantifiedFieldChunk(NewBasicChunkIdentifier(rt.Str(l.Id())), sm,
			l.OrgCondition(), TrueObj, condExp, permSum, permSumExp, combinedInvs, combinedRecvr.Map(rt.Head[Term]), combinedRecvrExp.Map(rt.Head[silver.Exp]),
			l.Tag(), combinedHints, analysisInfos.ForChunk()), valueDefinitions))
	case *PredicateIDT:
		return rt.Some(rt.T3[FunctionRecorder, Chunk, []Term](fr3, v.ChunkFactory().CreateQuantifiedPredicateChunk(NewBasicChunkIdentifier(rt.Str(l.Id())),
			l.QuantifiedVars(), l.QuantifiedVarExps(), sm, l.OrgCondition(), TrueObj, condExp, permSum, permSumExp, combinedInvs, combinedRecvr, combinedRecvrExp,
			l.Tag(), combinedHints, analysisInfos.ForChunk()), valueDefinitions))
	case *MagicWandIDT:
		return rt.Some(rt.T3[FunctionRecorder, Chunk, []Term](fr3, v.ChunkFactory().CreateQuantifiedMagicWandChunk(
			MagicWandIdentifierObj.Apply(resource.(*silver.MagicWand), s.Program()),
			l.QuantifiedVars(), l.QuantifiedVarExps(), sm, l.OrgCondition(), permSum, permSumExp, combinedInvs, combinedRecvr, combinedRecvrExp,
			l.Tag(), combinedHints, analysisInfos.ForChunk()), valueDefinitions))
	}
	panic(rt.NewMatchError(l.ResourceID()))
}

// replaceQuantifiedVarExps is e.replace(originals.zip(replacements).toMap).
func replaceQuantifiedVarExps(e silver.Exp, originals []*silver.LocalVarDecl, replacements []*silver.LocalVarDecl) silver.Exp {
	pairs := []rt.Tuple2[*silver.LocalVarDecl, silver.Node]{}
	for i := range min(len(originals), len(replacements)) {
		pairs = append(pairs, rt.T2[*silver.LocalVarDecl, silver.Node](originals[i], replacements[i]))
	}
	return rt.As[silver.Exp](silver.Node_Replace2(e, rt.MapOf(pairs...)))
}

/** Merge the snapshots of two chunks that denote the same location, i.e. whose ids and arguments
 * are known to be equal.
 *
 * @param fr The functionRecorder to use when new snapshots are generated.
 * @param t1 The first chunk's snapshot.
 * @param t2 The second chunk's snapshot.
 * @param p1 The first chunk's permission amount.
 * @param p2 The second chunk's permission amount.
 * @param qvars Quantified variables in the current context.
 * @param v The verifier to use.
 * @return A tuple (fr, snap, def) of functionRecorder, a snapshot snap and a term def constraining snap.
 */
func (dc *DefaultStateConsolidator) combineSnapshots(fr FunctionRecorder, t1 Term, t2 Term, p1 Term, p2 Term, qvars []*Var, v Verifier) (FunctionRecorder, Term, Term) {
	b1 := Perms.IsPositive(p1)
	b2 := Perms.IsPositive(p2)
	if _, isTrue := b1.(*TrueObjT); isTrue {
		return fr, t1, ImpliesObj.Apply(rt.T2[Term, Term](b2, EqualsObj.Apply(t1, t2)))
	}
	if _, isTrue := b2.(*TrueObjT); isTrue {
		return fr, t2, ImpliesObj.Apply(rt.T2[Term, Term](b1, EqualsObj.Apply(t2, t1)))
	}
	/*
	 * Since it is not definitely known whether p1 and p2 are positive,
	 * we have to introduce a fresh snapshot. Note that it is not sound
	 * to use t1 or t2 and constrain it.
	 */
	t3 := v.Decider().AppliedFresh("ms", t1.Sort(), rt.Up[Term](qvars))
	conj := AndObj.Apply(
		ImpliesObj.Apply(rt.T2[Term, Term](b1, EqualsObj.Apply(t3, t1))),
		ImpliesObj.Apply(rt.T2[Term, Term](b2, EqualsObj.Apply(t3, t2))))
	newFr := fr.RecordPathSymbol(t3.Applicable().(Function)).RecordConstraint(conj)
	return newFr, t3, conj
}

func (dc *DefaultStateConsolidator) AssumeUpperPermissionBoundForQPFields(s *State, v Verifier, analysisInfos AnalysisInfos) *State { dc.requireOrdinaryDefaultConsolidator();
	return dc.Self().(StateConsolidationRules).AssumeUpperPermissionBoundForQPFields2(s, rt.Prepend(s.H(), s.ReserveHeaps()), v, analysisInfos)
}

func (dc *DefaultStateConsolidator) AssumeUpperPermissionBoundForQPFields2(s *State, heaps []Heap, v Verifier, analysisInfos AnalysisInfos) *State { dc.requireOrdinaryDefaultConsolidator();
	si := s
	for _, heap := range heaps {
		qfChunks := []*QuantifiedFieldChunk{}
		for _, c := range heap.Values() {
			if qf, ok := c.(*QuantifiedFieldChunk); ok {
				qfChunks = rt.Append(qfChunks, qf)
			}
		}

		receiver := Predef.Qr()
		receiverExp := silver.NewLocalVarDecl(receiver.Id().Name(), silver.Ref, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		args := []*Var{receiver}
		chunksPerField := rt.GroupBy(qfChunks, func(ch *QuantifiedFieldChunk) string { return ch.Id().(*BasicChunkIdentifier).Name() })

		// Iterate over all fields f and effectively assume "forall x :: {x.f} perm(x.f) <= write"
		// for each field. Nearly identical to what the evaluator does for perm(x.f) if f is
		// a QP field.
		chunksPerField.Foreach(func(fieldName string, fieldChunks []*QuantifiedFieldChunk) {
			field := s.Program().FindField(fieldName)
			sn, smDef, pmDef := QuantifiedChunkSupporter.HeapSummarisingMaps(si, field, args, rt.Up[QuantifiedBasicChunk](fieldChunks), v, rt.None[Term](), rt.None[[]Term]())
			sf := sn

			if rt.Exists(sn.HeapDependentTriggers().ToSeq(), func(r any) bool {
				f, ok := r.(*silver.Field)
				return ok && f.Name() == fieldName
			}) {
				trigger := FieldTriggerObj.Apply(rt.T3[string, Term, Term](field.Name(), smDef.Sm(), receiver))
				currentPermAmount := PermLookupObj.Apply(rt.T3[string, Term, Term](field.Name(), pmDef.Pm(), receiver))
				v.Decider().Prover().Comment(func() string { return "Assume upper permission bound for field " + field.Name() })

				var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
				if dc.DebugOn() {
					if sf.IsRecordingHeaps() {
						sf = v.RecordIntermediateHeap2(sf, StateConsolidation)
					}
					fieldAccess := silver.NewFieldAccess(receiverExp.LocalVar(), field, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					currentPerm := silver.NewCurrentPerm(fieldAccess, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					permExp := silver.NewDebugLabelledOld(currentPerm, v.GetDebugOldLabel(sf, silver.NoPosition, rt.None[Heap]()), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					fullPerm := silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					le := silver.NewPermLeCmp(permExp, fullPerm, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					exp := silver.NewForall([]*silver.LocalVarDecl{receiverExp}, []*silver.Trigger{}, le, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance7(exp, exp))
				}
				v.Decider().Assume2(
					Forall.Apply2(receiver, PermAtMostObj.Apply(rt.T2[Term, Term](currentPermAmount, FullPerm)), NewTrigger(trigger), "qp-fld-prm-bnd"),
					debugExp, analysisInfos.OverrideDependencyType2(silver.InternalObj))
			} else {
				/*
				   If we don't use heap-dependent triggers, the trigger x.f does not work. Instead, we assume the permission
				   bound explicitly for each singleton chunk receiver, and for each chunk, triggering on its inverse functions.
				   That is, we assume
				   forall r: Ref :: {inv(r)} perm(x.f) <= write
				*/
				for _, chunk := range fieldChunks {
					/* Only assume the quantified bound for chunks that have inverse functions to trigger
					 * on: an untriggered quantifier here severely degrades prover performance. Singleton
					 * chunks instead get the pointwise bound below; chunks with neither inverse functions
					 * nor a singleton receiver (which can result from merging chunks in the greedy QP
					 * modes) get no bound assumption. */
					if len(chunk.Invs()) > 0 {
						chunkReceivers := []Term{}
						for _, inv := range chunk.Invs() {
							for _, app := range inv.QvarsToInversesOf2(rt.Up[Term](chunk.QuantifiedVars())).Values() {
								chunkReceivers = append(chunkReceivers, app)
							}
						}
						triggers := rt.Map1(chunkReceivers, func(r Term) *Trigger { return NewTrigger(r) })
						currentPermAmount := PermLookupObj.Apply(rt.T3[string, Term, Term](field.Name(), pmDef.Pm(), rt.Head(chunk.QuantifiedVars())))
						v.Decider().Prover().Comment(func() string { return "Assume upper permission bound for field " + field.Name() })
						var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
						if dc.DebugOn() {
							if sf.IsRecordingHeaps() {
								sf = v.RecordIntermediateHeap2(sf, StateConsolidation)
							}
							chunkReceiverExp := rt.Head(chunk.QuantifiedVarExps().Get()).LocalVar()
							fieldAccess := silver.NewFieldAccess(chunkReceiverExp, field, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							var permExp silver.Exp = silver.NewCurrentPerm(fieldAccess, chunkReceiverExp.Pos(), chunkReceiverExp.Info(), chunkReceiverExp.ErrT())
							permExp = silver.NewDebugLabelledOld(permExp, v.GetDebugOldLabel(sf, silver.NoPosition, rt.None[Heap]()), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							fullPerm := silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							le := silver.NewPermLeCmp(permExp, fullPerm, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							exp := silver.NewForall(chunk.QuantifiedVarExps().Get(), []*silver.Trigger{}, le, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance7(exp, exp))
						}
						v.Decider().Assume2(
							Forall.Apply11(chunk.QuantifiedVars(), PermAtMostObj.Apply(rt.T2[Term, Term](currentPermAmount, FullPerm)), triggers, "qp-fld-prm-bnd"),
							debugExp, analysisInfos.OverrideDependencyType2(silver.InternalObj))
					}

					chunk.SingletonRcvr().Foreach(func(rcvr Term) {
						var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
						if dc.DebugOn() {
							if sf.IsRecordingHeaps() {
								sf = v.RecordIntermediateHeap2(sf, StateConsolidation)
							}
							fieldAccess := silver.NewFieldAccess(chunk.SingletonRcvrExp().Get(), field, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							permExp := silver.NewDebugLabelledOld(silver.NewCurrentPerm(fieldAccess, silver.NoPosition, silver.NoInfo, silver.NoTrafos), v.GetDebugOldLabel(sf, silver.NoPosition, rt.None[Heap]()), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							fullPerm := silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							le := silver.NewPermLeCmp(permExp, fullPerm, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
							debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance7(le, le))
						}
						v.Decider().Assume2(
							PermAtMostObj.Apply(rt.T2[Term, Term](PermLookupObj.Apply(rt.T3[string, Term, Term](field.Name(), pmDef.Pm(), rcvr)), FullPerm)),
							debugExp, analysisInfos)
					})
				}
			}

			si = sf
		})
	}
	return si
}

// partition divides a heap into its non-quantified chunks and all other chunks.
func (dc *DefaultStateConsolidator) partition(h Heap) rt.Tuple2[[]NonQuantifiedChunk, []Chunk] {
	nonQuantifiedChunks := []NonQuantifiedChunk{}
	otherChunks := []Chunk{}

	for _, c := range h.Values() {
		if ch, ok := c.(NonQuantifiedChunk); ok {
			nonQuantifiedChunks = rt.Prepend(ch, nonQuantifiedChunks)
		} else {
			otherChunks = rt.Prepend(c, otherChunks)
		}
	}

	return rt.T2[[]NonQuantifiedChunk, []Chunk](nonQuantifiedChunks, otherChunks)
}

/** A variant of [[DefaultStateConsolidator]]:
 *   - Merging heaps and assuming QP permission bounds is equally complete
 *   - State consolidation is equally complete, but only performed when Silicon is retrying
 *     an assertion/operation
 */
type RetryingStateConsolidator struct {
	DefaultStateConsolidator
}

var _ StateConsolidationRules = &RetryingStateConsolidator{}

func NewRetryingStateConsolidator(config *Config) *RetryingStateConsolidator {
	x := &RetryingStateConsolidator{}
	x.DefaultStateConsolidator.config = config
	x.InitSelf(x)
	return x
}

func (rc *RetryingStateConsolidator) Consolidate(s *State, v Verifier) *State {
	if s.Retrying() {
		return rc.DefaultStateConsolidator.Consolidate(s, v)
	}
	return s
}

func (rc *RetryingStateConsolidator) ConsolidateOptionally(s *State, v Verifier) *State {
	return rc.Self().(StateConsolidationRules).Consolidate(s, v)
}

/** A variant of [[RetryingStateConsolidator]] that differs only in that optional state consolidations (i.e.,
 * ones not triggered by a verification failure) are not performed at all.
 */
type RetryingFailOnlyStateConsolidator struct {
	RetryingStateConsolidator
}

var _ StateConsolidationRules = &RetryingFailOnlyStateConsolidator{}

func NewRetryingFailOnlyStateConsolidator(config *Config) *RetryingFailOnlyStateConsolidator {
	x := &RetryingFailOnlyStateConsolidator{}
	x.RetryingStateConsolidator.DefaultStateConsolidator.config = config
	x.InitSelf(x)
	return x
}

func (rc *RetryingFailOnlyStateConsolidator) ConsolidateOptionally(s *State, v Verifier) *State {
	return s
}

/** A variant of [[DefaultStateConsolidator]]:
 *   - Merging heaps and assuming QP permission bounds is equally complete
 *   - State consolidation is equally complete, but only performed when Silicon is retrying
 *     an assertion/operation for the last time.
 */
type LastRetryStateConsolidator struct {
	DefaultStateConsolidator
}

var _ StateConsolidationRules = &LastRetryStateConsolidator{}

func NewLastRetryStateConsolidator(config *Config) *LastRetryStateConsolidator {
	x := &LastRetryStateConsolidator{}
	x.DefaultStateConsolidator.config = config
	x.InitSelf(x)
	return x
}

func (lc *LastRetryStateConsolidator) Consolidate(s *State, v Verifier) *State {
	if s.IsLastRetry() {
		return lc.DefaultStateConsolidator.Consolidate(s, v)
	}
	return s
}

func (lc *LastRetryStateConsolidator) ConsolidateOptionally(s *State, v Verifier) *State {
	return lc.Self().(StateConsolidationRules).Consolidate(s, v)
}

/** A variant of [[LastRetryStateConsolidator]] that differs only in that optional state consolidations (i.e.,
 * ones not triggered by a verification failure) are not performed at all.
 */
type LastRetryFailOnlyStateConsolidator struct {
	LastRetryStateConsolidator
}

var _ StateConsolidationRules = &LastRetryFailOnlyStateConsolidator{}

func NewLastRetryFailOnlyStateConsolidator(config *Config) *LastRetryFailOnlyStateConsolidator {
	x := &LastRetryFailOnlyStateConsolidator{}
	x.LastRetryStateConsolidator.DefaultStateConsolidator.config = config
	x.InitSelf(x)
	return x
}

func (lc *LastRetryFailOnlyStateConsolidator) ConsolidateOptionally(s *State, v Verifier) *State {
	return s
}

/** A variant of [[RetryingStateConsolidator]] and [[MinimalStateConsolidator]]:
 *   - Consolidations are equivalent to [[RetryingStateConsolidator]]
 *   - Merging heaps and assuming QP permission bounds is equivalent to [[MinimalStateConsolidator]]
 */
type MinimalRetryingStateConsolidator struct {
	RetryingStateConsolidator
}

var _ StateConsolidationRules = &MinimalRetryingStateConsolidator{}

func NewMinimalRetryingStateConsolidator(config *Config) *MinimalRetryingStateConsolidator {
	x := &MinimalRetryingStateConsolidator{}
	x.RetryingStateConsolidator.DefaultStateConsolidator.config = config
	x.InitSelf(x)
	return x
}

func (mc *MinimalRetryingStateConsolidator) Merge(fr FunctionRecorder, s *State, h Heap, newH Heap, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] {
	return rt.T2[FunctionRecorder, Heap](fr, HeapObj.Apply2(rt.Concat(h.Values(), newH.Values())))
}

func (mc *MinimalRetryingStateConsolidator) Merge2(fr FunctionRecorder, s *State, h Heap, ch NonQuantifiedChunk, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] {
	return rt.T2[FunctionRecorder, Heap](fr, h.Plus(ch))
}

func (mc *MinimalRetryingStateConsolidator) AssumeUpperPermissionBoundForQPFields(s *State, v Verifier, analysisInfos AnalysisInfos) *State {
	return s
}

func (mc *MinimalRetryingStateConsolidator) AssumeUpperPermissionBoundForQPFields2(s *State, heaps []Heap, v Verifier, analysisInfos AnalysisInfos) *State {
	return s
}

/** A variant of [[DefaultStateConsolidator]] that aims to work best when Silicon is run in
 * more complete exhale mode:
 *   - Merging heaps and assuming QP permission bounds is equivalent to [[DefaultStateConsolidator]]
 *   - State consolidation is only performed when Silicon is retrying, and it only deduces
 *     assumptions about non-QP permission bounds
 *     (by calling [[moreCompleteExhaleSupporter.assumeFieldPermissionUpperBounds]])
 */
type MoreComplexExhaleStateConsolidator struct {
	DefaultStateConsolidator
}

var _ StateConsolidationRules = &MoreComplexExhaleStateConsolidator{}

func NewMoreComplexExhaleStateConsolidator(config *Config) *MoreComplexExhaleStateConsolidator {
	x := &MoreComplexExhaleStateConsolidator{}
	x.DefaultStateConsolidator.config = config
	x.InitSelf(x)
	return x
}

func (mc *MoreComplexExhaleStateConsolidator) Consolidate(s *State, v Verifier) *State {
	// NOTE: Skipping most of what the regular state consolidation performs results in
	// incompletenesses. E.g. when using quantified permissions, the state consolidation
	// will, among other things, assume non-aliasing for receivers of *singleton quantified
	// field chunks* whose permissions would sum up to more than full permission.
	// This, e.g. causes method test15 from test
	//   silver\src\test\resources\quantifiedpermissions\sets\generalised_shape.sil
	// to fail.

	analysisInfos := v.Decider().DefaultAnalysisInfos().WithInfo2(
		silver.StringDependencyAnalysisSourceInfoObj.CreateUnique("state consolidation", silver.NoPosition), silver.InternalObj)

	if s.Retrying() {
		// TODO: apply to all heaps (s.h +: s.reserveHeaps, as done below)
		// NOTE: Doing this regardless of s.retrying might improve completeness in certain (rare) cases
		MoreCompleteExhaleSupporter().AssumeFieldPermissionUpperBounds(s.H(), v, analysisInfos)
	}

	return s
}

// MaskHeapStateConsolidator is the class MaskHeapStateConsolidator.
type MaskHeapStateConsolidator struct {
	MinimalStateConsolidator
}

var _ StateConsolidationRules = &MaskHeapStateConsolidator{}

func NewMaskHeapStateConsolidator() *MaskHeapStateConsolidator {
	x := &MaskHeapStateConsolidator{}
	x.InitSelf(x)
	return x
}

func (mc *MaskHeapStateConsolidator) Merge2(fr FunctionRecorder, s *State, h Heap, ch NonQuantifiedChunk, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

func (mc *MaskHeapStateConsolidator) Merge(fr FunctionRecorder, s *State, h Heap, newH Heap, v Verifier, analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] {
	return rt.T2[FunctionRecorder, Heap](fr, MaskHeapSupporter.MergeWandHeaps(h, newH, v, rt.Some(s), analysisInfos))
}
