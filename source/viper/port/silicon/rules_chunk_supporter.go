// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/ChunkSupporter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ChunkSupportRules interface {
	SymbolicExecutionRules
	Is_ChunkSupportRules()
	Consume(s *State,
		h Heap,
		resource silver.Resource,
		args []Term,
		argsExp rt.Option[[]silver.Exp],
		perms Term,
		permsExp rt.Option[silver.Exp],
		returnSnap bool,
		ve silver.VerificationError,
		v Verifier,
		description string,
		analysisInfos AnalysisInfos,
		Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult

	Produce(s *State, h Heap, ch NonQuantifiedChunk, v Verifier,
		Q func(*State, Heap, Verifier) VerificationResult) VerificationResult

	Lookup(s *State,
		h Heap,
		resource silver.Resource,
		args []Term,
		argsExp rt.Option[[]silver.Exp],
		ve silver.VerificationError,
		v Verifier,
		analysisInfos AnalysisInfos,
		Q func(*State, Heap, Term, Verifier) VerificationResult) VerificationResult

	// FindChunk is the erased form of the generic Scala member findChunk[CH <: NonQuantifiedChunk].
	FindChunk(chunks []Chunk, id ChunkIdentifer, args []Term, v Verifier, analysisInfos AnalysisInfos) rt.Option[NonQuantifiedChunk]
	// FindChunksWithID is the erased form of findChunksWithID[CH <: NonQuantifiedChunk].
	FindChunksWithID(chunks []Chunk, id ChunkIdentifer) []NonQuantifiedChunk
}

// ChunkSupporterT is the object chunkSupporter.
type ChunkSupporterT struct {
	SymbolicExecutionRulesBase
}

var ChunkSupporter = newChunkSupporterT()

func newChunkSupporterT() *ChunkSupporterT {
	x := &ChunkSupporterT{}
	x.InitSelf(x)
	return x
}

func (*ChunkSupporterT) Is_ChunkSupportRules() {}

func (cs *ChunkSupporterT) Consume(s *State,
	h Heap,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	perms Term,
	permsExp rt.Option[silver.Exp],
	returnSnap bool,
	ve silver.VerificationError,
	v Verifier,
	description string,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return true }, false, func() AnalysisInfos { return analysisInfos }) {
		var unit rt.Option[Term] = rt.None[Term]()
		if returnSnap {
			unit = rt.Some[Term](UnitObj)
		}
		return Q(s, h, unit, v)
	}

	return cs.consume2(s, h, resource, args, argsExp, perms, permsExp, returnSnap, ve, v, analysisInfos,
		func(s2 *State, h2 Heap, optSnap rt.Option[Term], v2 Verifier) VerificationResult {
			if snap, ok := optSnap.Unpack(); ok {
				return Q(s2, h2, rt.Some(snap.Convert(Snap)), v2)
			} else if returnSnap {
				/* Not having consumed anything could mean that we are in an infeasible
				 * branch, or that the permission amount to consume was zero.
				 *
				 * [MS 2022-01-28] Previously, a a fresh snapshot was retured, which also had to be
				 * registered with the function recorder. However, since nothing was consumed,
				 * returning the unit snapshot seems more appropriate.
				 */
				var ptype rt.Option[silver.PType] = rt.None[silver.PType]()
				if cs.DebugOn() {
					ptype = rt.Some[silver.PType](silver.NewPUnknown())
				}
				fresh := v2.Decider().Fresh3(Snap, ptype)
				s3 := s2.Copy(func(c *StateFields) {
					c.functionRecorder = s2.FunctionRecorder().RecordFreshSnapshot(fresh.Applicable())
				})
				return Q(s3, h2, rt.Some[Term](fresh), v2)
			} else {
				return Q(s2, h2, rt.None[Term](), v2)
			}
		})
}

func (cs *ChunkSupporterT) consume2(s *State,
	h Heap,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	perms Term,
	permsExp rt.Option[silver.Exp],
	returnSnap bool,
	ve silver.VerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	id := ChunkIdentifier.Apply(resource, s.Program())
	if s.ExhaleExt() {
		failure := cs.Self().(SymbolicExecutionRules).CreateFailure3(ve, v, s, "chunk consume in package")
		return MagicWandSupporter_Transfer[NonQuantifiedChunk](MagicWandSupporter, s, perms, permsExp, failure, []*Var{}, v, analysisInfos,
			func(s1 *State, h1 Heap, p1 Term, e1 rt.Option[silver.Exp], v1 Verifier) rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]] {
				res := cs.consumeGreedy(s1, h1, id, args, p1, e1, v1, analysisInfos)
				return rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]]{F1: res.F1, F2: res.F2, F3: res.F3, F4: res.F4}
			},
			func(s1 *State, chs []NonQuantifiedChunk, v1 Verifier) VerificationResult {
				if returnSnap {
					var last rt.Option[Term] = rt.None[Term]()
					if len(chs) > 0 {
						last = rt.Some[Term](chs[len(chs)-1].Snap())
					}
					return Q(s1, h, last, v1)
				}
				return Q(s1, h, rt.None[Term](), v1)
			})
	}
	return ExecutionFlowController.TryOrFail2(s.Copy(func(c *StateFields) { c.h = h }), v,
		func(s1 *State, v1 Verifier, QS func(*State, any, any, Verifier) VerificationResult) VerificationResult {
			if s1.MoreCompleteExhale() {
				return MoreCompleteExhaleSupporter().ConsumeComplete(s1, s1.H(), resource, args, argsExp, perms, permsExp, returnSnap, ve, v1, analysisInfos,
					func(s2 *State, h2 Heap, snap2 rt.Option[Term], v2 Verifier) VerificationResult {
						return QS(s2.Copy(func(c *StateFields) { c.h = s.H() }), h2, snap2, v2)
					})
			}
			consumed := cs.consumeGreedy(s1, s1.H(), id, args, perms, permsExp, v1, analysisInfos)
			res, s2, h2, optCh2 := consumed.F1, consumed.F2, consumed.F3, consumed.F4
			switch {
			case res.IsComplete():
				var snap rt.Option[Term] = rt.None[Term]()
				if ch, ok := optCh2.Unpack(); ok && returnSnap {
					chunkSnap := ch.Snap()
					if v1.Decider().Check(Perms.IsPositive(perms), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
						snap = rt.Some(chunkSnap)
					} else {
						snap = rt.Some[Term](IteObj.Apply(rt.T3[Term, Term, Term](
							Perms.IsPositive(perms), chunkSnap.Convert(Snap), UnitObj)))
					}
				}
				return QS(s2.Copy(func(c *StateFields) { c.h = s.H() }), h2, snap, v1)
			case v1.Decider().CheckSmoke(analysisInfos, true):
				return InfeasiblePath.ContinueIfExplorationEnabled(func() VerificationResult { return NewSuccess() /* TODO: Mark branch as dead? */ }, false,
					func() VerificationResult {
						return QS(s2.Copy(func(c *StateFields) { c.h = s.H() }), h2, rt.None[Term](), v1)
					})
			default:
				failure := cs.Self().(SymbolicExecutionRules).CreateFailure4(ve, v1, s1, "consuming chunk", true)
				cs.Self().(SymbolicExecutionRules).RecordFailedFalseAssertion(s1, v1, analysisInfos)
				return InfeasiblePath.ContinueAfterFailure(failure, s1, v1, func() VerificationResult {
					return QS(s1.Copy(func(c *StateFields) { c.h = s.H() }), s1.H(), rt.None[Term](), v1)
				})
			}
		},
		func(s1 *State, r1 any, r2 any, v1 Verifier) VerificationResult {
			return Q(s1, rt.As[Heap](r1), rt.As[rt.Option[Term]](r2), v1)
		})
}

func (cs *ChunkSupporterT) consumeGreedy(s *State,
	h Heap,
	id ChunkIdentifer,
	args []Term,
	perms Term,
	permsExp rt.Option[silver.Exp],
	v Verifier,
	analysisInfos AnalysisInfos) rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]] {

	consumeExact := Utils.ConsumeExactRead(perms, s.ConstrainableARPs())

	assumeProperties := func(chunk NonQuantifiedChunk, heap Heap) {
		interpreter := NewNonQuantifiedPropertyInterpreter(heap.Values(), v)
		resource := Resources.ResourceDescriptions().Apply(chunk.ResourceID())
		pathCond := interpreter.BuildPathConditionsForChunk2(chunk, resource.InstanceProperties(s.MayAssumeUpperBounds()))
		for _, pc := range pathCond {
			var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
			if cs.DebugOn() {
				debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance8(pc.F2, pc.F2))
			}
			v.Decider().Assume2(pc.F1, debugExp, analysisInfos)
		}
	}

	findRes := cs.FindChunk(h.Values(), id, args, v, analysisInfos)
	if ch, found := findRes.Unpack(); found {
		nonQCh := ch
		if s.AssertReadAccessOnly() {
			if v.Decider().Check(ImpliesObj.Apply(rt.T2[Term, Term](Perms.IsPositive(perms), Perms.IsPositive(nonQCh.Perm()))),
				VerifierObj.Config().AssertTimeout().GetOrElse(func() int { return 0 }), analysisInfos) {
				return rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]]{F1: NewComplete(), F2: s, F3: h, F4: rt.Some(nonQCh)}
			}
			return rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]]{F1: NewIncomplete(perms, permsExp), F2: s, F3: h, F4: rt.None[NonQuantifiedChunk]()}
		} else if consumeExact {
			toTake := PermMinObj.Apply(rt.T2[Term, Term](nonQCh.Perm(), perms))
			var toTakeExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pe, ok := permsExp.Unpack(); ok {
				toTakeExp = rt.Some(Ast.BuildMinExp([]silver.Exp{nonQCh.PermExp().Get(), pe}, silver.Perm))
			}
			var newPermExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pe, ok := permsExp.Unpack(); ok {
				newPermExp = rt.Some[silver.Exp](silver.NewPermSub(nonQCh.PermExp().Get(), toTakeExp.Get(), pe.Pos(), pe.Info(), pe.ErrT()))
			}
			newChunk := v.ChunkFactory().WithPermNonQuantifiedChunk(nonQCh, PermMinusObj.Apply(rt.T2[Term, Term](nonQCh.Perm(), toTake)), newPermExp, analysisInfos.ForChunk())
			takenChunk := rt.Some(v.ChunkFactory().WithPermNonQuantifiedChunk(nonQCh, toTake, toTakeExp, analysisInfos.ForExhaledChunk()))
			newHeap := h.Minus(nonQCh)
			if !v.Decider().Check(EqualsObj.Apply(newChunk.Perm(), NoPerm), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos.OverrideDependencyType2(silver.InternalObj)) {
				newHeap = newHeap.Plus(newChunk)
				assumeProperties(newChunk, newHeap)
			}
			var remainingExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pe, ok := permsExp.Unpack(); ok {
				remainingExp = rt.Some[silver.Exp](silver.NewPermSub(pe, toTakeExp.Get(), pe.Pos(), pe.Info(), pe.ErrT()))
			}
			return rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]]{
				F1: ConsumptionResultObj.Apply(PermMinusObj.Apply(rt.T2[Term, Term](perms, toTake)), remainingExp, []*Var{}, v, 0, analysisInfos),
				F2: s, F3: newHeap, F4: takenChunk}
		}
		if v.Decider().Check(NotObj.Apply(EqualsObj.Apply(nonQCh.Perm(), NoPerm)), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
			var constraintExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pe, ok := permsExp.Unpack(); ok {
				constraintExp = rt.Some[silver.Exp](silver.NewPermLtCmp(pe, nonQCh.PermExp().Get(), pe.Pos(), pe.Info(), pe.ErrT()))
			}
			var permLessDebug rt.Option[DebugExp] = rt.None[DebugExp]()
			if cs.DebugOn() {
				permLessDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance8(constraintExp, constraintExp))
			}
			v.Decider().Assume2(PermLessObj.Apply(rt.T2[Term, Term](perms, nonQCh.Perm())), permLessDebug, analysisInfos)
			var newPermExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pe, ok := permsExp.Unpack(); ok {
				newPermExp = rt.Some[silver.Exp](silver.NewPermSub(nonQCh.PermExp().Get(), pe, pe.Pos(), pe.Info(), pe.ErrT()))
			}
			newChunk := v.ChunkFactory().WithPermNonQuantifiedChunk(nonQCh, PermMinusObj.Apply(rt.T2[Term, Term](nonQCh.Perm(), perms)), newPermExp, analysisInfos.ForChunk())
			takenChunk := v.ChunkFactory().WithPermNonQuantifiedChunk(nonQCh, perms, permsExp, analysisInfos.ForExhaledChunk())
			newHeap := h.Minus(nonQCh).Plus(newChunk)
			assumeProperties(newChunk, newHeap)
			return rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]]{F1: NewComplete(), F2: s, F3: newHeap, F4: rt.Some(takenChunk)}
		}
		return rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]]{F1: NewIncomplete(perms, permsExp), F2: s, F3: h, F4: rt.None[NonQuantifiedChunk]()}
	}
	if consumeExact && s.Retrying() && v.Decider().Check(EqualsObj.Apply(perms, NoPerm), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
		return rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]]{F1: NewComplete(), F2: s, F3: h, F4: rt.None[NonQuantifiedChunk]()}
	}
	return rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[NonQuantifiedChunk]]{F1: NewIncomplete(perms, permsExp), F2: s, F3: h, F4: rt.None[NonQuantifiedChunk]()}
}

func (cs *ChunkSupporterT) Produce(s *State, h Heap, ch NonQuantifiedChunk, v Verifier,
	Q func(*State, Heap, Verifier) VerificationResult) VerificationResult {

	analysisInfos := v.Decider().DefaultAnalysisInfos().WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("produce", silver.NoPosition), silver.InternalObj)
	// Try to merge the chunk into the heap by finding an alias.
	// In any case, property assumptions are added after the merge step.
	merged := v.StateConsolidator(s).Merge2(s.FunctionRecorder(), s, h, ch, v, analysisInfos)
	fr1, h1 := merged.F1, merged.F2
	return Q(s.Copy(func(c *StateFields) { c.functionRecorder = fr1 }), h1, v)
}

func (cs *ChunkSupporterT) Lookup(s *State,
	h Heap,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	ve silver.VerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, Term, Verifier) VerificationResult) VerificationResult {

	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return true }, false, func() AnalysisInfos { return analysisInfos }) {
		return Q(s, h, UnitObj, v)
	}

	return ExecutionFlowController.TryOrFail2(s.Copy(func(c *StateFields) { c.h = h }), v,
		func(s1 *State, v1 Verifier, QS func(*State, any, any, Verifier) VerificationResult) VerificationResult {
			if s1.MoreCompleteExhale() {
				return MoreCompleteExhaleSupporter().LookupComplete(s1, s1.H(), resource, args, argsExp, ve, v1, analysisInfos,
					func(s2 *State, tSnap Term, v2 Verifier) VerificationResult {
						return QS(s2.Copy(func(c *StateFields) { c.h = s.H() }), s2.H(), tSnap, v2)
					})
			}
			return cs.lookupGreedy(s1, s1.H(), resource, args, argsExp, ve, v1, analysisInfos,
				func(s2 *State, tSnap Term, v2 Verifier) VerificationResult {
					return QS(s2.Copy(func(c *StateFields) { c.h = s.H() }), s2.H(), tSnap, v2)
				})
		},
		func(s1 *State, r1 any, r2 any, v1 Verifier) VerificationResult {
			return Q(s1, rt.As[Heap](r1), rt.As[Term](r2), v1)
		})
}

func (cs *ChunkSupporterT) lookupGreedy(s *State,
	h Heap,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	ve silver.VerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, Verifier) VerificationResult) VerificationResult {

	id := ChunkIdentifier.Apply(resource, s.Program())
	findRes := cs.FindChunk(h.Values(), id, args, v, analysisInfos)
	if ch, ok := findRes.Unpack(); ok {
		if v.Decider().Check(Perms.IsPositive(ch.Perm()), VerifierObj.Config().AssertTimeout().GetOrElse(func() int { return 0 }), analysisInfos) {
			return Q(s, ch.Snap(), v)
		}
	}
	if v.Decider().CheckSmoke(analysisInfos, true) {
		return InfeasiblePath.ContinueIfExplorationEnabled(func() VerificationResult { return NewSuccess() /* TODO: Mark branch as dead? */ }, s.IsInPackage(),
			func() VerificationResult { return Q(s, InfeasiblePath.FreshSnapshot(resource, s, v), v) })
	}
	failure := cs.Self().(SymbolicExecutionRules).CreateFailure4(ve, v, s, "looking up chunk", true)
	cs.Self().(SymbolicExecutionRules).RecordFailedFalseAssertion(s, v, analysisInfos)
	return InfeasiblePath.ContinueAfterFailure(failure, s, v, func() VerificationResult {
		return Q(s, InfeasiblePath.FreshSnapshot(resource, s, v), v)
	})
}

func (cs *ChunkSupporterT) FindChunk(chunks []Chunk, id ChunkIdentifer, args []Term, v Verifier, analysisInfos AnalysisInfos) rt.Option[NonQuantifiedChunk] {
	relevantChunks := cs.FindChunksWithID(chunks, id)
	if ch, ok := cs.findChunkLiterally(relevantChunks, args).Unpack(); ok {
		return rt.Some(ch)
	}
	return cs.findChunkWithProver(relevantChunks, args, v, analysisInfos)
}

func (cs *ChunkSupporterT) FindChunksWithID(chunks []Chunk, id ChunkIdentifer) []NonQuantifiedChunk {
	out := []NonQuantifiedChunk{}
	for _, c := range chunks {
		if ch, ok := c.(NonQuantifiedChunk); ok && rt.Equal(id, ch.Id()) {
			out = rt.Append(out, ch)
		}
	}
	return out
}

// Extract the chunks with resource matching id.
// Return two sequences of chunks -- one with resource id, and the
// other with the remaining resources.
func (cs *ChunkSupporterT) SplitHeap[CH NonQuantifiedChunk](h Heap, id ChunkIdentifer) rt.Tuple2[[]CH, []Chunk] {
	relevantChunks := []CH{}
	otherChunks := []Chunk{}

	for _, c := range h.Values() {
		if ch, ok := any(c).(CH); ok && rt.Equal(ch.Id(), id) {
			relevantChunks = rt.Prepend(ch, relevantChunks)
		} else if qc, ok := c.(QuantifiedChunk); ok && rt.Equal(qc.Id(), id) {
			panic(rt.NewRuntimeException(fmt.Sprintf(
				"I did not expect quantified chunks on the heap for resource %s, but found %s", rt.Str(id), rt.Str(c))))
		} else {
			otherChunks = rt.Prepend(c, otherChunks)
		}
	}

	return rt.T2[[]CH, []Chunk](relevantChunks, otherChunks)
}

func (cs *ChunkSupporterT) findChunkLiterally(chunks []NonQuantifiedChunk, args []Term) rt.Option[NonQuantifiedChunk] {
	for _, ch := range chunks {
		if rt.Equal(ch.Args(), args) {
			return rt.Some(ch)
		}
	}
	return rt.None[NonQuantifiedChunk]()
}

func (cs *ChunkSupporterT) findChunkWithProver(chunks []NonQuantifiedChunk, args []Term, v Verifier, analysisInfos AnalysisInfos) rt.Option[NonQuantifiedChunk] {
	for _, ch := range chunks {
		if len(args) == len(ch.Args()) {
			conj := rt.Map1(rt.Zip(ch.Args(), args), func(p rt.Tuple2[Term, Term]) Term {
				return EqualsObj.Apply(p.F1, p.F2)
			})
			if v.Decider().Check(AndObj.Apply(conj...), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
				return rt.Some(ch)
			}
		}
	}
	return rt.None[NonQuantifiedChunk]()
}
