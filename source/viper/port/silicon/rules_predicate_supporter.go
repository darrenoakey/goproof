// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/PredicateSupporter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type PredicateSupportRules interface {
	SymbolicExecutionRules
	Is_PredicateSupportRules()
	Fold(s *State,
		pa *silver.PredicateAccess,
		tArgs []Term,
		eArgs rt.Option[[]silver.Exp],
		tPerm Term,
		ePerm rt.Option[silver.Exp],
		constrainableWildcards *InsertionOrderedSet[*Var],
		pve silver.PartialVerificationError,
		v Verifier,
		analysisInfos AnalysisInfos,
		Q func(*State, Verifier) VerificationResult) VerificationResult

	Unfold(s *State,
		predicate *silver.Predicate,
		tArgs []Term,
		eArgs rt.Option[[]silver.Exp],
		tPerm Term,
		ePerm rt.Option[silver.Exp],
		constrainableWildcards *InsertionOrderedSet[*Var],
		pve silver.PartialVerificationError,
		v Verifier,
		pa *silver.PredicateAccess,
		analysisInfos AnalysisInfos,
		Q func(*State, Verifier) VerificationResult) VerificationResult
}

// PredicateSupporterT is the object predicateSupporter.
type PredicateSupporterT struct {
	SymbolicExecutionRulesBase
}

var PredicateSupporter = newPredicateSupporterT()

func newPredicateSupporterT() *PredicateSupporterT {
	x := &PredicateSupporterT{}
	x.InitSelf(x)
	return x
}

func (*PredicateSupporterT) Is_PredicateSupportRules() {}

func (ps *PredicateSupporterT) Fold(s *State,
	pa *silver.PredicateAccess,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	constrainableWildcards *InsertionOrderedSet[*Var],
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	predicate := pa.Loc(s.Program()).(*silver.Predicate)
	body := predicate.Body().Get() /* Only non-abstract predicates can be unfolded */
	var tArgsWithE []rt.Tuple2[Term, rt.Option[silver.Exp]]
	if ps.DebugOn() {
		tArgsWithE = rt.Zip(tArgs, rt.Map1(eArgs.Get(), func(e silver.Exp) rt.Option[silver.Exp] { return rt.Some(e) }))
	} else {
		tArgsWithE = rt.Zip(tArgs, rt.Fill(len(tArgs), func() rt.Option[silver.Exp] { return rt.None[silver.Exp]() }))
	}
	gIns := s.G().Plus2(StoreObj.Apply7(rt.Zip(rt.Map1(predicate.FormalArgs(), func(a silver.AnyLocalVarDecl) silver.AbstractLocalVar {
		return rt.As[*silver.LocalVarDecl](a).LocalVar()
	}), tArgsWithE)))
	s0 := s.Copy(func(c *StateFields) {
		c.g = gIns
		c.smDomainNeeded = true
	}).ScalePermissionFactor(tPerm, ePerm)
	return Consumer.Consume(s0, body, true, pve, v, analysisInfos, func(s1 *State, snap rt.Option[Term], v1 Verifier) VerificationResult {
		s1a := s1.Copy(func(c *StateFields) {
			c.g = s.G()
			c.smDomainNeeded = s.SmDomainNeeded()
			c.permissionScalingFactor = s.PermissionScalingFactor()
			c.permissionScalingFactorExp = s.PermissionScalingFactorExp()
		}).SetConstrainable(constrainableWildcards.Iterator(), false)

		foldedSnap := v1.HeapSupporter().FoldedPredicateSnapshot(s1a, predicate, tArgs, snap.Get())
		return v1.HeapSupporter().ProduceSingle(s1a, predicate, tArgs, eArgs, foldedSnap, rt.None[silver.Exp](), tPerm, ePerm, pve, true, v1, analysisInfos,
			func(s2 *State, v2 Verifier) VerificationResult {
				/* The trigger is assumed once the predicate chunk exists, so that heap encodings
				 * whose triggers refer to the chunk's heap can look it up in s3.h. */
				if !VerifierObj.Config().DisableFunctionUnfoldTrigger().Apply() {
					triggerFunction := s2.PredicateData().Apply(predicate.Name()).TriggerFunction()
					args := rt.Prepend(v2.HeapSupporter().PredicateTriggerSnapArg(s2, predicate, snap.Get(), s2.H()), tArgs)
					predTrigger := AppObj.Apply2(triggerFunction, args)
					eArgsString := rt.MkString(eArgs.ToSeq(), "", ", ", "")
					var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
					if ps.DebugOn() {
						debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance4(
							fmt.Sprintf("PredicateTrigger(%s(%s))", predicate.Name(), eArgsString)))
					}
					v2.Decider().Assume2(predTrigger, debugExp, analysisInfos)
				}
				s2a := v2.HeapSupporter().TriggerResourceIfNeeded(s2, pa, tArgs, eArgs, v2, analysisInfos)
				return Q(s2a, v2)
			})
	})
}

func (ps *PredicateSupporterT) ProducePredicateContents(s *State, tree PredicateContentsTree, toReplace rt.Map[Term, Term], v Verifier,
	analysisInfos AnalysisInfos, isUnfolding bool,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	switch t := tree.(type) {
	case *PredicateLeafNode:
		h := t.Heap()
		assumptions := t.Assumptions()
		var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
		if ps.DebugOn() {
			debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance4("Assumption from unfolded predicate body"))
		}
		for _, a := range assumptions.Iterator() {
			v.Decider().Assume2(a.Replace3(toReplace), debugExp, analysisInfos)
		}
		substChunks := rt.Map1(h.Values(), func(chunk Chunk) GeneralChunk {
			return v.ChunkFactory().PermScale(
				v.ChunkFactory().Substitute(rt.As[GeneralChunk](chunk), toReplace, analysisInfos.ForChunk()),
				s.PermissionScalingFactor(), s.PermissionScalingFactorExp(), analysisInfos.ForChunk())
		})

		quantifiedResourceIdentifiers := rt.SetOf(rt.Map1(s.QpPredicates().Iterator(), func(p *silver.Predicate) ChunkIdentifer {
			return NewBasicChunkIdentifier(p.Name())
		})...).PlusAll(rt.Map1(s.QpFields().Iterator(), func(f *silver.Field) ChunkIdentifer {
			return NewBasicChunkIdentifier(f.Name())
		})).PlusAll(rt.Up[ChunkIdentifer](s.QpMagicWands().Iterator()))

		newFr := s.FunctionRecorder()
		substChunksOptQps := rt.Map1(substChunks, func(c GeneralChunk) GeneralChunk {
			if quantifiedResourceIdentifiers.Contains(c.Id()) {
				if _, isNonQ := c.(NonQuantifiedChunk); isNonQ {
					switch ch := c.(type) {
					case *BasicChunk:
						var resource silver.Resource
						if rt.Equal(ch.ResourceID(), FieldID) {
							resource = s.Program().FindField(ch.Id().(*BasicChunkIdentifier).Name())
						} else {
							resource = s.Program().FindPredicate(ch.Id().(*BasicChunkIdentifier).Name())
						}
						sm, smValueDef := QuantifiedChunkSupporter.SingletonSnapshotMap(s, resource, ch.Args(), ch.Snap(), v)
						v.Decider().AssumeDefinition2(smValueDef, rt.None[DebugExp](), analysisInfos)
						var codQvars []*Var
						if rt.Equal(ch.ResourceID(), FieldID) {
							codQvars = []*Var{Predef.Qr()}
						} else {
							codQvars = s.PredicateFormalVarMap().Apply(resource.(*silver.Predicate).Name())
						}
						newFr = newFr.RecordFvfAndDomain(NewSnapshotMapDefinition(resource, sm, []Term{smValueDef}, []Term{}))
						return QuantifiedChunkSupporter.CreateSingletonQuantifiedChunk(codQvars, rt.None[[]*silver.LocalVarDecl](), resource, ch.Args(), rt.None[[]silver.Exp](), ch.Perm(), rt.None[silver.Exp](), sm, ch.Tag(), s.Program(), v, analysisInfos.ForChunk())
					case *MagicWandChunk:
						wand := ch.Id().(*MagicWandIdentifier).GhostFreeWand()
						bodyVars := wand.SubexpressionsToEvaluate(s.Program())
						codQvars := []*Var{}
						for i := range bodyVars {
							codQvars = append(codQvars, VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply(fmt.Sprintf("x%d", i)), v.SymbolConverter().ToSort(bodyVars[i].Typ()), false)))
						}
						sm, smValueDef := QuantifiedChunkSupporter.SingletonSnapshotMap(s, wand, ch.Args(), ch.Snap(), v)
						v.Decider().AssumeDefinition2(smValueDef, rt.None[DebugExp](), analysisInfos)
						newFr = newFr.RecordFvfAndDomain(NewSnapshotMapDefinition(wand, sm, []Term{smValueDef}, []Term{}))
						return QuantifiedChunkSupporter.CreateSingletonQuantifiedChunk(codQvars, rt.None[[]*silver.LocalVarDecl](), wand, ch.Args(), rt.None[[]silver.Exp](), ch.Perm(), rt.None[silver.Exp](), sm, ch.Tag(), s.Program(), v, analysisInfos.ForChunk())
					default:
						panic(rt.NewMatchError(c))
					}
				}
			}
			return c
		})
		substHeap := HeapObj.Apply2(rt.Up[Chunk](substChunksOptQps))
		merged := v.StateConsolidator(s).Merge(newFr, s, s.H(), substHeap, v, analysisInfos)
		fr1, h1 := merged.F1, merged.F2
		s1 := s.Copy(func(c *StateFields) {
			c.h = h1
			c.functionRecorder = fr1
		})

		return Q(s1, v)
	case *PredicateBranchNode:
		cond := t.Cond()
		condExp := t.CondExp()
		left := t.Left()
		right := t.Right()
		substCond := cond.Replace3(toReplace)

		if !isUnfolding && s.MoreJoins().Id() >= JoinMode.Impure().Id() {
			return Joiner.Join(s, v, analysisInfos, false,
				func(s1 *State, v1 Verifier, QB func(*State, any, Verifier) VerificationResult) VerificationResult {
					return Brancher.Branch(s1, substCond, condExp, v1, analysisInfos, false,
						func(s2 *State, v2 Verifier) VerificationResult {
							return ps.ProducePredicateContents(s2, left, toReplace, v2, analysisInfos, isUnfolding,
								func(s3 *State, v3 Verifier) VerificationResult { return QB(s3, nil, v3) })
						},
						func(s2 *State, v2 Verifier) VerificationResult {
							return ps.ProducePredicateContents(s2, right, toReplace, v2, analysisInfos, isUnfolding,
								func(s3 *State, v3 Verifier) VerificationResult { return QB(s3, nil, v3) })
						})
				},
				func(entries []*JoinDataEntry[any]) (*State, any) {
					var s2 *State
					switch len(entries) {
					case 1: // One branch is dead
						s2 = entries[0].S()
					case 2: // Both branches are alive
						s2 = entries[0].PathConditionAwareMergeWithoutConsolidation(entries[1], v)
					default:
						panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected join data entries: %s", rt.Str(entries))))
					}
					return s2, nil
				},
				func(sp *State, _ any, vp Verifier) VerificationResult { return Q(sp, vp) })
		}
		return Brancher.Branch(s, substCond, condExp, v, analysisInfos, false,
			func(s1 *State, v1 Verifier) VerificationResult {
				return ps.ProducePredicateContents(s1, left, toReplace, v1, analysisInfos, isUnfolding, Q)
			},
			func(s2 *State, v2 Verifier) VerificationResult {
				return ps.ProducePredicateContents(s2, right, toReplace, v2, analysisInfos, isUnfolding, Q)
			})
	}
	panic(rt.NewMatchError(tree))
}

func (ps *PredicateSupporterT) Unfold(s *State,
	predicate *silver.Predicate,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	tPerm Term,
	ePerm rt.Option[silver.Exp],
	constrainableWildcards *InsertionOrderedSet[*Var],
	pve silver.PartialVerificationError,
	v Verifier,
	pa *silver.PredicateAccess,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	var tArgsWithE []rt.Tuple2[Term, rt.Option[silver.Exp]]
	if ps.DebugOn() {
		tArgsWithE = rt.Zip(tArgs, rt.Map1(eArgs.Get(), func(e silver.Exp) rt.Option[silver.Exp] { return rt.Some(e) }))
	} else {
		tArgsWithE = rt.Zip(tArgs, rt.Fill(len(tArgs), func() rt.Option[silver.Exp] { return rt.None[silver.Exp]() }))
	}
	gIns := s.G().Plus2(StoreObj.Apply7(rt.Zip(rt.Map1(predicate.FormalArgs(), func(a silver.AnyLocalVarDecl) silver.AbstractLocalVar {
		return rt.As[*silver.LocalVarDecl](a).LocalVar()
	}), tArgsWithE)))
	body := predicate.Body().Get() /* Only non-abstract predicates can be unfolded */
	s0 := s.ScalePermissionFactor(tPerm, ePerm)

	hPreUnfold := s0.H()
	return v.HeapSupporter().ConsumeSingle(s0, s0.H(), pa, tArgs, eArgs, tPerm, ePerm, true, pve, v, analysisInfos,
		func(s1 *State, h1 Heap, snap rt.Option[Term], v1 Verifier) VerificationResult {
			s1a := s1.Copy(func(c *StateFields) {
				c.g = gIns
				c.h = h1
			}).SetConstrainable(constrainableWildcards.Iterator(), false)
			pd := s1a.PredicateData().Apply(predicate.Name())
			if pd.PredContents().IsDefined() {
				toReplace := rt.MapOf(rt.Zip(rt.Up[Term](pd.Params().Get()), rt.Prepend(snap.Get(), tArgs))...)
				return ps.ProducePredicateContents(s1a, pd.PredContents().Get(), toReplace, v1, analysisInfos, false,
					func(s2 *State, v2 Verifier) VerificationResult {
						v2.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterUnfold())
						if !VerifierObj.Config().DisableFunctionUnfoldTrigger().Apply() {
							triggerFunction := s2.PredicateData().Apply(predicate.Name()).TriggerFunction()
							args := rt.Prepend(v2.HeapSupporter().PredicateTriggerSnapArg(s2, predicate, snap.Get(), hPreUnfold), tArgs)
							predicateTrigger := AppObj.Apply2(triggerFunction, args)
							eargs := rt.MkString(eArgs.ToSeq(), "", ", ", "")
							var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
							if ps.DebugOn() {
								debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance4(
									fmt.Sprintf("PredicateTrigger(%s(%s))", predicate.Name(), eargs)))
							}
							v2.Decider().Assume2(predicateTrigger, debugExp, analysisInfos.OverrideDependencyType2(silver.TriggerObj))
						}
						return Q(s2.Copy(func(c *StateFields) {
							c.g = s.G()
							c.permissionScalingFactor = s.PermissionScalingFactor()
							c.permissionScalingFactorExp = s.PermissionScalingFactorExp()
						}), v2)
					})
			}
			return Producer.Produce(s1a, v1.HeapSupporter().UnfoldedBodySnapshotFunction(s1a, predicate, tArgs, snap.Get(), hPreUnfold, v1), body, pve, v1, analysisInfos,
				func(s2 *State, v2 Verifier) VerificationResult {
					v2.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterUnfold())
					if !VerifierObj.Config().DisableFunctionUnfoldTrigger().Apply() {
						triggerFunction := s2.PredicateData().Apply(predicate.Name()).TriggerFunction()
						args := rt.Prepend(v2.HeapSupporter().PredicateTriggerSnapArg(s2, predicate, snap.Get(), hPreUnfold), tArgs)
						predicateTrigger := AppObj.Apply2(triggerFunction, args)
						eargs := rt.MkString(eArgs.ToSeq(), "", ", ", "")
						var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
						if ps.DebugOn() {
							debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance4(
								fmt.Sprintf("PredicateTrigger(%s(%s))", predicate.Name(), eargs)))
						}
						v2.Decider().Assume2(predicateTrigger, debugExp, analysisInfos.OverrideDependencyType2(silver.TriggerObj))
					}
					return Q(s2.Copy(func(c *StateFields) {
						c.g = s.G()
						c.permissionScalingFactor = s.PermissionScalingFactor()
						c.permissionScalingFactorExp = s.PermissionScalingFactorExp()
					}), v2)
				})
		})
}
