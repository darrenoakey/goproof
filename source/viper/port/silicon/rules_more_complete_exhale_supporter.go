// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/MoreCompleteExhaleSupporter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type TaggedSummarisingSnapshot interface {
	Is_TaggedSummarisingSnapshot()
	Snapshot() Term
}

type FreshSummarisingSnapshot struct {
	snapshot Term
}

func NewFreshSummarisingSnapshot(snapshot Term) *FreshSummarisingSnapshot {
	return &FreshSummarisingSnapshot{snapshot: snapshot}
}

func (*FreshSummarisingSnapshot) Is_TaggedSummarisingSnapshot() {}
func (x *FreshSummarisingSnapshot) Snapshot() Term              { return x.snapshot }
func (*FreshSummarisingSnapshot) ProductPrefix() string         { return "FreshSummarisingSnapshot" }
func (x *FreshSummarisingSnapshot) ProductElements() []any      { return []any{x.snapshot} }

type ReusedSummarisingSnapshot struct {
	snapshot Term
}

func NewReusedSummarisingSnapshot(snapshot Term) *ReusedSummarisingSnapshot {
	return &ReusedSummarisingSnapshot{snapshot: snapshot}
}

func (*ReusedSummarisingSnapshot) Is_TaggedSummarisingSnapshot() {}
func (x *ReusedSummarisingSnapshot) Snapshot() Term              { return x.snapshot }
func (*ReusedSummarisingSnapshot) ProductPrefix() string         { return "ReusedSummarisingSnapshot" }
func (x *ReusedSummarisingSnapshot) ProductElements() []any      { return []any{x.snapshot} }

// MoreCompleteExhaleSupporterT is the object moreCompleteExhaleSupporter.
type MoreCompleteExhaleSupporterT struct {
	SymbolicExecutionRulesBase

	freeReceiver    *Var
	freeReceiverExp *silver.LocalVar
}

var moreCompleteExhaleSupporter rt.Lazy[*MoreCompleteExhaleSupporterT]

// MoreCompleteExhaleSupporter returns the Scala object, initialized on first access.
// Its constructor creates a Var whose flyweight policy comes from the active verifier config.
func MoreCompleteExhaleSupporter() *MoreCompleteExhaleSupporterT {
	return moreCompleteExhaleSupporter.Get(newMoreCompleteExhaleSupporterT)
}

func newMoreCompleteExhaleSupporterT() *MoreCompleteExhaleSupporterT {
	x := &MoreCompleteExhaleSupporterT{}
	x.InitSelf(x)
	x.freeReceiver = VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply("?rcvr"), Ref, false))
	x.freeReceiverExp = silver.NewLocalVar("?rcvr", silver.Ref, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	return x
}

// ssCacheKey is the key (Resource, Seq[NonQuantifiedChunk], Seq[Term]) of State.ssCache.
func ssCacheKey(resource silver.Resource, relevantChunks []NonQuantifiedChunk, args []Term) rt.Tuple3[interface{}, []interface{}, interface{}] {
	return rt.Tuple3[interface{}, []interface{}, interface{}]{
		F1: resource, F2: rt.Up[interface{}](relevantChunks), F3: args,
	}
}

func (mw *MoreCompleteExhaleSupporterT) permSummariseOnly(s *State,
	relevantChunks []NonQuantifiedChunk,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp]) rt.Tuple3[*State, Term, rt.Option[silver.Exp]] {

	if cached, ok := VerifierObj.Config().MapCache(s.SsCache().Get(ssCacheKey(resource, relevantChunks, args))).Unpack(); ok {
		permissionSum := rt.As[Term](cached.F3)
		permissionSumExp := rt.As[rt.Option[silver.Exp]](cached.F4)
		return rt.T3[*State, Term, rt.Option[silver.Exp]](s, permissionSum, permissionSumExp)
	}

	var permissionSum Term = NoPerm
	permissionSumExp := rt.None[silver.Exp]()
	if mw.DebugOn() {
		permissionSumExp = rt.Some[silver.Exp](silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	for _, ch := range relevantChunks {
		argumentEqualities := AndObj.Apply(rt.Map1(rt.Zip(ch.Args(), args), func(p rt.Tuple2[Term, Term]) Term {
			return EqualsObj.Apply(p.F1, p.F2)
		})...)
		var argumentEqualitiesExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
		if mw.DebugOn() {
			argumentEqualitiesExp = rt.Some[silver.Exp](Ast.BigAnd(rt.Map1(rt.Zip(ch.ArgsExp().Get(), argsExp.Get()), func(p rt.Tuple2[silver.Exp, silver.Exp]) silver.Exp {
				return silver.NewEqCmp(p.F1, p.F2, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})))
		}

		permissionSum = PermPlusObj.Apply(rt.T2[Term, Term](permissionSum, IteObj.Apply(rt.T3[Term, Term, Term](argumentEqualities, ch.Perm(), NoPerm))))
		permissionSumExp = permissionSumExp.Map(func(pse silver.Exp) silver.Exp {
			return silver.NewPermAdd(pse,
				silver.NewCondExp(argumentEqualitiesExp.Get(), ch.PermExp().Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		})
	}
	ssc1 := s.SsCache().Updated(ssCacheKey(resource, relevantChunks, args),
		rt.Tuple4[interface{}, interface{}, interface{}, interface{}]{F1: rt.Option[TaggedSummarisingSnapshot](rt.None[TaggedSummarisingSnapshot]()), F2: rt.Option[[]Term](rt.None[[]Term]()), F3: permissionSum, F4: permissionSumExp})
	s1 := s.Copy(func(c *StateFields) { c.ssCache = ssc1 })

	return rt.T3[*State, Term, rt.Option[silver.Exp]](s1, permissionSum, permissionSumExp)
}

func (mw *MoreCompleteExhaleSupporterT) summariseOnly(s *State,
	relevantChunks []NonQuantifiedChunk,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	knownValue rt.Option[rt.Option[Term]], // None if we have not yet checked for a definite alias
	v Verifier) rt.Tuple5[*State, TaggedSummarisingSnapshot, []Term, Term, rt.Option[silver.Exp]] {

	// TODO: Since relevantChunks is a sequence, the order of the chunks affects caching, but shouldn't.
	//       An order-agnostic way of caching, would be better. A simple benchmark should reveal how
	//       many cache misses are due to order changes.

	// TODO: Caching would be more effective if the summary were created independently of the provided
	//       args. E.g. the summary could be created with free arguments ?a1, ?a2, ...; this summary
	//       could be cached, and ?a1 etc. would be replaced before returning the summary to the caller.

	if cached, ok := VerifierObj.Config().MapCache(s.SsCache().Get(ssCacheKey(resource, relevantChunks, args))).Unpack(); ok {
		cachedTagged := rt.As[rt.Option[TaggedSummarisingSnapshot]](cached.F1)
		cachedDefs := rt.As[rt.Option[[]Term]](cached.F2)
		if cachedTagged.IsDefined() && cachedDefs.IsDefined() {
			return rt.Tuple5[*State, TaggedSummarisingSnapshot, []Term, Term, rt.Option[silver.Exp]]{
				F1: s, F2: cachedTagged.Get(), F3: cachedDefs.Get(), F4: rt.As[Term](cached.F3), F5: rt.As[rt.Option[silver.Exp]](cached.F4)}
		}
	}

	var sort Sort
	switch f := resource.(type) {
	case *silver.Field:
		sort = v.SymbolConverter().ToSort(f.Typ())
	case *silver.Predicate:
		sort = Snap
	case *silver.MagicWand:
		sort = MagicWandSnapFunction
	default:
		panic(rt.NewMatchError(resource))
	}

	freeS := VarObj.Apply(rt.T3[Identifier, Sort, bool](IdentifierObj.Apply("?s"), sort, false))
	summarisingSnapshotDefinitions := []Term{}

	for _, ch := range relevantChunks {
		argumentEqualities := AndObj.Apply(rt.Map1(rt.Zip(ch.Args(), args), func(p rt.Tuple2[Term, Term]) Term {
			return EqualsObj.Apply(p.F1, p.F2)
		})...)

		summarisingSnapshotDefinitions = rt.Append(summarisingSnapshotDefinitions,
			ImpliesObj.Apply(rt.T2[Term, Term](
				AndObj.Apply(argumentEqualities, Perms.IsPositive(ch.Perm())),
				EqualsObj.Apply(freeS, ch.Snap()))))
	}

	analysisInfos := v.Decider().DefaultAnalysisInfos().WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("summarize", silver.NoPosition), silver.InternalObj)

	var taggedSummarisingSnapshot rt.Option[TaggedSummarisingSnapshot] = rt.None[TaggedSummarisingSnapshot]()
	for _, def := range summarisingSnapshotDefinitions {
		if eq, ok := def.(Equals); ok {
			if ps := EqualsObj.Unapply(eq).Get(); rt.Equal(freeS, ps.F1) {
				taggedSummarisingSnapshot = rt.Some[TaggedSummarisingSnapshot](NewReusedSummarisingSnapshot(ps.F2))
				break
			}
		}
	}
	if taggedSummarisingSnapshot.IsEmpty() {
		if kv, ok := knownValue.Unpack(); ok {
			if inner, ok := kv.Unpack(); ok {
				taggedSummarisingSnapshot = rt.Some[TaggedSummarisingSnapshot](NewReusedSummarisingSnapshot(inner))
			}
		}
	}
	if taggedSummarisingSnapshot.IsEmpty() {
		var definiteAliasValue rt.Option[Term] = rt.None[Term]()
		if kv, ok := knownValue.Unpack(); ok {
			// We have checked for a definite alias and may or may not have found one.
			definiteAliasValue = kv
		} else {
			// We have not yet checked for a definite alias
			id := ChunkIdentifier.Apply(resource, s.Program())
			potentialAlias := ChunkSupporter.FindChunk(rt.Up[Chunk](relevantChunks), id, args, v, analysisInfos)
			if c, ok := potentialAlias.Unpack(); ok {
				if v.Decider().Check(Perms.IsPositive(c.Perm()), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
					definiteAliasValue = rt.Some(c.Snap())
				}
			}
		}
		if dv, ok := definiteAliasValue.Unpack(); ok {
			taggedSummarisingSnapshot = rt.Some[TaggedSummarisingSnapshot](NewReusedSummarisingSnapshot(dv))
		} else {
			appliedArgs := rt.Concat(rt.Map1(s.FunctionRecorderQuantifiedVariables(), func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return p.F1 }),
				rt.Map1(s.PackagingWandSnapshots(), func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return p.F1 }),
				rt.Map1(s.QuantifiedVariables(), func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return p.F1 }))
			ss := v.Decider().AppliedFresh("ss", sort, appliedArgs)
			taggedSummarisingSnapshot = rt.Some[TaggedSummarisingSnapshot](NewFreshSummarisingSnapshot(ss))
		}
	}

	summarisingSnapshot := taggedSummarisingSnapshot.Get().Snapshot()

	summarisingSnapshotDefinitions = rt.Map1(summarisingSnapshotDefinitions, func(def Term) Term {
		return def.Replace(freeS, summarisingSnapshot)
	})

	permRes := mw.permSummariseOnly(s, relevantChunks, resource, args, argsExp)
	permissionSum, permissionSumExp := permRes.F2, permRes.F3

	ssc1 := s.SsCache().Updated(ssCacheKey(resource, relevantChunks, args),
		rt.Tuple4[interface{}, interface{}, interface{}, interface{}]{
			F1: rt.Some(taggedSummarisingSnapshot.Get()), F2: rt.Some(summarisingSnapshotDefinitions), F3: permissionSum, F4: permissionSumExp})
	s1 := s.Copy(func(c *StateFields) { c.ssCache = ssc1 })

	return rt.Tuple5[*State, TaggedSummarisingSnapshot, []Term, Term, rt.Option[silver.Exp]]{
		F1: s1, F2: taggedSummarisingSnapshot.Get(), F3: summarisingSnapshotDefinitions, F4: permissionSum, F5: permissionSumExp}
}

func (mw *MoreCompleteExhaleSupporterT) summarise(s *State,
	relevantChunks []NonQuantifiedChunk,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	knownValue rt.Option[rt.Option[Term]],
	v Verifier,
	Q func(*State, Term, Term, rt.Option[silver.Exp], Verifier) VerificationResult) VerificationResult {

	// Don't use the shortcut if we want a counterexample; in that case, we need the decider to perform a single
	// query to check if the permission amount we have is sufficient to get the correct counterexample. If we perform
	// the query in two parts (one part here, one part in our caller to see if the permission amount is sufficient),
	// the counterexample might be wrong.
	analysisInfos := v.Decider().DefaultAnalysisInfos().WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("summarise", silver.NoPosition), silver.InternalObj)

	if len(relevantChunks) == 1 && !VerifierObj.Config().Counterexample().IsDefined() {
		ch := relevantChunks[0]
		argsEqual := AndObj.Apply(rt.Map1(rt.Zip(ch.Args(), args), func(p rt.Tuple2[Term, Term]) Term {
			return EqualsObj.Apply(p.F1, p.F2)
		})...)
		if v.Decider().Check(argsEqual, VerifierObj.Config().CheckTimeout().Apply(), analysisInfos) {
			return Q(s, ch.Snap(), ch.Perm(), ch.PermExp(), v)
		}
	}

	sum := mw.summariseOnly(s, relevantChunks, resource, args, argsExp, knownValue, v)
	s1, taggedSnap, snapDefs, permSum, permSumExp := sum.F1, sum.F2, sum.F3, sum.F4, sum.F5
	var snapDebug rt.Option[DebugExp] = rt.None[DebugExp]()
	if mw.DebugOn() {
		snapDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Snapshot", true))
	}
	v.Decider().AssumeDefinition2(AndObj.Apply(snapDefs...), snapDebug, analysisInfos.OverrideDependencyType2(silver.InternalObj))
	//    v.decider.assume(PermAtMost(permSum, FullPerm())) /* Done in StateConsolidator instead */

	var s2 *State
	if _, isFresh := taggedSnap.(*FreshSummarisingSnapshot); isFresh {
		smd := NewSnapshotMapDefinition(resource, taggedSnap.Snapshot(), snapDefs, []Term{})
		fr2 := s1.FunctionRecorder().RecordFvfAndDomain(smd)
		s2 = s1.Copy(func(c *StateFields) { c.functionRecorder = fr2 })
	} else {
		s2 = s1
	}

	return Q(s2, taggedSnap.Snapshot(), permSum, permSumExp, v)
}

func (mw *MoreCompleteExhaleSupporterT) LookupComplete(s *State,
	h Heap,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	ve silver.VerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, Verifier) VerificationResult) VerificationResult {

	id := ChunkIdentifier.Apply(resource, s.Program())
	relevantChunks := ChunkSupporter.FindChunksWithID(h.Values(), id)

	if len(relevantChunks) == 0 {
		if v.Decider().CheckSmoke(analysisInfos, true) {
			return InfeasiblePath.ContinueIfExplorationEnabled(func() VerificationResult { return NewSuccess() /* TODO: Mark branch as dead? */ }, s.IsInPackage(),
				func() VerificationResult { return Q(s, InfeasiblePath.FreshSnapshot(resource, s, v), v) })
		}
		failure := mw.Self().(SymbolicExecutionRules).CreateFailure2(ve, v, s, FalseObj, "branch is dead")
		mw.Self().(SymbolicExecutionRules).RecordFailedFalseAssertion(s, v, analysisInfos)
		return InfeasiblePath.ContinueAfterFailure(failure, s, v, func() VerificationResult {
			return Q(s, InfeasiblePath.FreshSnapshot(resource, s, v), v)
		})
	}
	return mw.summarise(s, relevantChunks, resource, args, argsExp, rt.None[rt.Option[Term]](), v,
		func(s1 *State, snap Term, permSum Term, permSumExp rt.Option[silver.Exp], v1 Verifier) VerificationResult {
			termToAssert := Perms.IsPositive(permSum)
			debugExp := permSumExp.Map(func(e silver.Exp) silver.Exp {
				return Perms.IsPositive2(e, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
			return v.Decider().Assert(termToAssert, analysisInfos, func(holds bool) VerificationResult {
				if holds {
					return Q(s1, snap, v1)
				}
				failure := mw.Self().(SymbolicExecutionRules).CreateFailure5(ve, v, s1, termToAssert, debugExp)
				mw.Self().(SymbolicExecutionRules).RecordFailedAssertion(s1, v1, termToAssert, debugExp, debugExp, analysisInfos)
				if s1.RetryLevel() == 0 && v1.ReportFurtherErrors() {
					return failure.Combine(func() VerificationResult { return Q(s1, snap, v1) }, false)
				}
				return failure
			})
		})
}

func (mw *MoreCompleteExhaleSupporterT) ConsumeComplete(s *State,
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

	if !s.AssertReadAccessOnly() {
		return mw.actualConsumeComplete(s, h, resource, args, argsExp, perms, permsExp, returnSnap, ve, v, analysisInfos, Q)
	}
	return mw.summariseHeapAndAssertReadAccess(s, h, resource, perms, args, argsExp, returnSnap, ve, v, analysisInfos, Q)
}

func (mw *MoreCompleteExhaleSupporterT) summariseHeapAndAssertReadAccess(s *State,
	h Heap,
	resource silver.Resource,
	perm Term,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	returnSnap bool,
	ve silver.VerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	id := ChunkIdentifier.Apply(resource, s.Program())
	relevantChunks := ChunkSupporter.FindChunksWithID(h.Values(), id)

	if returnSnap {
		return mw.summarise(s, relevantChunks, resource, args, argsExp, rt.None[rt.Option[Term]](), v,
			func(s1 *State, snap Term, permSum Term, permSumExp rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				termToAssert := ImpliesObj.Apply(rt.T2[Term, Term](Perms.IsPositive(perm), Perms.IsPositive(permSum)))
				debugExp := permSumExp.Map(func(e silver.Exp) silver.Exp {
					return Perms.IsPositive2(e, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
				})
				return v.Decider().Assert(termToAssert, analysisInfos, func(holds bool) VerificationResult {
					if holds {
						return Q(s1, h, rt.Some(snap), v1)
					}
					failure := mw.Self().(SymbolicExecutionRules).CreateFailure5(ve, v, s1, Perms.IsPositive(permSum), debugExp)
					mw.Self().(SymbolicExecutionRules).RecordFailedAssertion(s1, v1, termToAssert, debugExp, debugExp, analysisInfos)
					if s1.RetryLevel() == 0 && v1.ReportFurtherErrors() {
						return failure.Combine(func() VerificationResult { return Q(s1, h, rt.Some(snap), v1) }, false)
					}
					return failure
				})
			})
	} else {
		permRes := mw.permSummariseOnly(s, relevantChunks, resource, args, argsExp)
		s1, permSum, permSumExp := permRes.F1, permRes.F2, permRes.F3
		termToAssert := ImpliesObj.Apply(rt.T2[Term, Term](Perms.IsPositive(perm), Perms.IsPositive(permSum)))
		debugExp := permSumExp.Map(func(e silver.Exp) silver.Exp {
			return Perms.IsPositive2(e, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		})
		return v.Decider().Assert(termToAssert, analysisInfos, func(holds bool) VerificationResult {
			if holds {
				return Q(s1, h, rt.None[Term](), v)
			}
			failure := mw.Self().(SymbolicExecutionRules).CreateFailure5(ve, v, s1, Perms.IsPositive(permSum), debugExp)
			mw.Self().(SymbolicExecutionRules).RecordFailedAssertion(s1, v, termToAssert, debugExp, debugExp, analysisInfos)
			if s1.RetryLevel() == 0 && v.ReportFurtherErrors() {
				return failure.Combine(func() VerificationResult { return Q(s1, h, rt.None[Term](), v) }, false)
			}
			return failure
		})
	}
}

func (mw *MoreCompleteExhaleSupporterT) actualConsumeComplete(s *State,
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
	relevantChunks := []NonQuantifiedChunk{}
	otherChunks := []Chunk{}
	for _, c := range h.Values() {
		if nonQ, ok := c.(NonQuantifiedChunk); ok && rt.Equal(id, nonQ.Id()) {
			relevantChunks = rt.Append(relevantChunks, nonQ)
		} else {
			otherChunks = rt.Append(otherChunks, c)
		}
	}

	if len(relevantChunks) == 0 {
		// if no permission is exhaled, return none
		return v.Decider().Assert(EqualsObj.Apply(perms, NoPerm), analysisInfos, func(holds bool) VerificationResult {
			if holds {
				return Q(s, h, rt.None[Term](), v)
			}
			debugExp := permsExp.Map(func(pe silver.Exp) silver.Exp {
				return silver.NewEqCmp(pe, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), pe.Pos(), pe.Info(), pe.ErrT())
			})
			failure := mw.Self().(SymbolicExecutionRules).CreateFailure5(ve, v, s, EqualsObj.Apply(perms, NoPerm), debugExp)
			mw.Self().(SymbolicExecutionRules).RecordFailedAssertion(s, v, EqualsObj.Apply(perms, NoPerm), debugExp, debugExp, analysisInfos)
			if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
				return failure.Combine(func() VerificationResult { return Q(s, h, rt.None[Term](), v) }, false)
			}
			return failure
		})
	}

	if !Utils.ConsumeExactRead(perms, s.ConstrainableARPs()) {
		return mw.actualConsumeCompleteConstrainable(s, relevantChunks, resource, args, argsExp, perms, permsExp, returnSnap, ve, v, analysisInfos,
			func(s1 *State, updatedChunks []NonQuantifiedChunk, optSnap rt.Option[Term], v2 Verifier) VerificationResult {
				return Q(s1, HeapObj.Apply2(rt.Concat(rt.Up[Chunk](updatedChunks), otherChunks)), optSnap, v2)
			})
	}

	pNeeded := perms
	pNeededExp := permsExp
	var pSum Term = NoPerm
	var pSumExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
	if pe, ok := permsExp.Unpack(); ok {
		pSumExp = rt.Some[silver.Exp](silver.NewNoPerm(pe.Pos(), pe.Info(), pe.ErrT()))
	}
	newChunks := []NonQuantifiedChunk{}
	moreNeeded := true

	definiteAlias := ChunkSupporter.FindChunk(rt.Up[Chunk](relevantChunks), id, args, v, analysisInfos).Filter(func(c NonQuantifiedChunk) bool {
		return v.Decider().Check(Perms.IsPositive(c.Perm()), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos)
	})

	sortFunction := func(ch1 NonQuantifiedChunk, ch2 NonQuantifiedChunk) bool {
		// The definitive alias and syntactic aliases should get priority, since it is always
		// possible to consume from them
		return definiteAlias.Contains(ch1) || !definiteAlias.Contains(ch2) && rt.Equal(ch1.Args(), args)
	}

	// Permission maps deliberately exclude packagingWandSnapshots (would break permission matching after a package).
	additionalArgs := rt.Map1(rt.Concat(s.FunctionRecorderQuantifiedVariables(), s.QuantifiedVariables()),
		func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) *Var { return p.F1 })
	currentFunctionRecorder := s.FunctionRecorder()

	sortedChunks := rt.SortWith(relevantChunks, sortFunction)
	for _, ch := range sortedChunks {
		if moreNeeded {
			eqHelper := rt.Map1(rt.Zip(ch.Args(), args), func(p rt.Tuple2[Term, Term]) Term {
				return EqualsObj.Apply(p.F1, p.F2)
			})
			eq := AndObj.Apply(eqHelper...)
			eqExp := ch.ArgsExp().Map(func(chArgs []silver.Exp) silver.Exp {
				return Ast.BigAnd(Ast.RemoveKnownToBeTrueExp(rt.Map1(rt.Zip(chArgs, argsExp.Get()), func(p rt.Tuple2[silver.Exp, silver.Exp]) silver.Exp {
					return silver.NewEqCmp(p.F1, p.F2, permsExp.Get().Pos(), permsExp.Get().Info(), permsExp.Get().ErrT())
				}), eqHelper))
			})

			takenTerm := IteObj.Apply(rt.T3[Term, Term, Term](eq, PermMinObj.Apply(rt.T2[Term, Term](ch.Perm(), pNeeded)), NoPerm))
			var pTakenExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pe, ok := permsExp.Unpack(); ok {
				pTakenExp = rt.Some[silver.Exp](silver.NewCondExp(eqExp.Get(),
					Ast.BuildMinExp([]silver.Exp{ch.PermExp().Get(), pNeededExp.Get()}, silver.Perm),
					silver.NewNoPerm(pe.Pos(), pe.Info(), pe.ErrT()),
					eqExp.Get().Pos(), eqExp.Get().Info(), eqExp.Get().ErrT()))
			}
			var pTaken Term
			if _, isPermLit := takenTerm.(PermLiteral); isPermLit || !rt.Equal(s.FunctionRecorder(), NoopFunctionRecorder) || VerifierObj.Config().UseFlyweight() || VerifierObj.Config().Counterexample().ToOption().IsDefined() {
				// ME: When using Z3 via API, it is beneficial to not use macros, since macro-terms will *always* be different
				// (leading to new terms that have to be translated), whereas without macros, we can usually use a term
				// that already exists.
				// During function verification, we should not define macros, since they could contain result, which is not
				// defined elsewhere.
				// Also, we don't introduce a macro if the term is a straightforward literal.
				// Finally, when a counterexample is requested we inline the term so that the remaining permission of the
				// chunk (PermMinus(ch.perm, pTaken)) is proper permission arithmetic the counterexample machinery can
				// evaluate, rather than an opaque macro application (mirrors the pTaken handling in QuantifiedChunkSupport).
				pTaken = takenTerm
			} else {
				pTakenArgs := additionalArgs
				pTakenDecl := v.Decider().FreshMacro("mce_pTaken", pTakenArgs, takenTerm)
				pTakenMacro := MacroObj.Apply(rt.T3[Identifier, []Sort, Sort](pTakenDecl.Id(), rt.Map1(pTakenDecl.Args(), func(a *Var) Sort { return a.Sort() }), pTakenDecl.Body().Sort()))
				currentFunctionRecorder = currentFunctionRecorder.RecordFreshMacro(pTakenDecl)
				pTakenApp := AppObj.Apply2(pTakenMacro, rt.Up[Term](pTakenArgs))
				v.SymbExLog().AddMacro(pTakenApp, takenTerm)
				pTaken = pTakenApp
			}

			pSum = PermPlusObj.Apply(rt.T2[Term, Term](pSum, IteObj.Apply(rt.T3[Term, Term, Term](eq, ch.Perm(), NoPerm))))
			pSumExp = eqExp.Map(func(eqe silver.Exp) silver.Exp {
				return silver.NewPermAdd(pSumExp.Get(),
					silver.NewCondExp(eqe, ch.PermExp().Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), eqe.Pos(), eqe.Info(), eqe.ErrT()),
					silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})

			var newPermExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pe, ok := permsExp.Unpack(); ok {
				newPermExp = rt.Some[silver.Exp](silver.NewPermSub(ch.PermExp().Get(), pTakenExp.Get(), pe.Pos(), pe.Info(), pe.ErrT()))
			}
			newChunk := rt.As[NonQuantifiedChunk](v.ChunkFactory().WithPerm(ch, PermMinusObj.Apply(rt.T2[Term, Term](ch.Perm(), pTaken)), newPermExp, analysisInfos.ForChunk()))
			_ = v.ChunkFactory().WithPerm(ch, pTaken, rt.None[silver.Exp](), analysisInfos.ForExhaledChunk())
			pNeeded = PermMinusObj.Apply(rt.T2[Term, Term](pNeeded, pTaken))
			pNeededExp = permsExp.Map(func(pe silver.Exp) silver.Exp {
				return silver.NewPermSub(pNeededExp.Get(), pTakenExp.Get(), pe.Pos(), pe.Info(), pe.ErrT())
			})

			if !v.Decider().Check(Perms.IsNonPositive(newChunk.Perm()), VerifierObj.Config().SplitTimeout().Apply(), analysisInfos.OverrideDependencyType2(silver.InternalObj)) {
				newChunks = rt.Append(newChunks, newChunk)
			}

			moreNeeded = !v.Decider().Check(EqualsObj.Apply(pNeeded, NoPerm), VerifierObj.Config().SplitTimeout().Apply(), analysisInfos)
		} else {
			newChunks = rt.Append(newChunks, ch)
		}
	}

	allChunks := rt.Concat(otherChunks, rt.Up[Chunk](newChunks))
	// TODO: Since no permissions were gained, I don't see why the PropertyInterpreter would yield any new assumptions.
	//       See if it can be removed here.
	interpreter := NewNonQuantifiedPropertyInterpreter(allChunks, v)
	for _, ch := range newChunks {
		resource2 := Resources.ResourceDescriptions().Apply(ch.ResourceID())
		pathCond := interpreter.BuildPathConditionsForChunk2(ch, resource2.InstanceProperties(s.MayAssumeUpperBounds()))
		for _, p := range pathCond {
			var debugExp rt.Option[DebugExp] = rt.None[DebugExp]()
			if mw.DebugOn() {
				debugExp = rt.Some[DebugExp](DebugExpObj.CreateInstance8(p.F2, p.F2))
			}
			v.Decider().Assume2(p.F1, debugExp, analysisInfos)
		}
	}
	newHeap := HeapObj.Apply2(allChunks)

	s0 := s.Copy(func(c *StateFields) { c.functionRecorder = currentFunctionRecorder })

	if returnSnap {
		return mw.summarise(s0, relevantChunks, resource, args, argsExp,
			rt.Some(definiteAlias.Map(func(c NonQuantifiedChunk) Term { return c.Snap() })), v,
			func(s1 *State, snap Term, _ Term, _ rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				var condSnap rt.Option[Term]
				if v1.Decider().Check(Perms.IsPositive(perms), VerifierObj.Config().CheckTimeout().Apply(), analysisInfos.OverrideDependencyType2(silver.InternalObj)) {
					condSnap = rt.Some(snap)
				} else {
					condSnap = rt.Some[Term](IteObj.Apply(rt.T3[Term, Term, Term](Perms.IsPositive(perms), snap.Convert(Snap), UnitObj)))
				}
				if !moreNeeded {
					return Q(s1, newHeap, condSnap, v1)
				}
				return v1.Decider().Assert(EqualsObj.Apply(pNeeded, NoPerm), analysisInfos, func(holds bool) VerificationResult {
					if holds {
						return Q(s1, newHeap, condSnap, v1)
					}
					debugExp := pNeededExp.Map(func(pn silver.Exp) silver.Exp {
						return silver.NewEqCmp(pn, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), pn.Pos(), pn.Info(), pn.ErrT())
					})
					failure := mw.Self().(SymbolicExecutionRules).CreateFailure5(ve, v1, s1, EqualsObj.Apply(pNeeded, NoPerm), debugExp)
					mw.Self().(SymbolicExecutionRules).RecordFailedAssertion(s1, v1, EqualsObj.Apply(pNeeded, NoPerm), debugExp, debugExp, analysisInfos)
					if s1.RetryLevel() == 0 && v1.ReportFurtherErrors() {
						return failure.Combine(func() VerificationResult { return Q(s1, newHeap, condSnap, v1) }, false)
					}
					return failure
				})
			})
	}
	if !moreNeeded {
		return Q(s0, newHeap, rt.None[Term](), v)
	}
	return v.Decider().Assert(EqualsObj.Apply(pNeeded, NoPerm), analysisInfos, func(holds bool) VerificationResult {
		if holds {
			return Q(s0, newHeap, rt.None[Term](), v)
		}
		debugExp := pNeededExp.Map(func(pn silver.Exp) silver.Exp {
			return silver.NewEqCmp(pn, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), pn.Pos(), pn.Info(), pn.ErrT())
		})
		failure := mw.Self().(SymbolicExecutionRules).CreateFailure5(ve, v, s0, EqualsObj.Apply(pNeeded, NoPerm), debugExp)
		mw.Self().(SymbolicExecutionRules).RecordFailedAssertion(s0, v, EqualsObj.Apply(pNeeded, NoPerm), debugExp, debugExp, analysisInfos)
		if s0.RetryLevel() == 0 && v.ReportFurtherErrors() {
			return failure.Combine(func() VerificationResult { return Q(s0, newHeap, rt.None[Term](), v) }, false)
		}
		return failure
	})
}

func (mw *MoreCompleteExhaleSupporterT) actualConsumeCompleteConstrainable(s *State,
	relevantChunks []NonQuantifiedChunk,
	resource silver.Resource,
	args []Term,
	argsExp rt.Option[[]silver.Exp],
	perms Term, // Expected to be constrainable. Will be assumed to equal the consumed permission amount.
	permsExp rt.Option[silver.Exp],
	returnSnap bool,
	ve silver.VerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, []NonQuantifiedChunk, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	v.Decider().StartDebugSubExp()

	var totalPermSum Term = NoPerm
	var totalPermSumExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
	if mw.DebugOn() {
		totalPermSumExp = rt.Some[silver.Exp](silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	var totalPermTaken Term = NoPerm
	var totalPermTakenExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
	if mw.DebugOn() {
		totalPermTakenExp = rt.Some[silver.Exp](silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}
	newFr := s.FunctionRecorder()

	updatedChunks := []NonQuantifiedChunk{}
	for _, ch := range relevantChunks {
		eqCmps := rt.Map1(rt.Zip(ch.Args(), args), func(p rt.Tuple2[Term, Term]) Term {
			return EqualsObj.Apply(p.F1, p.F2)
		})
		eq := AndObj.Apply(eqCmps...)
		eqExp := permsExp.Map(func(pe silver.Exp) silver.Exp {
			return Ast.BigAnd(Ast.RemoveKnownToBeTrueExp(rt.Map1(rt.Zip(ch.ArgsExp().Get(), argsExp.Get()), func(p rt.Tuple2[silver.Exp, silver.Exp]) silver.Exp {
				return silver.NewEqCmp(p.F1, p.F2, pe.Pos(), pe.Info(), pe.ErrT())
			}), eqCmps))
		})
		appliedArgs := rt.Concat(
			rt.Map1(s.FunctionRecorderQuantifiedVariables(), func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return p.F1 }),
			rt.Map1(s.QuantifiedVariables(), func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return p.F1 }))
		permTaken := v.Decider().AppliedFresh("p", Perm, appliedArgs)
		var permTakenExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
		if pe, ok := permsExp.Unpack(); ok {
			permTakenExp = rt.Some[silver.Exp](silver.NewLocalVar(Ast.SimplifyVariableName(permTaken.Applicable().Id().Name()), silver.Perm, pe.Pos(), pe.Info(), pe.ErrT()))
		}

		totalPermSum = PermPlusObj.Apply(rt.T2[Term, Term](totalPermSum, IteObj.Apply(rt.T3[Term, Term, Term](eq, ch.Perm(), NoPerm))))
		totalPermSumExp = totalPermSumExp.Map(func(tps silver.Exp) silver.Exp {
			return silver.NewPermAdd(tps,
				silver.NewCondExp(eqExp.Get(), ch.PermExp().Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), eqExp.Get().Pos(), eqExp.Get().Info(), eqExp.Get().ErrT()),
				permsExp.Get().Pos(), permsExp.Get().Info(), permsExp.Get().ErrT())
		})
		totalPermTaken = PermPlusObj.Apply(rt.T2[Term, Term](totalPermTaken, permTaken))
		totalPermTakenExp = totalPermTakenExp.Map(func(tpt silver.Exp) silver.Exp {
			return silver.NewPermAdd(tpt, permTakenExp.Get(), permsExp.Get().Pos(), permsExp.Get().Info(), permsExp.Get().ErrT())
		})

		constraint := AndObj.Apply(
			IsValidPermValObj.Apply(permTaken),
			PermAtMostObj.Apply(rt.T2[Term, Term](permTaken, ch.Perm())),
			ImpliesObj.Apply(rt.T2[Term, Term](NotObj.Apply(eq), EqualsObj.Apply(permTaken, NoPerm))),
			ImpliesObj.Apply(rt.T2[Term, Term](AndObj.Apply(eq, Perms.IsPositive(ch.Perm())), PermLessObj.Apply(rt.T2[Term, Term](permTaken, ch.Perm())))))
		var constraintExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
		if pe, ok := permsExp.Unpack(); ok {
			constraintExp = rt.Some[silver.Exp](Ast.BigAnd([]silver.Exp{
				silver.NewPermLtCmp(silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), permTakenExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NewPermLeCmp(permTakenExp.Get(), ch.PermExp().Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NewImplies(silver.NewNot(eqExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
					silver.NewEqCmp(permTakenExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
					pe.Pos(), pe.Info(), pe.ErrT()),
			}))
		}

		var constraintDebug rt.Option[DebugExp] = rt.None[DebugExp]()
		if mw.DebugOn() {
			constraintDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance8(constraintExp, constraintExp))
		}
		v.Decider().Assume2(constraint, constraintDebug, analysisInfos)

		newFr = newFr.RecordPathSymbol(permTaken.Applicable().(Function)).RecordConstraint(constraint)

		// required in order to ensure a sound dependency analysis
		_ = v.ChunkFactory().WithPermNonQuantifiedChunk(ch, permTaken, rt.None[silver.Exp](), analysisInfos.ForExhaledChunk())
		var remExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
		if pe, ok := permsExp.Unpack(); ok {
			remExp = rt.Some[silver.Exp](silver.NewPermSub(ch.PermExp().Get(), permTakenExp.Get(), pe.Pos(), pe.Info(), pe.ErrT()))
		}
		updatedChunks = rt.Append(updatedChunks, v.ChunkFactory().WithPermNonQuantifiedChunk(ch, PermMinusObj.Apply(rt.T2[Term, Term](ch.Perm(), permTaken)), remExp, analysisInfos.ForChunk()))
	}

	totalTakenBounds := ImpliesObj.Apply(rt.T2[Term, Term](
		NotObj.Apply(EqualsObj.Apply(totalPermSum, NoPerm)),
		AndObj.Apply(
			PermLessObj.Apply(rt.T2[Term, Term](NoPerm, totalPermTaken)),
			PermLessObj.Apply(rt.T2[Term, Term](totalPermTaken, totalPermSum)))))
	var constraintExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
	if pe, ok := permsExp.Unpack(); ok {
		constraintExp = rt.Some[silver.Exp](silver.NewImplies(
			silver.NewNeCmp(totalPermSumExp.Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
			silver.NewAnd(
				silver.NewPermLeCmp(silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), totalPermTakenExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				silver.NewPermLeCmp(totalPermTakenExp.Get(), totalPermSumExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos),
				pe.Pos(), pe.Info(), pe.ErrT()),
			silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	}

	v.Decider().Assume(totalTakenBounds, constraintExp, constraintExp, analysisInfos)

	newFr = newFr.RecordConstraint(totalTakenBounds)

	s1 := s.Copy(func(c *StateFields) { c.functionRecorder = newFr })

	termToAssert := ImpliesObj.Apply(rt.T2[Term, Term](PermLessObj.Apply(rt.T2[Term, Term](NoPerm, perms)), NotObj.Apply(EqualsObj.Apply(totalPermTaken, NoPerm))))
	debugExp := totalPermTakenExp.Map(func(tpt silver.Exp) silver.Exp {
		return silver.NewNeCmp(tpt, silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
	})
	return v.Decider().Assert(termToAssert, analysisInfos, func(holds bool) VerificationResult {
		if holds {
			var ce rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pe, ok := permsExp.Unpack(); ok {
				ce = rt.Some[silver.Exp](silver.NewEqCmp(pe, totalPermTakenExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos))
			}
			var ceDebug rt.Option[DebugExp] = rt.None[DebugExp]()
			if mw.DebugOn() {
				ceDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance8(ce, ce))
			}
			v.Decider().Assume2(EqualsObj.Apply(perms, totalPermTaken), ceDebug, analysisInfos)
			if returnSnap {
				return mw.summarise(s1, relevantChunks, resource, args, argsExp, rt.None[rt.Option[Term]](), v,
					func(s2 *State, snap Term, _ Term, _ rt.Option[silver.Exp], v1 Verifier) VerificationResult {
						return Q(s2, updatedChunks, rt.Some(snap), v1)
					})
			}
			return Q(s1, updatedChunks, rt.None[Term](), v)
		}
		v.Decider().FinishDebugSubExp(fmt.Sprintf("consume permissions for %s", rt.Str(resource)))
		failure := mw.Self().(SymbolicExecutionRules).CreateFailure5(ve, v, s, NotObj.Apply(EqualsObj.Apply(totalPermTaken, NoPerm)), debugExp)
		mw.Self().(SymbolicExecutionRules).RecordFailedAssertion(s, v, termToAssert, debugExp, debugExp, analysisInfos)
		if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
			var ptype rt.Option[silver.PType] = rt.None[silver.PType]()
			if mw.DebugOn() {
				ptype = rt.Some[silver.PType](silver.NewPUnknown())
			}
			snap := v.Decider().Fresh3(v.SnapshotSupporter().OptimalSnapshotSort2(resource, s, v), ptype)
			var optSnap rt.Option[Term] = rt.None[Term]()
			if returnSnap {
				optSnap = rt.Some[Term](snap)
			}
			return failure.Combine(func() VerificationResult { return Q(s1, updatedChunks, optSnap, v) }, false)
		}
		return failure
	})
}

// AssumeFieldPermissionUpperBounds assumes upper permission bounds for the fields of the heap.
func (mw *MoreCompleteExhaleSupporterT) AssumeFieldPermissionUpperBounds(h Heap, v Verifier, analysisInfos AnalysisInfos) {
	// TODO: Instead of "manually" assuming such upper bounds, appropriate PropertyInterpreters
	//       should be used, see StateConsolidator
	relevantChunksPerField := rt.NewMutMap[string, []*BasicChunk]()

	// TODO: Consider caching results, e.g. as mapping from relevant chunks to permission sum

	for _, c := range h.Values() {
		if ch, ok := c.(*BasicChunk); ok && rt.Equal(ch.ResourceID(), FieldID) {
			cur := []*BasicChunk{}
			if old, ok := relevantChunksPerField.Lookup(ch.Id().(*BasicChunkIdentifier).Name()); ok {
				cur = old
			}
			relevantChunksPerField.Put(ch.Id().(*BasicChunkIdentifier).Name(), rt.Append(cur, ch))
		}
	}

	freeReceiver := mw.freeReceiver
	freeReceiverExp := mw.freeReceiverExp
	relevantChunksPerField.Foreach(func(_ string, relevantChunks []*BasicChunk) {
		var permissionSum Term = NoPerm
		for _, chunk := range relevantChunks {
			eq := EqualsObj.Apply(freeReceiver, chunk.Args()[0]) /* For field chunks, the receiver is the only argument */
			permissionSum = PermPlusObj.Apply(rt.T2[Term, Term](permissionSum, IteObj.Apply(rt.T3[Term, Term, Term](eq, chunk.Perm(), NoPerm))))
		}
		var permissionSumExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
		if mw.DebugOn() {
			var acc silver.Exp = silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			for _, chunk := range relevantChunks {
				eq := silver.NewEqCmp(freeReceiverExp, chunk.ArgsExp().Get()[0], silver.NoPosition, silver.NoInfo, silver.NoTrafos) /* For field chunks, the receiver is the only argument */
				acc = silver.NewPermAdd(acc, silver.NewCondExp(eq, chunk.PermExp().Get(), silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			}
			permissionSumExp = rt.Some(acc)
		}

		for _, chunk := range relevantChunks {
			instantiatedPermSum := permissionSum.Replace(freeReceiver, chunk.Args()[0])
			var exp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if pse, ok := permissionSumExp.Unpack(); ok {
				replaced := Ast.ReplaceVarsInExp(pse, []string{freeReceiverExp.Name()}, []silver.Exp{chunk.ArgsExp().Get()[0]})
				exp = rt.Some[silver.Exp](silver.NewPermLeCmp(replaced, silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos))
			}
			v.Decider().Assume(PermAtMostObj.Apply(rt.T2[Term, Term](instantiatedPermSum, FullPerm)), exp, exp, analysisInfos.OverrideDependencyType2(silver.InternalObj))
		}
	})
}
