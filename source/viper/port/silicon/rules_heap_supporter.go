// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silicon src/main/scala/rules/HeapSupporter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// HeapSupportRules: trait of the heap-related symbolic execution rules.
type HeapSupportRules interface {
	SymbolicExecutionRules
	Is_HeapSupportRules()
	EvalFieldAccess(s *State,
		fa *silver.FieldAccess,
		tRcvr Term,
		eRcvr rt.Option[silver.Exp],
		ve silver.VerificationError,
		v Verifier,
		analysisInfos AnalysisInfos,
		Q func(*State, Term, Verifier) VerificationResult) VerificationResult

	EvalCurrentPerm(s *State,
		h Heap,
		resAcc silver.ResourceAccess,
		identifier ChunkIdentifer,
		tArgs []Term,
		eArgs rt.Option[[]silver.Exp],
		v Verifier,
		analysisInfos AnalysisInfos,
		Q func(*State, Term, Verifier) VerificationResult) VerificationResult

	IsPossibleTrigger(s *State, fa *silver.FieldAccess) bool

	ExecFieldAssign(s *State,
		ass *silver.FieldAssign,
		tRcvr Term,
		eRcvrNew rt.Option[silver.Exp],
		tRhs Term,
		eRhsNew rt.Option[silver.Exp],
		pve silver.PartialVerificationError,
		v Verifier,
		analysisInfos AnalysisInfos,
		Q func(*State, Verifier) VerificationResult) VerificationResult

	TriggerResourceIfNeeded(s *State,
		resAcc silver.ResourceAccess,
		tArgs []Term,
		eArgs rt.Option[[]silver.Exp],
		v Verifier,
		analysisInfos AnalysisInfos) *State

	// Creates the chunk for a (quantified or non-quantified) magic wand with the given snapshot,
	// returning the chunk plus any ground definitions that should be conserved separately.
	CreateWandChunk(s *State,
		wand *silver.MagicWand,
		tArgs []Term,
		eArgs rt.Option[[]silver.Exp],
		snapshot *MagicWandSnapshot,
		v Verifier,
		analysisInfos AnalysisInfos) (Chunk, []Term, rt.Option[[]DebugExp])

	// The argument with which a predicate's function-unfold trigger is applied for the
	// instance with snapshot `snap`; `hLookup` is a heap in which the instance's chunk can
	// be looked up (the post-fold heap at fold sites, the pre-unfold heap at unfold sites).
	PredicateTriggerSnapArg(s *State, predicate *silver.Predicate, snap Term, hLookup Heap) Term

	// The snapshot with which the chunk of a folded predicate instance is produced,
	// given the snapshot `snap` obtained from consuming the predicate's body.
	FoldedPredicateSnapshot(s *State, predicate *silver.Predicate, tArgs []Term, snap Term) Term

	// The snapshot function with which the body of an unfolded predicate instance is
	// produced, given the snapshot `snap` obtained from consuming the instance and a heap
	// `hLookup` from before the consume.
	UnfoldedBodySnapshotFunction(s *State, predicate *silver.Predicate, tArgs []Term, snap Term, hLookup Heap, v Verifier) func(Sort, Verifier) Term

	// Applies a wand's snapshot `snapWand` to the left-hand side snapshot `snapLhs`
	// at apply time, yielding the snapshot of the wand's right-hand side.
	AppliedWandSnapshot(snapWand Term, snapLhs Term, s *State, v Verifier) Term

	// Combines the reserve heaps hUsed, hOps and hLhs into the heap used for evaluating
	// expressions while packaging a wand.
	MergeReserveHeaps(hUsed Heap, hOps Heap, hLhs Heap, s *State, v Verifier, analysisInfos AnalysisInfos) Heap

	// Adds a freshly packaged wand chunk to the given heap.
	AddWandChunk(h Heap, chWand Chunk, s *State, v Verifier) Heap

	// Merges the chunks consumed by a transfer (during packaging a wand) into the heap of
	// already-transferred permissions.
	MergeTransferredChunks(fr FunctionRecorder, s *State, h Heap, usedChunks []Chunk, v Verifier,
		analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap]

	// Whether this heap encoding contributes trigger terms for the given resource access
	// occurring in a quantifier's trigger set.
	HandlesResourceTrigger(ra silver.ResourceAccess, s *State) bool

	// The trigger-term alternatives contributed for a resource access in a trigger set,
	// together with axioms to assume and snapshot-map definitions to record. Each element
	// of the second component is one alternative; alternatives multiply the trigger sets.
	ResourceTriggerVariants(ra silver.ResourceAccess, s *State, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos) (
		[]Term, [][]Term, []*SnapshotMapDefinition, *State)

	// Adapts evaluated trigger terms to the trigger form of this heap encoding.
	AdaptTriggerTerms(terms []Term, s *State) []Term

	// The sort of the first argument of predicates' function-unfold trigger functions.
	PredicateTriggerSort() Sort

	// The state-dependent arguments of a heap-dependent function application (prepended to
	// the value arguments, also used for the f%precondition application), and the snapshot
	// recorded for the application during function verification. `snap` is the snapshot
	// obtained from consuming the function's precondition.
	FunctionAppSnapArgs(s *State, fn *silver.Function, tArgs []Term, snap Term, v Verifier) ([]Term, Term)

	// Consistency checks on the state at the beginning of an assert in package context.
	CheckEmptyExhaleExtState(s *State)

	// Triggers the wand resource if the produced chunk is a quantified one; a no-op otherwise.
	TriggerWandIfNeeded(s *State, wand *silver.MagicWand, chWand Chunk, v Verifier, analysisInfos AnalysisInfos) *State

	ConsumeSingle(s *State,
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
		Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult

	ConsumeQuantified(s *State,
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
		Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult

	ProduceSingle(s *State,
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
		Q func(*State, Verifier) VerificationResult) VerificationResult

	ProduceQuantified(s *State,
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
		Q func(*State, Verifier) VerificationResult) VerificationResult

	HavocResource(s *State,
		lhs Term,
		resource silver.Resource,
		condInfo HavocHelperData,
		v Verifier,
		analysisInfos AnalysisInfos) Heap

	CollectForPermConditions(s *State,
		resource silver.Resource,
		qVars []rt.Tuple2[*Var, *silver.LocalVar],
		tArgs []Term,
		eArgs rt.Option[[]silver.Exp]) []rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger]

	GetEmptyHeap(program *silver.Program, v Verifier, mayDefineNewVars bool) Heap
}

// Receiver for all methods of class DefaultHeapSupportRules (parts 1 and 2): `hs *DefaultHeapSupportRulesBase`;
// calls to overridable members go through `hs.self()`. The object value DefaultHeapSupporter is at the end of part 2.

// DefaultHeapSupportRules is the (extensible) class DefaultHeapSupportRules extends HeapSupportRules.
type DefaultHeapSupportRules interface {
	HeapSupportRules
	Is_DefaultHeapSupportRules()
}

// DefaultHeapSupportRulesBase carries the members of the class DefaultHeapSupportRules.
type DefaultHeapSupportRulesBase struct {
	SymbolicExecutionRulesBase
}

// DefaultHeapSupportRulesImpl is the class DefaultHeapSupportRules itself.
type DefaultHeapSupportRulesImpl struct {
	DefaultHeapSupportRulesBase
}

func NewDefaultHeapSupportRules() DefaultHeapSupportRules {
	x := &DefaultHeapSupportRulesImpl{}
	x.InitSelf(x)
	x.InitSymbolicExecutionRules()
	return x
}

func (*DefaultHeapSupportRulesBase) Is_HeapSupportRules()        {}
func (*DefaultHeapSupportRulesBase) Is_DefaultHeapSupportRules() {}

// self is Scala's this, needed to call overridable members.
func (hs *DefaultHeapSupportRulesBase) self() HeapSupportRules {
	return hs.Self().(HeapSupportRules)
}

func (hs *DefaultHeapSupportRulesBase) IsPossibleTrigger(s *State, fa *silver.FieldAccess) bool {
	return s.QpFields().Contains(fa.Field())
}

func (hs *DefaultHeapSupportRulesBase) ExecFieldAssign(s *State,
	ass *silver.FieldAssign,
	tRcvr Term,
	eRcvrNew rt.Option[silver.Exp],
	tRhs Term,
	eRhsNew rt.Option[silver.Exp],
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	debugOn := hs.DebugOn()
	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return true }, true, func() AnalysisInfos { return analysisInfos }) {
		return Q(s, v)
	}

	assLhs := ass.Lhs().(*silver.FieldAccess)
	field := assLhs.Field()
	ve := pve.DueTo(silver.NewInsufficientPermission(assLhs))
	seqOf := func(e silver.Exp) []silver.Exp { return []silver.Exp{e} }
	if s.QpFields().Contains(field) {
		exhaleFieldPerm := func(s1 *State, v1 Verifier, analysisInfos AnalysisInfos,
			QS func(*State, Verifier) VerificationResult) VerificationResult {

			qr := Predef.Qr()
			relevantChunks, otherChunks :=
				QuantifiedChunkSupporter.SplitHeap(s1.H(), NewBasicChunkIdentifier(field.Name()))
			hints := QuantifiedChunkSupporter.ExtractHints(rt.None[Term](), []Term{tRcvr})
			chunkOrderHeuristics := QuantifiedChunkSupporter.SingleReceiverChunkOrderHeuristic([]Term{tRcvr}, hints, v, analysisInfos)
			s2 := hs.self().TriggerResourceIfNeeded(s1, assLhs, []Term{tRcvr}, eRcvrNew.Map(seqOf), v, analysisInfos)
			v1.Decider().ClearModel()
			// splitting lhs and rhs to make permission flow analysis more precise
			lhsSourceInfos := analysisInfos.WithMergeInfo(silver.NewSimpleDependencyAnalysisMerge(silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(assLhs)))
			result, s3, remainingChunks, untouchedChunks := QuantifiedChunkSupporter.RemovePermissions(
				s2,
				relevantChunks,
				[]*Var{qr},
				executorWhen(debugOn, func() []*silver.LocalVarDecl {
					return []*silver.LocalVarDecl{silver.NewLocalVarDecl(qr.Id().Name(), silver.Ref, silver.NoPosition, silver.NoInfo, silver.NoTrafos)}
				}),
				qr.EqEqEq(tRcvr),
				eRcvrNew.Map(func(r silver.Exp) silver.Exp {
					return silver.NewEqCmp(silver.NewLocalVar(qr.Id().Name(), silver.Ref, silver.NoPosition, silver.NoInfo, silver.NoTrafos), r,
						silver.NoPosition, silver.NoInfo, silver.NoTrafos)
				}),
				rt.Some([]Term{tRcvr}),
				field,
				FullPerm,
				executorWhen(debugOn, func() silver.Exp {
					return silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
				}),
				chunkOrderHeuristics,
				v1,
				lhsSourceInfos)
			switch result.(type) {
			case *Complete:
				newTag := rt.Some(QuantifiedChunkSupporter.MostCommonTag(rt.Up[QuantifiedChunk](rt.Diff(relevantChunks, untouchedChunks))).
					GetOrElse(func() int { return v1.Counter(hs.Self()).Next() })) // extract tags from all involved chunks and pick majority
				h3 := HeapObj.Apply2(rt.Concat(rt.Up[Chunk](remainingChunks), rt.Up[Chunk](untouchedChunks), otherChunks))
				sm, smValueDef := QuantifiedChunkSupporter.SingletonSnapshotMap(s3, field, []Term{tRcvr}, tRhs, v1)
				v1.Decider().Prover().Comment(func() string { return "Definitional axioms for singleton-FVF's value" })
				debugExp := executorWhen(debugOn, func() DebugExp {
					return DebugExpObj.CreateInstance5("Definitional axioms for singleton-FVF's value", true)
				})
				v1.Decider().AssumeDefinition2(smValueDef, debugExp, analysisInfos)
				ch := QuantifiedChunkSupporter.CreateSingletonQuantifiedChunk([]*Var{qr},
					executorWhen(debugOn, func() []*silver.LocalVarDecl {
						return []*silver.LocalVarDecl{silver.NewLocalVarDecl("r", silver.Ref, ass.Pos(), ass.Info(), ass.ErrT())}
					}),
					field, []Term{tRcvr}, executorWhen(debugOn, func() []silver.Exp { return []silver.Exp{eRcvrNew.Get()} }), FullPerm,
					executorWhen(debugOn, func() silver.Exp { return silver.NewFullPerm(ass.Pos(), ass.Info(), ass.ErrT()) }),
					sm, newTag, s1.Program(), v, lhsSourceInfos.OverrideDependencyType2(silver.InternalObj).ForChunk())
				if s3.HeapDependentTriggers().Contains(field) {
					debugExp2 := executorWhen(debugOn, func() DebugExp {
						return DebugExpObj.CreateInstance4(fmt.Sprintf("FieldTrigger(%s.%s)", rt.Str(eRcvrNew), field.Name()))
					})
					v1.Decider().Assume2(FieldTriggerObj.Apply(rt.T3[string, Term, Term](field.Name(), sm, tRcvr)), debugExp2,
						lhsSourceInfos.OverrideDependencyType2(silver.TriggerObj))
				}
				s4 := s3.Copy(func(c *StateFields) { c.h = h3.Plus(ch) })
				s5 := s4
				if debugOn && s4.IsRecordingHeaps() {
					s5 = v.RecordIntermediateHeap(s4)
				}
				/* The action's continuation must be QS, not Q: otherwise the remainder of the
				 * method runs inside the retryable action, and any later failure re-runs it. */
				return QS(s5, v1)
			case *Incomplete:
				failure := hs.self().CreateFailure3(ve, v1, s3, "sufficient permission")
				hs.self().RecordFailedFalseAssertion(s3, v, analysisInfos)
				if s3.RetryLevel() == 0 && v.ReportFurtherErrors() {
					return failure.Combine(func() VerificationResult { return Q(s3, v) }, false)
				}
				return failure
			}
			panic(rt.NewMatchError(result))
		}
		/* See the corresponding comment in QuantifiedChunkSupport.consume: in the greedy QP modes,
		 * the exhale is wrapped in a retry point so that failures lead to chunks being merged
		 * during the state consolidation before retrying (and, for ExhaleMode.MoreCompleteOnDemand,
		 * to falling back to the complete algorithm). Unlike consumes, field assignments have no
		 * enclosing retry point, so without this wrapper the greedy modes would report spurious
		 * failures here. In the standard mode, the wrapper is skipped. */
		if rt.Equal(VerifierObj.Config().ExhaleModeQP(), MoreComplete) {
			return exhaleFieldPerm(s, v, analysisInfos, Q)
		}
		return ExecutionFlowController.TryOrFail0(s, v,
			func(s1 *State, v1 Verifier, QS func(*State, Verifier) VerificationResult) VerificationResult {
				return exhaleFieldPerm(s1, v1, analysisInfos, QS)
			}, Q)
	}

	description := fmt.Sprintf("consume %s: %s", rt.Str(ass.Pos()), rt.Str(ass))
	// splitting lhs and rhs to make permission flow analysis more precise
	lhsSourceInfos := analysisInfos.WithMergeInfo(silver.NewSimpleDependencyAnalysisMerge(silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(assLhs)))
	return ChunkSupporter.Consume(s, s.H(), field, []Term{tRcvr}, eRcvrNew.Map(seqOf), FullPerm,
		executorWhen(debugOn, func() silver.Exp { return silver.NewFullPerm(ass.Pos(), ass.Info(), ass.ErrT()) }), false, ve, v, description, lhsSourceInfos,
		func(s3 *State, h3 Heap, _ rt.Option[Term], v3 Verifier) VerificationResult {
			id := NewBasicChunkIdentifier(field.Name())
			newChunk := v3.ChunkFactory().CreateBasicChunk(FieldID, id, []Term{tRcvr}, eRcvrNew.Map(seqOf), tRhs, eRhsNew, FullPerm,
				executorWhen(debugOn, func() silver.Exp { return silver.NewFullPerm(ass.Pos(), ass.Info(), ass.ErrT()) }), s3.QpTag(),
				lhsSourceInfos.OverrideDependencyType2(silver.InternalObj).ForChunk())
			return ChunkSupporter.Produce(s3, h3, newChunk, v3, func(s4 *State, h4 Heap, v4 Verifier) VerificationResult {
				s5 := s4.Copy(func(c *StateFields) { c.h = h4 })
				s6 := s5
				if debugOn && s5.IsRecordingHeaps() {
					s6 = v.RecordIntermediateHeap(s5)
				}
				return Q(s6, v4)
			})
		})
}

func (hs *DefaultHeapSupportRulesBase) EvalCurrentPerm(s *State,
	h Heap,
	resAcc silver.ResourceAccess,
	identifier ChunkIdentifer,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, Verifier) VerificationResult) VerificationResult {

	debugOn := hs.DebugOn()
	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return true }, false, func() AnalysisInfos { return analysisInfos }) {
		return Q(s, NoPerm, v)
	}

	res := resAcc.Res(s.Program())
	/* It is assumed that, for a given field/predicate/wand identifier (res)
	 * either only quantified or only non-quantified chunks are used.
	 */
	usesQPChunks := s.IsQuantifiedResource(res)
	var s2 *State
	var currentPermAmount Term
	if usesQPChunks {
		formalVars := s.GetFormalArgVars(res, v)

		relevantChunks, _ := QuantifiedChunkSupporter.SplitHeap(h, identifier)

		s2_, smDef, pmDef := QuantifiedChunkSupporter.HeapSummarisingMaps(
			s, res, formalVars, relevantChunks, v, rt.None[Term](), rt.None[[]Term]())
		if s2_.IsUsedAsTrigger(res) {
			trigger := ResourceTriggerFunction.Apply(res, smDef.Sm(), tArgs, s.Program())
			argsString := rt.MkString(eArgs.ToSeq(), "", ", ", "")
			v.Decider().Assume2(trigger, executorWhen(debugOn, func() DebugExp {
				var name string
				switch r := res.(type) {
				case *silver.Field:
					name = r.Name()
				case *silver.Predicate:
					name = r.Name()
				case *silver.MagicWand:
					name = MagicWandIdentifierObj.Apply(r, s2_.Program()).String()
				default:
					panic(rt.NewMatchError(res))
				}
				return DebugExpObj.CreateInstance5(fmt.Sprintf("Resource trigger(%s(%s))", name, argsString), true)
			}), analysisInfos.OverrideDependencyType2(silver.TriggerObj))
		}

		currentPermAmount_ := ResourcePermissionLookup.Apply(res, pmDef.Pm(), tArgs, s2_.Program())

		if _, isField := res.(*silver.Field); isField {
			v.Decider().Prover().Comment(func() string {
				return fmt.Sprintf("perm(%s)  ~~>  assume upper permission bound", rt.Str(resAcc))
			})
			debugLabel := v.GetDebugOldLabel(s2_, resAcc.Pos(), rt.Some(h))
			exp := executorWhen(debugOn, func() silver.Exp {
				return silver.NewPermLeCmp(
					silver.NewDebugLabelledOld(silver.NewCurrentPerm(resAcc, silver.NoPosition, silver.NoInfo, silver.NoTrafos), debugLabel,
						silver.NoPosition, silver.NoInfo, silver.NoTrafos),
					silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos),
					silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
			v.Decider().Assume(PermAtMostObj.Apply(rt.T2[Term, Term](currentPermAmount_, FullPerm)), exp, exp.Map(s2_.SubstituteVarsInExp),
				analysisInfos.OverrideDependencyType2(silver.InternalObj))
		}

		s2, currentPermAmount = s2_, currentPermAmount_
	} else {
		chs := ChunkSupporter.FindChunksWithID(h.Values(), identifier)
		var q Term = NoPerm
		for _, ch := range chs {
			argsPairWiseEqual := AndObj.Apply2(rt.Map1(rt.Zip(tArgs, ch.Args()), func(p rt.Tuple2[Term, Term]) Term {
				return p.F1.EqEqEq(p.F2)
			}))
			q = PermPlusObj.Apply2(q, IteObj.Apply(rt.T3[Term, Term, Term](argsPairWiseEqual, ch.Perm(), NoPerm)))
		}
		s2, currentPermAmount = s, q
	}
	return Q(s2, currentPermAmount, v)
}

func (hs *DefaultHeapSupportRulesBase) EvalFieldAccess(s *State,
	fa *silver.FieldAccess,
	tRcvr Term,
	eRcvr rt.Option[silver.Exp],
	ve silver.VerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Term, Verifier) VerificationResult) VerificationResult {

	debugOn := hs.DebugOn()
	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return true }, false, func() AnalysisInfos { return analysisInfos }) {

		sort := v.SymbolConverter().ToSort(fa.Field().Typ())
		newVar := v.Decider().Fresh3(sort, rt.None[silver.PType]()) // just make sure the returned term typechecks
		s2 := s.Copy(func(c *StateFields) {
			c.functionRecorder = s.FunctionRecorder().RecordConstrainedVar(newVar, TrueObj)
		})
		return Q(s2, newVar, v)
	}

	if s.QpFields().Contains(fa.Field()) {
		fieldName := fa.Field().Name()
		relevantChunks, _ := QuantifiedChunkSupporter.SplitHeap(s.H(), NewBasicChunkIdentifier(fieldName))
		cached := s.SmCache().Get2(rt.T2[silver.Resource, []QuantifiedBasicChunk](fa.Field(), relevantChunks), rt.None[Term]())
		if entry, ok := cached.Unpack(); ok && !VerifierObj.Config().DisableValueMapCaching().Apply() {
			fvfDef, totalPermissions := entry.F1, entry.F2
			/* The next assertion must be made if the FVF definition is taken from the cache;
			 * in the other case it is part of quantifiedChunkSupporter.withValue.
			 */
			/* Re-emit definition since the previous definition could be nested under
			 * an auxiliary quantifier (resulting from the evaluation of some Silver
			 * quantifier in whose body field 'fa.field' was accessed)
			 * which is protected by a trigger term that we currently don't have.
			 */
			v.Decider().Assume2(AndObj.Apply2(fvfDef.ValueDefinitions()),
				executorWhen(debugOn, func() DebugExp { return DebugExpObj.CreateInstance5("Value definitions", true) }),
				analysisInfos.OverrideDependencyType2(silver.InternalObj))
			if s.HeapDependentTriggers().Contains(fa.Field()) {
				trigger := FieldTriggerObj.Apply(rt.T3[string, Term, Term](fieldName, fvfDef.Sm(), tRcvr))
				triggerExp := executorWhen(debugOn, func() DebugExp {
					return DebugExpObj.CreateInstance4(fmt.Sprintf("FieldTrigger(%s.%s)", rt.Str(eRcvr), fieldName))
				})
				v.Decider().Assume2(trigger, triggerExp, analysisInfos.OverrideDependencyType2(silver.TriggerObj))
			}
			if s.TriggerExp() {
				fvfLookup := LookupObj.Apply(rt.T3[string, Term, Term](fieldName, fvfDef.Sm(), tRcvr))
				fr1 := s.FunctionRecorder().RecordSnapshot(fa, v.Decider().Pcs().BranchConditions(), fvfLookup)
				s2 := s.Copy(func(c *StateFields) { c.functionRecorder = fr1 })
				return Q(s2, fvfLookup, v)
			}
			toAssert := Perms.IsPositive(totalPermissions.Replace(Predef.Qr(), tRcvr))
			return v.Decider().Assert(toAssert, analysisInfos, func(holds bool) VerificationResult {
				if !holds {
					debugExp := executorWhen(debugOn, func() silver.Exp {
						return Perms.IsPositive2(silver.NewCurrentPerm(fa, silver.NoPosition, silver.NoInfo, silver.NoTrafos),
							silver.NoPosition, silver.NoInfo, silver.NoTrafos)
					})
					failure := hs.self().CreateFailure5(ve, v, s, toAssert, debugExp)
					hs.self().RecordFailedAssertion(s, v, toAssert, debugExp, debugExp, analysisInfos)
					snap := v.Decider().Fresh3(v.SnapshotSupporter().OptimalSnapshotSort2(fa.Field(), s, v),
						executorWhen(debugOn, func() silver.PType { return silver.NewPUnknown() }))
					if s.RetryLevel() == 0 && v.ReportFurtherErrors() {
						return failure.Combine(func() VerificationResult { return Q(s, snap, v) }, false)
					}
					return failure
				}
				fvfLookup := LookupObj.Apply(rt.T3[string, Term, Term](fieldName, fvfDef.Sm(), tRcvr))
				fr1 := s.FunctionRecorder().RecordSnapshot(fa, v.Decider().Pcs().BranchConditions(), fvfLookup).RecordFvfAndDomain(fvfDef)
				possTriggers := s.PossibleTriggers()
				if s.HeapDependentTriggers().Contains(fa.Field()) && s.RecordPossibleTriggers() {
					possTriggers = s.PossibleTriggers().Updated(fa, FieldTriggerObj.Apply(rt.T3[string, Term, Term](fieldName, fvfDef.Sm(), tRcvr)))
				}
				s2 := s.Copy(func(c *StateFields) {
					c.functionRecorder = fr1
					c.possibleTriggers = possTriggers
				})
				return Q(s2, fvfLookup, v)
			})
		}

		var s2 *State
		var totalPerms, sm Term
		if len(relevantChunks) == 1 {
			head := relevantChunks[0]
			permVal := head.Perm()
			totalPermissions := Term_Replace2(permVal, rt.Up[Term](head.QuantifiedVars()), []Term{tRcvr})
			s2, totalPerms, sm = s, totalPermissions, head.(*QuantifiedFieldChunk).Fvf()
		} else {
			s2_, smDef1, pmDef1 := QuantifiedChunkSupporter.HeapSummarisingMaps(
				s,                   // s
				fa.Field(),          // resource
				[]*Var{Predef.Qr()}, // codomainQVars
				relevantChunks,      // relevantChunks
				v,                   // v
				rt.None[Term](),     // optSmDomainDefinitionCondition
				rt.None[[]Term]())   // optQVarsInstantiations
			perms := PermLookupObj.Apply(rt.T3[string, Term, Term](fieldName, pmDef1.Pm(), tRcvr))
			s2 = s2_.Copy(func(c *StateFields) {
				c.functionRecorder = s.FunctionRecorder().RecordFvfAndDomain(smDef1).RecordPermMap(pmDef1)
			})
			totalPerms, sm = perms, smDef1.Sm()
		}
		if s2.HeapDependentTriggers().Contains(fa.Field()) {
			trigger := FieldTriggerObj.Apply(rt.T3[string, Term, Term](fieldName, sm, tRcvr))
			triggerExp := executorWhen(debugOn, func() DebugExp {
				return DebugExpObj.CreateInstance4(fmt.Sprintf("FieldTrigger(%s.%s)", rt.Str(eRcvr), fieldName))
			})
			v.Decider().Assume2(trigger, triggerExp, analysisInfos.OverrideDependencyType2(silver.TriggerObj))
		}
		var permCheck Term
		var permCheckExp rt.Option[silver.Exp]
		var s3 *State
		if s2.TriggerExp() {
			permCheck = TrueObj
			permCheckExp = executorWhen(debugOn, func() silver.Exp {
				return silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
			s3 = s2
		} else {
			var lhs Term
			_, isLiteral := tRcvr.(Literal)
			_, isVar := tRcvr.(*Var)
			if isLiteral || isVar {
				s3, lhs = s2, TrueObj
			} else {
				// Make sure the receiver exists on the SMT level and is thus able to trigger any relevant quantifiers.
				rcvrVar := v.Decider().AppliedFresh("rcvr", tRcvr.Sort(),
					rt.Map1(s2.RelevantQuantifiedVariables3(), func(p rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]) Term { return p.F1 }))
				newFuncRec := s2.FunctionRecorder().RecordFreshSnapshot(rcvrVar.Applicable().(Function))
				s3 = s2.Copy(func(c *StateFields) { c.functionRecorder = newFuncRec })
				lhs = BuiltinEqualsObj.Apply(rt.T2[Term, Term](rcvrVar, tRcvr))
			}
			permCheck = ImpliesObj.Apply(rt.T2[Term, Term](lhs, Perms.IsPositive(totalPerms)))
			permCheckExp = executorWhen(debugOn, func() silver.Exp {
				return Perms.IsPositive2(silver.NewCurrentPerm(fa, fa.Pos(), fa.Info(), fa.ErrT()), fa.Pos(), fa.Info(), fa.ErrT())
			})
		}
		return v.Decider().Assert(permCheck, analysisInfos, func(holds bool) VerificationResult {
			if !holds {
				failure := hs.self().CreateFailure5(ve, v, s3, permCheck, permCheckExp)
				hs.self().RecordFailedAssertion(s3, v, permCheck, permCheckExp, permCheckExp, analysisInfos)
				snap := v.Decider().Fresh3(v.SnapshotSupporter().OptimalSnapshotSort2(fa.Field(), s3, v),
					executorWhen(debugOn, func() silver.PType { return silver.NewPUnknown() }))
				if s3.RetryLevel() == 0 && v.ReportFurtherErrors() {
					return failure.Combine(func() VerificationResult { return Q(s3, snap, v) }, false)
				}
				return failure
			}
			smLookup := LookupObj.Apply(rt.T3[string, Term, Term](fieldName, sm, tRcvr))
			fr2 := s3.FunctionRecorder().RecordSnapshot(fa, v.Decider().Pcs().BranchConditions(), smLookup)
			s4 := s3.Copy(func(c *StateFields) { c.functionRecorder = fr2 })
			return Q(s4, smLookup, v)
		})
	}

	resource := fa.Res(s.Program())
	return ChunkSupporter.Lookup(s, s.H(), resource, []Term{tRcvr},
		executorWhen(debugOn, func() []silver.Exp { return []silver.Exp{eRcvr.Get()} }), ve, v, analysisInfos,
		func(s2 *State, h2 Heap, tSnap Term, v2 Verifier) VerificationResult {
			fr := s2.FunctionRecorder().RecordSnapshot(fa, v2.Decider().Pcs().BranchConditions(), tSnap)
			s3 := s2.Copy(func(c *StateFields) {
				c.h = h2
				c.functionRecorder = fr
			})
			return Q(s3, tSnap, v)
		})
}

func (hs *DefaultHeapSupportRulesBase) TriggerResourceIfNeeded(s *State,
	resAcc silver.ResourceAccess,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	v Verifier,
	analysisInfos AnalysisInfos) *State {

	if !s.IsUsedAsTrigger(resAcc.Res(s.Program())) {
		return s
	}
	resource := resAcc.Res(s.Program())
	chunkId := ChunkIdentifier.Apply(resource, s.Program())
	tFormalArgs := s.GetFormalArgVars(resource, v)
	var name string
	switch acc := resAcc.(type) {
	case silver.LocationAccess:
		res := acc.Loc2(s.Program())
		name = res.Name()
	case *silver.MagicWand:
		mwi := MagicWandIdentifierObj.Apply(acc, s.Program())
		name = mwi.String()
	default:
		panic(rt.NewMatchError(resAcc))
	}
	trigger := func(sm Term) Term { return ResourceTriggerFunction.Apply(resource, sm, tArgs, s.Program()) }
	relevantChunks, _ := QuantifiedChunkSupporter.SplitHeap(s.H(), chunkId)
	smDef1, smCache1 := QuantifiedChunkSupporter.SummarisingSnapshotMap(
		s, resource, tFormalArgs, relevantChunks, v, rt.None[Term](), rt.None[[]Term]())
	eArgsStr := rt.MkString(eArgs.ToSeq(), "", ", ", "")
	debugExp := executorWhen(hs.DebugOn(), func() DebugExp {
		return DebugExpObj.CreateInstance(rt.Some(fmt.Sprintf("Resource trigger(%s(%s))", name, eArgsStr)), rt.Some[silver.Exp](resAcc),
			rt.Some[silver.Exp](resAcc), rt.None[Term](), true, InsertionOrderedSetObj_Empty[DebugExp]())
	})
	v.Decider().Assume2(trigger(smDef1.Sm()), debugExp, analysisInfos.OverrideDependencyType2(silver.TriggerObj))
	return s.Copy(func(c *StateFields) {
		c.smCache = smCache1
		c.functionRecorder = s.FunctionRecorder().RecordFvfAndDomain(smDef1)
	})
}

func (hs *DefaultHeapSupportRulesBase) CreateWandChunk(s *State,
	wand *silver.MagicWand,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	snapshot *MagicWandSnapshot,
	v Verifier,
	analysisInfos AnalysisInfos) (Chunk, []Term, rt.Option[[]DebugExp]) {

	debugOn := hs.DebugOn()
	if s.IsQuantifiedResource(wand) {
		formalVars := s.GetFormalArgVars(wand, v)
		formalVarExps := executorWhen(debugOn, func() []*silver.LocalVarDecl { return s.GetFormalArgDecls(wand) })
		// The singleton snapshot map maps the wand's arguments to its magic wand snap function.
		sm, smValueDef := QuantifiedChunkSupporter.SingletonSnapshotMap(s, wand, tArgs, snapshot.Mwsf(), v)
		v.Decider().Prover().Comment(func() string { return "Definitional axioms for singleton-SM's value" })
		debugExp := executorWhen(debugOn, func() DebugExp {
			return DebugExpObj.CreateInstance5("Definitional axioms for singleton-SM's value", true)
		})
		v.Decider().AssumeDefinition2(smValueDef, debugExp, analysisInfos)
		chunk := QuantifiedChunkSupporter.CreateSingletonQuantifiedChunk(formalVars, formalVarExps, wand, tArgs,
			eArgs, FullPerm, executorWhen(debugOn, func() silver.Exp {
				return silver.NewFullPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			}), sm, rt.None[int](), s.Program(), v, analysisInfos.ForChunk())
		return chunk, []Term{smValueDef}, executorWhen(debugOn, func() []DebugExp { return []DebugExp{debugExp.Get()} })
	}
	chunk := v.ChunkFactory().CreateMagicWandChunk(MagicWandIdentifierObj.Apply(wand, s.Program()), s.G().Values(), tArgs, eArgs, snapshot, FullPerm,
		executorWhen(debugOn, func() silver.Exp { return silver.NewFullPerm(wand.Pos(), wand.Info(), wand.ErrT()) }), rt.None[int](), analysisInfos.ForChunk())
	return chunk, []Term{}, executorWhen(debugOn, func() []DebugExp { return []DebugExp{} })
}

func (hs *DefaultHeapSupportRulesBase) TriggerWandIfNeeded(s *State, wand *silver.MagicWand, chWand Chunk, v Verifier, analysisInfos AnalysisInfos) *State {
	if ch, ok := chWand.(*QuantifiedMagicWandChunk); ok {
		return hs.self().TriggerResourceIfNeeded(s, wand, ch.SingletonArgs().Get(), ch.SingletonArgExps(), v, analysisInfos)
	}
	return s
}

func (hs *DefaultHeapSupportRulesBase) ProduceSingle(s *State,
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
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	debugOn := hs.DebugOn()
	useQPs := s.IsQuantifiedResource(resource)
	if useQPs {
		trigger := func(sm Term) Term { return ResourceTriggerFunction.Apply(resource, sm, tArgs, s.Program()) }
		tFormalArgs := s.GetFormalArgVars(resource, v)
		eFormalArgs := executorWhen(debugOn, func() []*silver.LocalVarDecl { return s.GetFormalArgDecls(resource) })
		return QuantifiedChunkSupporter.ProduceSingleLocation(
			s, resource, tFormalArgs, eFormalArgs, tArgs, eArgs, tSnap, tPerm, ePerm, trigger, mergeAndTrigger, v, analysisInfos, Q)
	}

	if w, ok := resource.(*silver.MagicWand); ok {
		return MagicWandSupporter.CreateChunk(s, w, MagicWandSnapshotObj.Apply(tSnap), pve, v, analysisInfos,
			func(s2 *State, chWand *MagicWandChunk, v2 Verifier) VerificationResult {
				return ChunkSupporter.Produce(s2, s2.H(), chWand, v2, func(s3 *State, h3 Heap, v3 Verifier) VerificationResult {
					return Q(s3.Copy(func(c *StateFields) { c.h = h3 }), v3)
				})
			})
	}

	chunkId := ChunkIdentifier.Apply(resource, s.Program())
	var resId BaseID
	var snap1 Term
	if _, isField := resource.(*silver.Field); isField {
		resId, snap1 = FieldID, tSnap
	} else {
		resId, snap1 = PredicateID, tSnap.Convert(Snap)
	}
	ch := v.ChunkFactory().CreateBasicChunk(resId, chunkId.(*BasicChunkIdentifier), tArgs, eArgs, snap1, eSnap, tPerm,
		ePerm, s.QpTag(), analysisInfos.ForChunk())
	if mergeAndTrigger {
		return ChunkSupporter.Produce(s, s.H(), ch, v, func(s2 *State, h2 Heap, v2 Verifier) VerificationResult {
			if predicate, isPredicate := resource.(*silver.Predicate); isPredicate && VerifierObj.Config().EnablePredicateTriggersOnInhale().Apply() &&
				rt.Equal(s2.FunctionRecorder(), NoopFunctionRecorder) &&
				!VerifierObj.Config().DisableFunctionUnfoldTrigger().Apply() {
				argsString := rt.MkString(eArgs.ToSeq(), "", ", ", "")
				debugExp := executorWhen(debugOn, func() DebugExp {
					return DebugExpObj.CreateInstance5(fmt.Sprintf("PredicateTrigger(%s(%s))", predicate.Name(), argsString), true)
				})
				v2.Decider().Assume2(AppObj.Apply2(s2.PredicateData().Apply(predicate.Name()).TriggerFunction(), rt.Prepend(snap1, tArgs)), debugExp,
					analysisInfos.OverrideDependencyType2(silver.TriggerObj))
			}
			return Q(s2.Copy(func(c *StateFields) { c.h = h2 }), v2)
		})
	}
	return Q(s.Copy(func(c *StateFields) { c.h = s.H().Plus(ch) }), v)
}

func (hs *DefaultHeapSupportRulesBase) ConsumeSingle(s *State,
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
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return true }, false, func() AnalysisInfos { return analysisInfos }) {
		return Q(s, h, rt.Some[Term](UnitObj), v)
	}

	resource := resAcc.Res(s.Program())
	useQPs := s.IsQuantifiedResource(resource)
	if useQPs {
		tFormalArgs := s.GetFormalArgVars(resource, v)
		eFormalArgs := executorWhen(hs.DebugOn(), func() []*silver.LocalVarDecl { return s.GetFormalArgDecls(resource) })
		return QuantifiedChunkSupporter.ConsumeSingleLocation(
			s, h, tFormalArgs, eFormalArgs, tArgs, eArgs, resAcc, tPerm, ePerm, returnSnap,
			rt.None[func([]QuantifiedBasicChunk) []QuantifiedBasicChunk](), pve, v, analysisInfos, Q)
	}
	var ve silver.VerificationError
	switch acc := resAcc.(type) {
	case silver.LocationAccess:
		ve = pve.DueTo(silver.NewInsufficientPermission(acc))
	case *silver.MagicWand:
		ve = pve.DueTo(silver.NewMagicWandChunkNotFound(acc))
	default:
		panic(rt.NewMatchError(resAcc))
	}
	description := fmt.Sprintf("consume %s: %s", rt.Str(resAcc.Pos()), rt.Str(resAcc))
	return ChunkSupporter.Consume(s, h, resource, tArgs, eArgs, tPerm, ePerm, returnSnap, ve, v, description, analysisInfos, Q)
}

func (hs *DefaultHeapSupportRulesBase) ProduceQuantified(s *State,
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
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	var tSnap Term
	switch r := resource.(type) {
	case *silver.Field:
		tSnap = sf(NewFieldValueFunction(v.SnapshotSupporter().OptimalSnapshotSort2(r, s, v), r.Name()), v)
	case *silver.Predicate:
		tSnap = sf(NewPredicateSnapFunction(s.PredicateSnapMap().Apply(r.Name()), r.Name()), v)
	case *silver.MagicWand:
		tSnap = sf(NewPredicateSnapFunction(MagicWandSnapFunction, qid), v)
	default:
		panic(rt.NewMatchError(resource))
	}

	return QuantifiedChunkSupporter.Produce(
		s,
		forall,
		resource,
		qvars,
		qvarExps,
		tFormalArgs,
		eFormalArgs,
		qid,
		optTrigger,
		tTriggers,
		auxGlobals,
		auxNonGlobals,
		auxGlobalsExp,
		auxNonGlobalsExp,
		tCond,
		eCond,
		tArgs,
		eArgs,
		tSnap,
		tPerm,
		ePerm,
		pve,
		negativePermissionReason,
		notInjectiveReason,
		v,
		analysisInfos,
		Q)
}

func (hs *DefaultHeapSupportRulesBase) ConsumeQuantified(s *State,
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
	Q func(*State, Heap, rt.Option[Term], Verifier) VerificationResult) VerificationResult {

	if InfeasiblePath.CanPathBeSkipped(v, func() bool { return true }, false, func() AnalysisInfos { return analysisInfos }) {
		return Q(s, h, rt.Some[Term](UnitObj), v)
	}

	return QuantifiedChunkSupporter.Consume(
		s,
		h,
		resource,
		qvars,
		qvarExps,
		tFormalArgs,
		eFormalArgs,
		qid,
		optTrigger,
		tTriggers,
		auxGlobals,
		auxNonGlobals,
		auxGlobalsExp,
		auxNonGlobalsExp,
		tCond,
		eCond,
		tArgs,
		eArgs,
		tPerm,
		ePerm,
		returnSnap,
		pve,
		negativePermissionReason,
		notInjectiveReason,
		insufficientPermissionReason,
		v,
		analysisInfos,
		Q)
}

func (hs *DefaultHeapSupportRulesBase) HavocResource(s *State,
	lhs Term,
	resource silver.Resource,
	condInfo HavocHelperData,
	v Verifier,
	analysisInfos AnalysisInfos) Heap {

	if s.IsQuantifiedResource(resource) {
		return hs.havocQuantifiedResource(s, lhs, resource, condInfo, v, analysisInfos)
	}
	return hs.havocNonQuantifiedResource(s, lhs, resource, condInfo, v, analysisInfos)
}

/** Havoc a non-quantified resource. This helper function is used by havoc and havocall.
 * Suppose we want to havoc a resource R(e1, ..., en).
 * We filter the heap to only consider chunks with R. For each chunk R(vars; s, p), we
 * replace it with R(vars; s', p) where s' := ite(cond, fresh, s).
 * `cond` is calculated using `condInfo` by a helper function
 *
 * @param s        the state
 * @param lhs      the havoc condition
 * @param resource the type of resource we are havocking
 * @param condInfo the info needed to calculate the snapshot replace condition
 * @param v        the verifier
 * @return the resulting heap
 */
func (hs *DefaultHeapSupportRulesBase) havocNonQuantifiedResource(s *State,
	lhs Term,
	resource silver.Resource,
	condInfo HavocHelperData,
	v Verifier,
	analysisInfos AnalysisInfos) Heap {

	id := ChunkIdentifier.Apply(resource, s.Program())
	split := ChunkSupporter.SplitHeap[NonQuantifiedChunk](s.H(), id)
	relevantChunks, otherChunks := split.F1, split.F2

	newChunks := rt.Map1(relevantChunks, func(chunk NonQuantifiedChunk) Chunk {
		if ch, ok := chunk.(*MagicWandChunk); ok {
			havockedSnap := v.Decider().Fresh("mwsf", MagicWandSnapFunction, executorWhen(hs.DebugOn(), func() silver.PType { return silver.NewPUnknown() }))
			cond := hs.replacementCond(lhs, ch.Args(), condInfo)
			magicWandSnapshot := MagicWandSnapshotObj.Apply(IteObj.Apply(rt.T3[Term, Term, Term](cond, havockedSnap, ch.Snap().(*MagicWandSnapshot).Mwsf())))
			return v.ChunkFactory().WithSnap(ch, magicWandSnapshot, rt.None[silver.Exp](), analysisInfos.ForChunk())
		}
		havockedSnap := UtilsPkg.FreshSnap(chunk.Snap().Sort(), v)
		cond := hs.replacementCond(lhs, chunk.Args(), condInfo)
		return v.ChunkFactory().WithSnap(chunk, IteObj.Apply(rt.T3[Term, Term, Term](cond, havockedSnap, chunk.Snap())), rt.None[silver.Exp](), analysisInfos.ForChunk())
	})
	return HeapObj.Apply2(rt.Concat(otherChunks, newChunks))
}

/** Havoc a quantified resource. This helper function is used by havoc and havocall.
 * Suppose we want to havoc a resource R(r1, ..., rn).
 * We filter the heap to only consider chunks with R. For each chunk R(rs; sm, pm), we
 * replace it with R(rs; sm', pm)
 * We axiomatize the new snapshot map sm' as follows:
 * forall rs :: !cond(rs) ==> sm(rs) == sm'(rs)
 * the snapshot replacement condition `cond` is calculated by a helper function
 * This axiomatization provides no information about values which satisfy the snapshot
 * replacement condition, thus these snapshots are in essence, havocked.
 *
 * @param s        the state
 * @param lhs      the havoc condition
 * @param resource the resource type that we will havoc
 * @param condInfo the info needed to calculate the snapshot replace function
 * @param v        the verifier
 * @return the resulting heap
 */
func (hs *DefaultHeapSupportRulesBase) havocQuantifiedResource(s *State,
	lhs Term,
	resource silver.Resource,
	condInfo HavocHelperData,
	v Verifier,
	analysisInfos AnalysisInfos) Heap {

	// Quantified field chunks are of the form R(r; sm, pm).
	// Conceptually, quantified predicate/wand chunks look like R(r1, ..., rn; sm, pm).
	// However, they are implemented as R(s; sm, pm). Thus, the snapshot map and permission
	// map take this aggregated quantifier s as input.
	// The arguments can be accessed via the snapshot destructors First and Second, e.g.
	//  r1 = First(s),
	//  r2 = First(Second(s)),
	//  ...
	var aggregateQvar *Var
	if _, isField := resource.(*silver.Field); isField {
		aggregateQvar = Predef.Qr()
	} else {
		aggregateQvar = Predef.Qs()
	}

	// Get the sequence of quantified variables (r1, ..., rn). For fields, this is the same
	// as aggregateQVar.
	codomainQVars := rt.Up[Term](s.GetFormalArgVars(resource, v))

	cond := hs.replacementCond(lhs, codomainQVars, condInfo)

	// The condition is in terms of (r1, ..., rn). We must write it in terms of s.
	// Create the map from codomainQVars to expressions on the aggregateQVar, e.g.
	// r1 -> First(s), r2 -> First(Second(s)), etc.
	// Use this to rewrite cond in terms of s
	codomainToAggregate := rt.MapOf(rt.Zip(codomainQVars, FromSnapTree.Apply(aggregateQvar, codomainQVars))...)
	transformedCond := cond.Replace3(codomainToAggregate)

	id := ChunkIdentifier.Apply(resource, s.Program())
	relevantChunks, otherChunks := QuantifiedChunkSupporter.SplitHeap(s.H(), id)

	newChunks := rt.Map1(relevantChunks, func(ch QuantifiedBasicChunk) Chunk {

		// Create a fresh snapshot map that we will axiomatize.
		// The argument additionalFvfArgs is an empty list because havocall statements cannot
		// be nested inside of quantifiers, thus it is impossible for us to be in a setting
		// with additional quantified variables.
		newSm := QuantifiedChunkSupporter.FreshSnapshotMap(s, resource, []Term{}, v)

		// axiomatize the snapshot map:
		//  forall s: Snap :: !cond(s) ==> sm(s) == sm'(s)
		lookupNew := ResourceLookup.Apply(resource, newSm, []Term{aggregateQvar}, s.Program())
		lookupOld := ResourceLookup.Apply(resource, ch.SnapshotMap(), []Term{aggregateQvar}, s.Program())
		newAxiom := Forall.Apply6(
			aggregateQvar,
			ImpliesObj.Apply(rt.T2[Term, Term](NotObj.Apply(transformedCond), lookupOld.EqEqEq(lookupNew))),
			[]*Trigger{TriggerObj.Apply2(lookupNew), TriggerObj.Apply2(lookupOld)},
			fmt.Sprintf("qp.smValDef%d", v.Counter(hs.Self()).Next()),
			true, // isGlobal. TODO: should the quantifier be global? Matches example in summarize_field
		)

		v.Decider().Prover().Comment(func() string { return "axiomatized snapshot map after havoc" })
		debugExp := executorWhen(hs.DebugOn(), func() DebugExp { return DebugExpObj.CreateInstance5("havoc new axiom", true) })
		v.Decider().Assume2(newAxiom, debugExp, analysisInfos)

		return v.ChunkFactory().WithSnapshotMap(ch, newSm, analysisInfos.ForChunk())
	})
	return HeapObj.Apply2(rt.Concat(newChunks, otherChunks))
}

/** Construct the condition that determines if we should replace a snapshot.
 * If we have havoc lhs ==> R(e1, ..., en) and we encounter the chunk R(r1, ..., rn; _, _),
 * then we should replace the snapshot if
 * cond := lhs && e1 == r1 && ... && en == rn
 * If we have havocall vs :: lhs(vs) ==> R(e1(vs), ..., en(vs)), then we assume that
 * e' is the inverse of the function (vs --> (e1(vs), ..., en(vs))).
 * If we encounter the chunk R(r1, ..., rn; _, _), then we should replace the snapshot if
 * cond := lhs(e'(e1(vs), ..., en(vs)))
 *
 * @param lhs       the havoc condition
 * @param chunkArgs the arguments to the chunk (r1, ..., rn)
 * @param condInfo  contains enough information to construct the snapshot replacement condition.
 *                  For havoc statements, it contains the variables (e1, ..., en)
 *                  For havocall statements, it contains the inverse function e'
 * @return the snapshot replacement condition
 */
func (hs *DefaultHeapSupportRulesBase) replacementCond(lhs Term, chunkArgs []Term, condInfo HavocHelperData) Term {
	switch data := condInfo.(type) {
	case *HavocOneData:
		eqs := AndObj.Apply2(rt.Map1(rt.Zip(chunkArgs, data.Args()), func(p rt.Tuple2[Term, Term]) Term { return p.F1.EqEqEq(p.F2) }))
		return AndObj.Apply(lhs, eqs)
	case *HavocallData:
		replaceMap := rt.EmptyMap[Term, Term]()
		for _, kv := range data.InverseFunctions().QvarsToInversesOf2(chunkArgs).Entries() {
			replaceMap = replaceMap.Updated(kv.F1, kv.F2)
		}
		codomainQVars := rt.Up[Term](data.CodomainQVars())
		return AndObj.Apply(lhs.Replace3(replaceMap),
			AndObj.Apply2(rt.Map1(data.ImagesOfCodomain(), func(t Term) Term { return Term_Replace2(t, codomainQVars, chunkArgs) })))
	}
	panic(rt.NewMatchError(condInfo))
}

func (hs *DefaultHeapSupportRulesBase) CollectForPermConditions(s *State,
	resource silver.Resource,
	qVars []rt.Tuple2[*Var, *silver.LocalVar],
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp]) []rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger] {

	debugOn := hs.DebugOn()
	usesQPChunks := s.IsQuantifiedResource(resource)
	resIdent := ChunkIdentifier.Apply(resource, s.Program())
	tVars := rt.Map1(qVars, func(p rt.Tuple2[*Var, *silver.LocalVar]) *Var { return p.F1 })
	noPerm := func() silver.Exp { return silver.NewNoPerm(silver.NoPosition, silver.NoInfo, silver.NoTrafos) }
	if usesQPChunks {
		chs := rt.Collect(s.H().Values(), func(c Chunk) (QuantifiedBasicChunk, bool) {
			ch, ok := c.(QuantifiedBasicChunk)
			return ch, ok && rt.Equal(ch.Id(), resIdent)
		})
		return rt.Map1(chs, func(ch QuantifiedBasicChunk) rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger] {
			bc := Perms.IsPositive(Term_Replace2(ch.Perm(), rt.Up[Term](ch.QuantifiedVars()), tArgs))
			var bcExp silver.Exp = silver.NewLocalVar("chunk has non-zero permission", silver.Bool, silver.NoPosition, silver.NoInfo, silver.NoTrafos) // TODO
			bcExpNew := executorWhen(debugOn, func() silver.Exp {
				permExp := ch.PermExp().Get()
				names := rt.Map1(ch.QuantifiedVarExps().Get(), func(d *silver.LocalVarDecl) string { return d.Name() })
				return silver.NewGeCmp(Ast.ReplaceVarsInExp(permExp, names, eArgs.Get()), noPerm(), permExp.Pos(), permExp.Info(), permExp.ErrT())
			})
			tTriggers := []*Trigger{TriggerObj.Apply2(ch.ValueAt(tArgs))}

			var trig Term
			switch c := ch.(type) {
			case *QuantifiedFieldChunk:
				trig = FieldTriggerObj.Apply(rt.T3[string, Term, Term](c.Id().(*BasicChunkIdentifier).Name(), c.Fvf(), rt.Head(tArgs)))
			case *QuantifiedPredicateChunk:
				trig = PredicateTriggerObj.Apply(rt.T3[string, Term, []Term](c.Id().(*BasicChunkIdentifier).Name(), c.Psf(), tArgs))
			case *QuantifiedMagicWandChunk:
				trig = PredicateTriggerObj.Apply(rt.T3[string, Term, []Term](rt.Str(c.Id()), c.Wsf(), tArgs))
			default:
				panic(rt.NewMatchError(ch))
			}
			return rt.T5(AndObj.Apply(trig, bc), rt.T2(bcExp, bcExpNew), tVars, StoreObj.Apply(), tTriggers)
		})
	}
	chs := ChunkSupporter.FindChunksWithID(s.H().Values(), resIdent)
	return rt.Map1(chs, func(ch NonQuantifiedChunk) rt.Tuple5[Term, rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], []*Var, Store, []*Trigger] {
		argsEqual := rt.Zip(tArgs, ch.Args())
		qvarDef := func(v rt.Tuple2[*Var, *silver.LocalVar]) rt.Tuple2[Term, Term] {
			return rt.Find(argsEqual, func(ae rt.Tuple2[Term, Term]) bool { return rt.Equal(ae.F1, v.F1) }).Get()
		}
		qvarDefs := rt.Map1(qVars, qvarDef)
		qvarDefMap := rt.MapOf(qvarDefs...)
		addedStore := StoreObj.Apply7(rt.Map1(qVars, func(v rt.Tuple2[*Var, *silver.LocalVar]) rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]] {
			return rt.T2[silver.AbstractLocalVar](v.F2, rt.T2(qvarDef(v).F2, rt.None[silver.Exp]()))
		}))
		argsEqualFiltered := rt.FilterNot(argsEqual, func(ae rt.Tuple2[Term, Term]) bool { return rt.Contains(qvarDefs, ae) })
		argsEqualSubst := rt.Map1(argsEqualFiltered, func(ae rt.Tuple2[Term, Term]) Term { return ae.F1.Replace3(qvarDefMap).EqEqEq(ae.F2) })
		cond := AndObj.Apply2(rt.Append(argsEqualSubst, Perms.IsPositive(ch.Perm())))

		var lhsExp silver.Exp = silver.NewLocalVar("chunk matches forperm pattern and has positive permission", silver.Bool, silver.NoPosition, silver.NoInfo, silver.NoTrafos) // TODO

		lhsExpNew := rt.None[silver.Exp]()
		if debugOn {
			argsEqualExps := rt.Map1(rt.Zip(eArgs.Get(), ch.ArgsExp().Get()), func(ae rt.Tuple2[silver.Exp, silver.Exp]) silver.Exp {
				return silver.NewEqCmp(ae.F1, ae.F2, silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
			permExp := ch.PermExp().Get()
			var isPositiveExpNew silver.Exp = silver.NewGeCmp(permExp, noPerm(), permExp.Pos(), permExp.Info(), permExp.ErrT())
			lhsExpNew = rt.Some(Ast.BigAnd(rt.Append(argsEqualExps, isPositiveExpNew)))
		}
		return rt.T5(cond, rt.T2(lhsExp, lhsExpNew), []*Var{}, addedStore, []*Trigger{})
	})
}

func (hs *DefaultHeapSupportRulesBase) GetEmptyHeap(program *silver.Program, v Verifier, mayDefineNewVars bool) Heap {
	return HeapObj.Apply()
}

func (hs *DefaultHeapSupportRulesBase) PredicateTriggerSnapArg(s *State, predicate *silver.Predicate, snap Term, hLookup Heap) Term {
	return snap.Convert(Snap)
}

func (hs *DefaultHeapSupportRulesBase) FoldedPredicateSnapshot(s *State, predicate *silver.Predicate, tArgs []Term, snap Term) Term {
	return snap.Convert(s.PredicateSnapMap().Apply(predicate.Name()))
}

func (hs *DefaultHeapSupportRulesBase) UnfoldedBodySnapshotFunction(s *State, predicate *silver.Predicate, tArgs []Term, snap Term, hLookup Heap, v Verifier) func(Sort, Verifier) Term {
	return UtilsPkg.ToSf(snap)
}

func (hs *DefaultHeapSupportRulesBase) AppliedWandSnapshot(snapWand Term, snapLhs Term, s *State, v Verifier) Term {
	if snapshot, ok := snapWand.(*MagicWandSnapshot); ok {
		return snapshot.ApplyToMWSF(snapLhs)
	}
	if wrapper, ok := snapWand.(*SortWrapper); ok {
		if snapshot, ok := wrapper.T().(*MagicWandSnapshot); ok {
			return snapshot.ApplyToMWSF(snapLhs)
		}
	}
	if rt.Equal(snapWand.Sort(), MagicWandSnapFunction) {
		return MWSFLookupObj.Apply(rt.T2[Term, Term](snapWand, snapLhs))
	}
	return snapWand
}

func (hs *DefaultHeapSupportRulesBase) MergeReserveHeaps(hUsed Heap, hOps Heap, hLhs Heap, s *State, v Verifier, analysisInfos AnalysisInfos) Heap {
	return hUsed.Plus2(hOps).Plus2(hLhs)
}

func (hs *DefaultHeapSupportRulesBase) AddWandChunk(h Heap, chWand Chunk, s *State, v Verifier) Heap {
	return h.Plus(chWand)
}

func (hs *DefaultHeapSupportRulesBase) MergeTransferredChunks(fr FunctionRecorder, s *State, h Heap, usedChunks []Chunk, v Verifier,
	analysisInfos AnalysisInfos) rt.Tuple2[FunctionRecorder, Heap] {

	return v.StateConsolidator(s).Merge(fr, s, h, HeapObj.Apply2(usedChunks), v, analysisInfos)
}

func (hs *DefaultHeapSupportRulesBase) HandlesResourceTrigger(ra silver.ResourceAccess, s *State) bool {
	return s.IsUsedAsTrigger(ra.Res(s.Program()))
}

func (hs *DefaultHeapSupportRulesBase) ResourceTriggerVariants(ra silver.ResourceAccess, s *State, pve silver.PartialVerificationError, v Verifier, analysisInfos AnalysisInfos) (
	[]Term, [][]Term, []*SnapshotMapDefinition, *State) {

	axioms, trigs, _, smDefs := hs.generateResourceTrigger(ra, s, pve, v, analysisInfos)
	return axioms, [][]Term{trigs}, smDefs, s
}

func (hs *DefaultHeapSupportRulesBase) AdaptTriggerTerms(terms []Term, s *State) []Term { return terms }

func (hs *DefaultHeapSupportRulesBase) PredicateTriggerSort() Sort { return Snap }

func (hs *DefaultHeapSupportRulesBase) FunctionAppSnapArgs(s *State, fn *silver.Function, tArgs []Term, snap Term, v Verifier) ([]Term, Term) {
	snap1 := snap.Convert(Snap)
	return []Term{snap1}, snap1
}

func (hs *DefaultHeapSupportRulesBase) CheckEmptyExhaleExtState(s *State) {
	rt.Assert(len(s.H().Values()) == 0, nil)
	rt.Assert(len(rt.Head(s.ReserveHeaps()).Values()) == 0, nil)
}

func (hs *DefaultHeapSupportRulesBase) generateResourceTrigger(ra silver.ResourceAccess,
	s *State,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos) ([]Term, []Term, Term, []*SnapshotMapDefinition) {

	axioms := []Term{}
	triggers := []Term{}
	var mostRecentTrig Term
	resource := ra.Res(s.Program())
	codomainQVars := s.GetFormalArgVars(resource, v)
	eArgs := ra.ArgsP(s.Program())
	chunkId := ChunkIdentifier.Apply(resource, s.Program())
	relevantChunks, _ := QuantifiedChunkSupporter.SplitHeap(s.H(), chunkId)
	optSmDomainDefinitionCondition := rt.None[Term]()
	if s.SmDomainNeeded() {
		v.Logger().Debug("Axiomatisation of an SM domain missing!")
	}
	smDef1, smCache1 := QuantifiedChunkSupporter.SummarisingSnapshotMap(
		s, resource, codomainQVars, relevantChunks, v, optSmDomainDefinitionCondition, rt.None[[]Term]())
	s1 := s.Copy(func(c *StateFields) { c.smCache = smCache1 })

	Evaluator.Evals(s1.Copy(func(c *StateFields) { c.triggerExp = true }), eArgs, executorPvef(pve), v, analysisInfos,
		func(_ *State, tArgs []Term, _ rt.Option[[]silver.Exp], _ Verifier) VerificationResult {
			axioms = rt.Concat(axioms, smDef1.ValueDefinitions())
			mostRecentTrig = ResourceTriggerFunction.Apply(resource, smDef1.Sm(), tArgs, s.Program())
			triggers = rt.Append(triggers, mostRecentTrig)
			return NewSuccess()
		})

	return axioms, triggers, mostRecentTrig, []*SnapshotMapDefinition{smDef1}
}

// DefaultHeapSupporterT is the object defaultHeapSupporter extends DefaultHeapSupportRules.
type DefaultHeapSupporterT struct {
	DefaultHeapSupportRulesBase
}

var DefaultHeapSupporter = newDefaultHeapSupporterT()

func newDefaultHeapSupporterT() *DefaultHeapSupporterT {
	x := &DefaultHeapSupporterT{}
	x.InitSelf(x)
	x.InitSymbolicExecutionRules()
	return x
}

var _ DefaultHeapSupportRules = DefaultHeapSupporter
