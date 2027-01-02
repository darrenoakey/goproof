// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/MagicWandSupporter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// MagicWandSupporterT is the object magicWandSupporter.
type MagicWandSupporterT struct {
	SymbolicExecutionRulesBase
}

var MagicWandSupporter = newMagicWandSupporterT()

func newMagicWandSupporterT() *MagicWandSupporterT {
	x := &MagicWandSupporterT{}
	x.InitSelf(x)
	return x
}

//  def checkWandsAreSelfFraming(s: State, g: Store, oldHeap: Heap, root: ast.Member, v: Verifier): VerificationResult =
//  {
//    val wands = Visitor.deepCollect(List(root), Nodes.subnodes){case wand: ast.MagicWand => wand}
//    var result: VerificationResult = Success()
//
//    breakable {
//      wands foreach {_wand =>
//        val err = MagicWandNotWellformed(_wand)
//
//        /* NOTE: Named wand, i.e. "wand w := A --* B", are currently not (separately) checked for
//         * self-framingness; instead, each such wand is replaced by "true --* true" (for the scope
//         * of the self-framingness checks implemented in this block of code).
//         * The reasoning here is that
//         *   (1) either A --* B is a wand that is actually used in the program, in which case
//         *       the other occurrences will be checked for self-framingness
//         *   (2) or A --* B is a wand that does not actually occur in the program, in which case
//         *       the verification will fail anyway
//         */
//        val trivialWand = (p: ast.Position) => ast.MagicWand(ast.TrueLit()(p), ast.TrueLit()(p))(p)
//        val wand = _wand.transform {
//          case v: ast.AbstractLocalVar if v.typ == ast.Wand => trivialWand(v.pos)
//        }()
//
//        val left = wand.left
//        val right = wand.withoutGhostOperations.right
//        val vs = Visitor.deepCollect(List(left, right), Nodes.subnodes){case v: ast.AbstractLocalVar => v}
//        val γ1 = Γ(vs.map(v => (v, fresh(v))).toIterable) + γ
//        val σ1 = Σ(γ1, Ø, g)
//
//        var σInner: S = null.asInstanceOf[S]
//
//        result =
//          locallyXXX {
//            produce(σ1, fresh, left, err, c)((σ2, c2) => {
//              σInner = σ2
//              Success()})
//          } && locallyXXX {
//            produce(σ1, fresh, right, err, c.copy(lhsHeap = Some(σInner.h)))((_, c4) =>
//              Success())}
//
//        result match {
//          case failure: Failure =>
//            /* Failure occurred. We transform the original failure into a MagicWandNotWellformed one. */
//            result = failure.copy(message = MagicWandNotWellformed(wand, failure.message.reason))
//            break()
//
//          case _: NonFatalResult => /* Nothing needs to be done*/
//        }
//      }
//    }
//
//    result
//  }

/**
 * Evaluate the wand's arguments and create a [[MagicWandChunk]] out of it.
 */
func (mw *MagicWandSupporterT) CreateChunk(s *State,
	wand *silver.MagicWand,
	snap *MagicWandSnapshot,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, *MagicWandChunk, Verifier) VerificationResult) VerificationResult {

	return mw.EvaluateWandArguments(s, wand, pve, v, analysisInfos,
		func(s1 *State, ts []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			var fullPermExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if mw.DebugOn() {
				fullPermExp = rt.Some[silver.Exp](silver.NewFullPerm(wand.Pos(), wand.Info(), wand.ErrT()))
			}
			newChunk := v1.ChunkFactory().CreateMagicWandChunk(MagicWandIdentifierObj.Apply(wand, s.Program()), s1.G().Values(), ts, esNew, snap, FullPerm,
				fullPermExp, rt.None[int](), analysisInfos.ForChunk())
			return Q(s1, newChunk, v1)
		})
}

/**
 * Evaluate all expressions inside the given magic wand instance in the current state.
 *
 * @param s State in which to expressions are evaluated.
 * @param wand Magic Wand instance.
 * @param Q Method whose second argument is used to return the evaluated terms of all expressions.
 */
func (mw *MagicWandSupporterT) EvaluateWandArguments(s *State,
	wand *silver.MagicWand,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, []Term, rt.Option[[]silver.Exp], Verifier) VerificationResult) VerificationResult {

	s1 := s.Copy(func(c *StateFields) { c.exhaleExt = false })
	es := wand.SubexpressionsToEvaluate(s.Program())

	return Evaluator.Evals(s1, es, func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
		func(s2 *State, ts []Term, esNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			return Q(s2.Copy(func(c *StateFields) { c.exhaleExt = s.ExhaleExt() }), ts, esNew, v1)
		})
}

// MagicWandSupporter_ConsumeFromMultipleHeaps is the generic Scala member
// consumeFromMultipleHeaps[CH <: Chunk]; Go methods cannot have type parameters,
// hence the package-level function.
func MagicWandSupporter_ConsumeFromMultipleHeaps[CH any](mw *MagicWandSupporterT, s *State,
	hs []Heap,
	pLoss Term,
	pLossExp rt.Option[silver.Exp],
	failure *Failure,
	qvars []*Var,
	v Verifier,
	analysisInfos AnalysisInfos,
	consumeFunction func(*State, Heap, Term, rt.Option[silver.Exp], Verifier) rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[CH]],
	Q func(*State, []Heap, []rt.Option[CH], Verifier) VerificationResult) VerificationResult {

	initialConsumptionResult := ConsumptionResultObj.Apply(pLoss, pLossExp, qvars, v, VerifierObj.Config().CheckTimeout().Apply(), analysisInfos)
	/* TODO: Introduce a dedicated timeout for the permission check performed by ConsumptionResult,
	 *       instead of using checkTimeout. Reason: checkTimeout is intended for checks that are
	 *       optimisations, e.g. detecting if a chunk provided no permissions or if a branch is
	 *       infeasible. The situation is somewhat different here: the check should be time-bounded
	 *       because not all permissions need to come from this stack, but the bound should be
	 *       (significantly) higher to reduce the chances of missing a chunk that can provide
	 *       permissions.
	 */
	result := initialConsumptionResult
	s1 := s
	heaps := []Heap{}
	consumedChunks := []rt.Option[CH]{}
	for _, heap := range hs {
		if _, isComplete := result.(*Complete); isComplete {
			heaps = rt.Prepend(heap, heaps)
			consumedChunks = rt.Prepend(rt.None[CH](), consumedChunks)
			continue
		}
		if inc, isIncomplete := result.(*Incomplete); isIncomplete {
			permsNeeded := inc.PermsNeeded()
			permsNeededExp := inc.PermsNeededExp()
			res := consumeFunction(s1, heap, permsNeeded, permsNeededExp, v)
			success, sOut, h, cch := res.F1, res.F2, res.F3, res.F4
			/* The snapshots of the chunks consumed from different heaps are equated. For non-quantified chunks,
			 * the equality is guarded by the chunks being for the same location (which was established when
			 * consuming) with positive permissions, and recorded as a definition: as such, it also holds
			 * outside of the current package operation, in particular in the surrounding one.
			 */
			var prevLast rt.Option[CH] = rt.None[CH]()
			for _, consumed := range consumedChunks { // cchs.flatten.lastOption
				if consumed.IsDefined() {
					prevLast = consumed
				}
			}
			tEq := magicWandConsumeEq(prevLast, cch)
			var snapDebug rt.Option[DebugExp] = rt.None[DebugExp]()
			if mw.DebugOn() {
				snapDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Snapshots", true))
			}
			v.Decider().AssumeDefinition2(tEq, snapDebug, analysisInfos)

			/* In the future it might be worth to recheck whether the permissions needed, in the case of
			 * success being an instance of Incomplete, are zero.
			 * For example if an assertion similar to x.f == 0 ==> acc(x.f) has previously been exhaled, Silicon
			 * currently branches and if we learn that x.f != 0 from tEq above one of the branches becomes
			 * infeasible. If a future version of Silicon would introduce conditionals to the permission term
			 * of the corresponding chunk instead of branching we might get something similar to
			 * Incomplete(W - (x.f == 0 ? Z : W)) for success, when using transfer to consume acc(x.f).
			 * After learning x.f != 0 we would then be done, which is not detected by a smoke check.
			 *
			 * Note that when tEq is assumed it should be ensured, that permissions have actually been taken
			 * from heap, i.e. that tEq does not result in already having the required permissions before
			 * consuming from heap.
			 */
			if v.Decider().CheckSmoke(analysisInfos, false) {
				result = NewComplete()
				s1 = sOut
				heaps = rt.Prepend(h, heaps)
				consumedChunks = rt.Prepend(cch, consumedChunks)
			} else {
				result = success
				s1 = sOut
				heaps = rt.Prepend(h, heaps)
				consumedChunks = rt.Prepend(cch, consumedChunks)
			}
		}
	}
	if _, isComplete := result.(*Complete); isComplete {
		rt.Assert(len(heaps) == len(hs), func() string { return "assertion failed" })
		rt.Assert(len(consumedChunks) == len(hs), func() string { return "assertion failed" })
		return Q(s1, rt.Reverse(heaps), rt.Reverse(consumedChunks), v)
	}
	mw.Self().(SymbolicExecutionRules).RecordFailedFalseAssertion(s1, v, analysisInfos)
	if s1.RetryLevel() == 0 && v.ReportFurtherErrors() {
		return failure.Combine(func() VerificationResult { return Q(s1, rt.Reverse(heaps), rt.Reverse(consumedChunks), v) }, false)
	}
	return failure
}

// magicWandConsumeEq computes the equality tEq between the snapshots of the
// chunks consumed from two heaps (see the comment in consumeFromMultipleHeaps).
func magicWandConsumeEq[CH any](prevLast rt.Option[CH], cch rt.Option[CH]) Term {
	if !prevLast.IsDefined() || !cch.IsDefined() {
		return TrueObj
	}
	prev, cur := any(prevLast.Get()), any(cch.Get())

	/* Equating wand snapshots would indirectly equate the actual left hand sides when they are applied
	 * and thus be unsound. Since fractional wands do not exist it is not necessary to equate their
	 * snapshots. Also have a look at the comments in the packageWand and applyWand methods.
	 */
	if magicWandIsWandChunk(prev) && magicWandIsWandChunk(cur) {
		return TrueObj
	}
	if ch1, ok1 := prev.(NonQuantifiedChunk); ok1 {
		if ch2, ok2 := cur.(NonQuantifiedChunk); ok2 {
			sameLocation := AndObj.Apply2(rt.Map1(rt.Zip(ch1.Args(), ch2.Args()), func(p rt.Tuple2[Term, Term]) Term {
				return EqualsObj.Apply(p.F1, p.F2)
			}))
			return ImpliesObj.Apply(rt.T2[Term, Term](
				AndObj.Apply(sameLocation, Perms.IsPositive(ch1.Perm()), Perms.IsPositive(ch2.Perm())),
				EqualsObj.Apply(ch1.Snap(), ch2.Snap())))
		}
	}
	if ch1, ok1 := prev.(QuantifiedBasicChunk); ok1 {
		if ch2, ok2 := cur.(QuantifiedBasicChunk); ok2 {
			return EqualsObj.Apply(ch1.SnapshotMap(), ch2.SnapshotMap())
		}
	}
	return TrueObj
}

// magicWandIsWandChunk is the type pattern `_: MagicWandChunk | _: QuantifiedMagicWandChunk`.
func magicWandIsWandChunk(ch any) bool {
	switch ch.(type) {
	case *MagicWandChunk, *QuantifiedMagicWandChunk:
		return true
	}
	return false
}

/**
 * Package a magic wand into a chunk. It performs the computation of the wand's footprint
 * and captures all values associated to these locations inside the wand's snapshot.
 *
 * {{{
 * package A --* B { <proofScript> }
 * }}}
 *
 * For reference see Chapter 3 and 5 of [[http://malte.schwerhoff.de/docs/phd_thesis.pdf Malte Schwerhoff's PhD thesis]]
 * and [[https://ethz.ch/content/dam/ethz/special-interest/infk/chair-program-method/pm/documents/Education/Theses/Nils_Becker_BA_report.pdf Nils Becker's Bachelor report]]
 *
 * The wand's snapshot is a fresh magic wand snap function (MWSF) `mwsf`, which maps snapshots of the
 * wand's LHS to snapshots of its RHS. Packaging a wand may branch (e.g. on the values of the LHS), and
 * each branch may define `mwsf` differently and result in a different state. Therefore:
 *   - The states of all branches are merged into a single state, where the branch conditions that depend
 *     on the LHS are replaced by conditions on unknown snapshots (see below).
 *   - The branch and path conditions of each branch (including the definition of `mwsf`), quantified
 *     over the LHS snapshot, are guarded by the wand's token, i.e. it is assumed that
 *     {{{
 *     forall lhs :: MW_token(mwsf, lhs) ==> (bcs_1(lhs) && pcs_1(lhs)) || ... || (bcs_n(lhs) && pcs_n(lhs))
 *     }}}
 *     Applying the wand yields the token for the snapshot of the consumed LHS (see [[applyWand]]),
 *     which makes these path conditions available.
 *
 * @param state Current state.
 * @param wand AST representation of the magic wand.
 * @param proofScript AST of the proof script. The proof script contains instructions how we can construct the RHS given the LHS.
 * @param pve Partial Verification Error that is used to report errors.
 * @param v Verifier instance.
 * @param Q Continuation-style function that is called with the resulting state and the chunk that was created.
 * @return Result of the overall verification process.
 */
func (mw *MagicWandSupporterT) PackageWand(state *State,
	wand *silver.MagicWand,
	proofScript *silver.Seqn,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Chunk, Verifier) VerificationResult) VerificationResult {

	/* The heaps of the surrounding state are not consolidated while packaging the wand (see
	 * StateConsolidator), since merging their chunks under the assumptions made while packaging
	 * (in particular, those about the wand's LHS) would be unsound. They are therefore consolidated
	 * beforehand, such that permissions that are known to alias can be transferred to the wand's footprint.
	 */
	sConsolidated := v.StateConsolidator(state).Consolidate(state, v)

	var s *State
	if sConsolidated.ExhaleExt() {
		s = sConsolidated
	} else {
		s = sConsolidated.Copy(func(c *StateFields) {
			c.reserveHeaps = []Heap{v.HeapSupporter().GetEmptyHeap(state.Program(), v, true), sConsolidated.H()}
		})
	}

	/* The wand's arguments (see MagicWand.subexpressionsToEvaluate) do not depend on the current heap,
	 * and thus not on the wand's LHS. They are evaluated upfront, in the current state, such that the
	 * path conditions resulting from their evaluation are not scoped to the package operation.
	 */
	return Evaluator.Evals(s, wand.SubexpressionsToEvaluate(s.Program()), func(silver.Exp) silver.PartialVerificationError { return pve }, v, analysisInfos,
		func(s1 *State, tArgs []Term, eArgs rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			return mw.packageWandWithArguments(s1, wand, tArgs, eArgs, proofScript, pve, v1, analysisInfos, Q)
		})
}

func (mw *MagicWandSupporterT) packageWandWithArguments(s *State,
	wand *silver.MagicWand,
	tArgs []Term,
	eArgs rt.Option[[]silver.Exp],
	proofScript *silver.Seqn,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Chunk, Verifier) VerificationResult) VerificationResult {

	stackSize := 3 + len(rt.Tail(s.ReserveHeaps()))
	// IMPORTANT: Size matches structure of reserveHeaps at [State RHS] below

	/* A snapshot (binary tree) will be constructed using First/Second datatypes,
	 * that preserves the original root. The leafs of this tree will later appear
	 * in the snapshot of the RHS at the appropriate places. Thus applying the wand's
	 * MWSF to the snapshot received from consuming the LHS when applying the wand
	 * preserves values from the LHS into the RHS.
	 * The snapshot root and the MWSF are shared by all branches of the package operation.
	 */
	freshSnapRoot := UtilsPkg.FreshSnap(Snap, v).(*Var)
	var ptype rt.Option[silver.PType] = rt.None[silver.PType]()
	if mw.DebugOn() {
		ptype = rt.Some[silver.PType](silver.NewPUnknown())
	}
	mwsf := v.Decider().Fresh("mwsf", MagicWandSnapFunction, ptype)
	wandSnapshot := MagicWandSnapshotObj.Apply(mwsf)

	/* The final state of each branch of the package operation, together with the branch and path
	 * conditions recorded on that branch (relative to the beginning of the package operation).
	 */
	recordedBranches := []rt.Tuple2[*State, RecordedPathConditions]{}

	/* TODO: When parallelising branches, some of the runtime assertions in the code below crash
	 *       during some executions - since such crashes are hard to debug, branch parallelisation
	 *       has been disabled for now.
	 */
	sEmp := s.Copy(func(c *StateFields) {
		c.h = v.HeapSupporter().GetEmptyHeap(s.Program(), v, true)
		c.reserveHeaps = []Heap{}
		c.exhaleExt = false
		c.parallelizeBranches = false
	})

	defineSnapshotAndRecordBranch := func(s5 *State, snapRhs Term, packageMark Mark, v5 Verifier) VerificationResult {
		v5.Decider().Prover().Comment(func() string {
			return fmt.Sprintf("Define MagicWandSnapFunction for wand %s on the current branch", rt.Str(wand))
		})
		var snapDebug rt.Option[DebugExp] = rt.None[DebugExp]()
		if mw.DebugOn() {
			snapDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Magic wand snapshot definition", true))
		}
		v5.Decider().AssumeDefinition2(EqualsObj.Apply(wandSnapshot.ApplyToMWSF(freshSnapRoot), snapRhs), snapDebug, analysisInfos)

		filtered := []rt.Tuple2[*Var, rt.Option[silver.AbstractLocalVar]]{}
		for _, p := range s5.PackagingWandSnapshots() {
			if !rt.Equal(p.F1, freshSnapRoot) {
				filtered = rt.Append(filtered, p)
			}
		}
		s6 := s5.Copy(func(c *StateFields) {
			c.packagingWandSnapshots = filtered
			c.parallelizeBranches = s.ParallelizeBranches() /* See comment above */
		})
		recordedBranches = rt.Append(recordedBranches, rt.T2[*State, RecordedPathConditions](s6, v5.Decider().Pcs().After(packageMark)))
		return NewSuccess()
	}

	analysisLabels := InsertionOrderedSetObj_Empty[Term]()
	tempResult := ExecutionFlowController.Locally(sEmp, v, func(s1 *State, v1 Verifier) VerificationResult {
		packageMark := v1.Decider().SetPathConditionMark()

		// Record the abstract LHS snapshot so that new declarations created while packaging are parameterized by it
		// (see State.packagingWandSnapshots); each apply of the resulting wand then gets its own LHS snapshot.
		var freshSnapshotRootVar rt.Option[silver.AbstractLocalVar] = rt.None[silver.AbstractLocalVar]()
		if mw.DebugOn() {
			freshSnapshotRootVar = rt.Some[silver.AbstractLocalVar](silver.NewLocalVar("LHS", silver.InternalTypeObj, silver.NoPosition, silver.NoInfo, silver.NoTrafos))
		}
		s1WithSnapRoot := s1.Copy(func(c *StateFields) {
			c.packagingWandSnapshots = rt.Prepend(rt.T2[*Var, rt.Option[silver.AbstractLocalVar]](freshSnapRoot, freshSnapshotRootVar), s1.PackagingWandSnapshots())
		})

		// Produce the wand's LHS.
		analysisInfosLeft := analysisInfos.OverrideSourceInfo(silver.NewExpDependencyAnalysisSourceInfo(wand.Left(), wand.Left().Pos()))
		return Producer.Produce(s1WithSnapRoot.Copy(func(c *StateFields) { c.conservingSnapshotGeneration = true }),
			UtilsPkg.ToSf(freshSnapRoot), wand.Left(), pve, v1, analysisInfosLeft,
			func(sLhs *State, v2 Verifier) VerificationResult {
				proofScriptCfg := proofScript.ToCfg(true, true)
				emptyHeap := v2.HeapSupporter().GetEmptyHeap(sLhs.Program(), v2, true)

				/* Expected shape of reserveHeaps is either
				 *   [hEmp, hOuter]
				 * if we are executing a package statement (i.e. if we are coming from the executor), or
				 *   [hEmp, hOps, ..., hOuterLHS, hOuter]
				 * if we are executing a package ghost operation (i.e. if we are coming from the consumer).
				 */
				oldHeaps := s.OldHeaps().Updated(VerifierObj.MAGIC_WAND_LHS_STATE_LABEL(), sLhs.H())
				s2 := sLhs.Copy(func(c *StateFields) {
					c.g = s.G() // TODO: s1.g? And analogously, s1 instead of s further down?
					c.h = emptyHeap
					c.reserveHeaps = rt.Prepend(emptyHeap, rt.Prepend(emptyHeap, rt.Prepend(sLhs.H(), s.ReserveHeaps()[1:]))) /* [State RHS] */
					c.reserveCfgs = rt.Prepend(proofScriptCfg, sLhs.ReserveCfgs())
					c.exhaleExt = true
					c.oldHeaps = oldHeaps
					c.conservingSnapshotGeneration = s.ConservingSnapshotGeneration()
				})
				/* s2.reserveHeaps is [hUsed, hOps, hLHS, ...], where hUsed and hOps are initially
				 * empty, and where the dots represent the heaps belonging to surrounding package/packaging
				 * operations. hOps will be populated while processing the RHS of the wand to package.
				 * More precisely, each ghost operation (folding, applying, etc.) that is executed
				 * populates hUsed during its execution. This is done by transferring permissions
				 * from heaps lower in the stack, and by adding new chunks, e.g. a folded predicate.
				 * Afterwards, it merges hUsed and hOps, which replaces hOps. hUsed is replaced by a
				 * new empty heap. See also the final state updates in, e.g. method `applyingWand`
				 * or `unfoldingPredicate` below.
				 */
				rt.Assert(stackSize == len(s2.ReserveHeaps()), func() string { return "assertion failed" })

				// Execute proof script, i.e. the part written after the magic wand wrapped by curly braces.
				// The proof script should transform the current state such that we can consume the wand's RHS.
				return Executor.Exec(s2, proofScriptCfg, v2,
					func(proofScriptState *State, proofScriptVerifier Verifier) VerificationResult {
						// Consume the wand's RHS and produce a snapshot which records all the values of variables on the RHS.
						// This part indirectly calls the methods `this.transfer` and `this.consumeFromMultipleHeaps`.
						return Consumer.Consume(
							proofScriptState.Copy(func(c *StateFields) {
								c.oldHeaps = s2.OldHeaps()
								c.reserveCfgs = rt.Tail(proofScriptState.ReserveCfgs())
							}),
							wand.Right(), true, pve, proofScriptVerifier, analysisInfos,
							func(s3 *State, snapRhs rt.Option[Term], v3 Verifier) VerificationResult {
								analysisLabels = v.Decider().Pcs().After(packageMark).AnalysisLabels()
								return defineSnapshotAndRecordBranch(s3.Copy(func(c *StateFields) {
									c.exhaleExt = false
									c.oldHeaps = s.OldHeaps()
								}), snapRhs.Get(), packageMark, v3)
							})
					})
			})
	})
	_ = analysisLabels // assigned but never read, as in the Scala source

	var sJoined *State
	if len(recordedBranches) == 0 {
		// No results mean that packaging the wand resulted in inconsistent states on all paths,
		// and thus, that no wand chunk was created. In order to continue, we create one now, whose
		// snapshot function remains unconstrained.
		// Moreover, we need to set reserveHeaps to structurally match [State RHS] below.
		emptyHeap := v.HeapSupporter().GetEmptyHeap(sEmp.Program(), v, true)
		sJoined = sEmp.Copy(func(c *StateFields) {
			c.reserveHeaps = rt.Prepend(emptyHeap, rt.Prepend(emptyHeap, rt.Prepend(emptyHeap, s.ReserveHeaps()[1:])))
			c.parallelizeBranches = s.ParallelizeBranches()
		})
	} else {
		/* Merge the states of all branches into a single state, in which the heaps (and the store) are
		 * conditionalised by the branch conditions.
		 *
		 * The branch conditions, and the resulting heaps, may depend on the LHS (i.e. on freshSnapRoot).
		 * The LHS is only known when the wand is applied, which may happen several times with different
		 * LHSs (e.g. using applying-expressions), so after the package operation, the state must not
		 * allow deducing anything about "the" LHS: for each branch, freshSnapRoot is replaced by a fresh
		 * and unconstrained snapshot. E.g. for
		 *   package acc(x.b) --* (x.b ? acc(x.f) : acc(x.g))
		 * the footprint must include both x.f and x.g: afterwards, x.g remains available only under a
		 * condition on one unknown snapshot, and x.f only under a condition on another one, so neither is
		 * available, not even after applying the wand (and learning something about the actual LHS).
		 * Chunks that exist on all branches remain unconditionally available, and branch conditions that
		 * do not depend on the LHS are kept as they are, e.g. for
		 *   package acc(x.b) --* (b ? (x.b ? acc(x.f) : acc(x.g)) : acc(x.h))
		 * x.h remains available if b holds, and x.f and x.g remain available if b does not hold.
		 */
		branchesToMerge := []rt.Tuple3[*State, Term, rt.Option[silver.Exp]]{}
		for _, rb := range recordedBranches {
			sBranch, pcs := rb.F1, rb.F2
			unknownLhs := UtilsPkg.FreshSnap(Snap, v)
			replaceLhs := func(t Term) Term { return t.Replace(freshSnapRoot, unknownLhs) }
			replaceLhsInHeap := func(h Heap) Heap {
				return HeapObj.Apply2(rt.Map1(h.Values(), func(hv Chunk) Chunk {
					return v.ChunkFactory().Substitute2(hv, rt.MapOf(rt.T2[Term, Term](freshSnapRoot, unknownLhs)), analysisInfos.ForChunk())
				}))
			}
			sBranchWithUnknownLhs := sBranch.Copy(func(c *StateFields) {
				c.h = replaceLhsInHeap(sBranch.H())
				c.reserveHeaps = rt.Map1(sBranch.ReserveHeaps(), replaceLhsInHeap)
			})
			condition := replaceLhs(AndObj.Apply2(pcs.BranchConditions()))
			var conditionExp rt.Option[silver.Exp] = rt.None[silver.Exp]()
			if mw.DebugOn() {
				conditionExp = rt.Some[silver.Exp](Ast.BigAnd(rt.Map1(pcs.BranchConditionExps(), func(bce rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) silver.Exp {
					return bce.F2.Get()
				})))
			}
			branchesToMerge = rt.Append(branchesToMerge, rt.T3(sBranchWithUnknownLhs, condition, conditionExp))
		}

		sMerged := branchesToMerge[0].F1
		condAcc := branchesToMerge[0].F2
		condAccExp := branchesToMerge[0].F3
		for _, btm := range branchesToMerge[1:] {
			sBranch, cond, condExp := btm.F1, btm.F2, btm.F3
			sMerged = StateObj.Merge3(sMerged, condAcc, condAccExp, sBranch, cond, condExp, v, analysisInfos)
			condAcc = OrObj.Apply(condAcc, cond)
			condAccExp = condAccExp.Map(func(cae silver.Exp) silver.Exp {
				return silver.NewOr(cae, condExp.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
			})
		}

		/* The branch and path conditions recorded on each branch, including the definition of the
		 * wand's MWSF for that branch, are only known to hold for the LHS the branch was taken for.
		 * They are therefore quantified over the LHS snapshot and guarded by the wand's token, which
		 * is yielded for the actual LHS snapshot when the wand is applied.
		 */
		branchConditions := rt.Map1(recordedBranches, func(rb rt.Tuple2[*State, RecordedPathConditions]) Term {
			pcs := rb.F2
			return AndObj.Apply2(rt.Concat(pcs.BranchConditions(), pcs.Conditionalized()))
		})
		token := wandSnapshot.YieldToken(freshSnapRoot)
		tokenAxiom := Forall.Apply(freshSnapRoot, ImpliesObj.Apply(rt.T2[Term, Term](token, OrObj.Apply2(branchConditions))), TriggerObj.Apply2(token))
		v.Decider().Prover().Comment(func() string {
			return fmt.Sprintf("Path conditions recorded while packaging wand %s, guarded by the wand's token", rt.Str(wand))
		})
		var tokenDebug rt.Option[DebugExp] = rt.None[DebugExp]()
		if mw.DebugOn() {
			tokenDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance6("Path conditions recorded while packaging the magic wand", tokenAxiom, true))
		}
		v.Decider().Assume2(tokenAxiom, tokenDebug, analysisInfos /* TODO ake */)

		/* Producing the wand's LHS and executing the proof script can introduce definitional path
		 * conditions, e.g. definitions of new snapshot and permission maps (see Decider.assumeDefinition),
		 * which are in general necessary to proceed after the package operation, e.g. to know which
		 * permissions have been consumed from the surrounding heaps. Definitions that do not depend on
		 * the LHS are therefore kept (as definitions, such that a surrounding package operation keeps
		 * them as well); the others are available through the wand's token.
		 */
		definitions := []Term{}
		for _, rb := range recordedBranches {
			definitions = rt.Concat(definitions, rb.F2.DefiningAssumptions().Iterator())
		}
		definitions = rt.Filter(rt.Distinct(definitions), func(d Term) bool { return !d.Contains(freshSnapRoot) })
		v.Decider().Prover().Comment(func() string {
			return fmt.Sprintf("Definitions recorded while packaging wand %s", rt.Str(wand))
		})
		var defDebug rt.Option[DebugExp] = rt.None[DebugExp]()
		if mw.DebugOn() {
			defDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Definitions recorded while packaging the magic wand", true))
		}
		v.Decider().AssumeDefinition(definitions, defDebug, analysisInfos /* TODO ake */)

		/* Merging the states of several branches results in several chunks for the same location, each guarded
		 * by the corresponding branch condition. Consuming from such heaps is incomplete (in particular, the
		 * greedy consumption strategy only takes permissions from one chunk per heap), so the merged state is
		 * consolidated, as is done when joining branches elsewhere (see JoinDataEntry.pathConditionAwareMerge).
		 */
		if len(recordedBranches) > 1 {
			sJoined = v.StateConsolidator(sMerged).Consolidate(sMerged, v)
		} else {
			sJoined = sMerged
		}
	}

	s7 := sJoined.Copy(func(c *StateFields) { c.reserveHeaps = rt.Drop(sJoined.ReserveHeaps(), 3) })
	// Ground definitions (e.g. of a quantified wand's snapshot map) are assumed in the current scope by createWandChunk.
	chWand, _, _ := v.HeapSupporter().CreateWandChunk(s7, wand, tArgs, eArgs, wandSnapshot, v, analysisInfos)

	return tempResult.Combine(func() VerificationResult { return Q(s7, chWand, v) }, false)
}

/**
 * Apply a magic wand to the current state. This consumes the magic wand itself and the LHS of the wand, and then produces the RHS.
 *
 * @param s Current state.
 * @param wand The AST instance of the magic wand to apply.
 * @param pve Partial Verification Error that is used to report errors.
 * @param v Verifier instance.
 * @param Q Continuation-style function that is called with the resulting state and the verification result.
 * @return Result of the overall verification process.
 */
func (mw *MagicWandSupporterT) ApplyWand(s *State,
	wand *silver.MagicWand,
	pve silver.PartialVerificationError,
	v Verifier,
	analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	// Consume the magic wand instance "A --* B".
	return Consumer.Consume(s, wand, true, pve, v, analysisInfos,
		func(s1 *State, snapWand rt.Option[Term], v1 Verifier) VerificationResult {
			// Consume the wand's LHS "A".
			return Consumer.Consume(s1, wand.Left(), true, pve, v1, analysisInfos,
				func(s2 *State, snapLhs rt.Option[Term], v2 Verifier) VerificationResult {
					/* It is assumed that snap and MagicWandSnapshot.abstractLhs are structurally the same.
					 * Equating the two snapshots is sound iff a wand is applied only once.
					 * The old solution in this case did use this assumption:
					 * v2.decider.assume(snap === snapWand.abstractLhs)
					 */
					rt.Assert(rt.Equal(snapLhs.Get().Sort(), Snap), func() string {
						return fmt.Sprintf("expected snapshot but found: %s", rt.Str(snapLhs))
					})

					// Create copy of the state with a new labelled heap (i.e. `oldHeaps`) called "lhs".
					s3 := s2.Copy(func(c *StateFields) {
						c.oldHeaps = s1.OldHeaps().Updated(VerifierObj.MAGIC_WAND_LHS_STATE_LABEL(), mw.GetEvalHeap(s1, v2))
					})

					// Look up the RHS snapshot by applying snapLhs to the wand's MWSF (a (wrapped)
					// MagicWandSnapshot for an individual wand, or an MWSF-sorted lookup for a quantified one).
					magicWandSnapshotLookup := v2.HeapSupporter().AppliedWandSnapshot(snapWand.Get(), snapLhs.Get(), s2, v2)

					// Yield the wand's token for the consumed LHS. This makes the path conditions that were recorded
					// while packaging the wand (in particular, the definition of its MWSF) available, see packageWand.
					if lookup, ok := magicWandSnapshotLookup.(*MWSFLookup); ok {
						var tokenDebug rt.Option[DebugExp] = rt.None[DebugExp]()
						if mw.DebugOn() {
							tokenDebug = rt.Some[DebugExp](DebugExpObj.CreateInstance5("Magic wand token", true))
						}
						v2.Decider().Assume2(MagicWandTokenObj.Apply(rt.T2[Term, Term](lookup.Mwsf(), snapLhs.Get())), tokenDebug, analysisInfos)
					}

					// Produce the wand's RHS.
					return Producer.Produce(s3.Copy(func(c *StateFields) { c.conservingSnapshotGeneration = true }),
						UtilsPkg.ToSf(magicWandSnapshotLookup), wand.Right(), pve, v2, analysisInfos,
						func(s4 *State, v3 Verifier) VerificationResult {
							// Recreate old state without the magic wand, and the state with the oldHeap called lhs.
							s5 := s4.Copy(func(c *StateFields) {
								c.g = s1.G()
								c.conservingSnapshotGeneration = s3.ConservingSnapshotGeneration()
							})

							// Consolidate the state and remove labelled old heap "lhs".
							consolidated := v3.StateConsolidator(s5).Consolidate(s5, v3)
							s6 := consolidated.Copy(func(c *StateFields) { c.oldHeaps = s1.OldHeaps() })

							return Q(s6, v3)
						})
				})
		})
}

// MagicWandSupporter_Transfer is the generic Scala member transfer[CH <: Chunk];
// Go methods cannot have type parameters, hence the package-level function.
func MagicWandSupporter_Transfer[CH any](mw *MagicWandSupporterT, s *State,
	perms Term,
	permsExp rt.Option[silver.Exp],
	failure *Failure,
	qvars []*Var,
	v Verifier,
	analysisInfos AnalysisInfos,
	consumeFunction func(*State, Heap, Term, rt.Option[silver.Exp], Verifier) rt.Tuple4[ConsumptionResult, *State, Heap, rt.Option[CH]],
	Q func(*State, []CH, Verifier) VerificationResult) VerificationResult {

	/* Note that all path conditions added while consuming (e.g. about new snapshots) are recorded by the
	 * enclosing package operation, and made available once the packaged wand is applied.
	 */
	return ExecutionFlowController.TryOrFail2(s, v,
		func(s1 *State, v1 Verifier, QS func(*State, any, any, Verifier) VerificationResult) VerificationResult {
			return MagicWandSupporter_ConsumeFromMultipleHeaps[CH](mw, s1, rt.Tail(s1.ReserveHeaps()), perms, permsExp, failure, qvars, v1, analysisInfos,
				consumeFunction,
				func(s2 *State, hs2 []Heap, chs2 []rt.Option[CH], v2 Verifier) VerificationResult {
					return QS(s2, hs2, chs2, v2)
				})
		},
		func(s2 *State, r1 any, r2 any, v2 Verifier) VerificationResult {
			hs2 := rt.As[[]Heap](r1)
			chs2 := rt.As[[]rt.Option[CH]](r2)
			s3 := s2.Copy(func(c *StateFields) { c.reserveHeaps = rt.Prepend(s.ReserveHeaps()[0], hs2) })

			usedChunks := []CH{}
			for _, o := range chs2 {
				if ch, ok := o.Unpack(); ok {
					usedChunks = rt.Append(usedChunks, ch)
				}
			}
			merged := v2.HeapSupporter().MergeTransferredChunks(s3.FunctionRecorder(), s2, s2.ReserveHeaps()[0], rt.Up[Chunk](usedChunks), v2, analysisInfos)
			fr4, hUsed := merged.F1, merged.F2

			s4 := s3.Copy(func(c *StateFields) {
				c.functionRecorder = fr4
				c.reserveHeaps = rt.Prepend(hUsed, rt.Tail(s3.ReserveHeaps()))
			})

			/* All consumed chunks are returned. For the default chunk formats, using any of
			 * them (conventionally the last) is fine w.r.t. the snapshot of the chunk, since
			 * consumeFromMultipleHeaps equates the snapshots of all usedChunks; the exception
			 * are magic wand chunks, where usedChunks is potentially a series of empty chunks
			 * (perm = Z) followed by the one that was actually consumed. Chunk formats whose
			 * consumed chunks record the taken amounts (e.g. mask/heap chunks) must combine
			 * all chunks, since the permissions may have been taken from several heaps.
			 */
			return Q(s4, usedChunks, v2)
		})
}

func (mw *MagicWandSupporterT) GetEvalHeap(s *State, v Verifier) Heap {
	if s.ExhaleExt() {
		/* s.reserveHeaps = [hUsed, hOps, sLhs, ...]
		 * After a proof script statement such as fold has been executed, hUsed is empty and
		 * hOps contains the chunks that were either transferred or newly produced by
		 * the statement. Evaluating an expression, e.g. predicate arguments of
		 * a subsequent fold, thus potentially requires chunks from hOps.
		 * Such an expression should also be able to rely on permissions gained from the lhs
		 * of the wand, i.e. chunks in sLhs.
		 * On the other hand, once the innermost assertion of the RHS of a wand is
		 * reached, permissions are transferred to hUsed, and expressions of the innermost
		 * assertion therefore potentially require chunks from hUsed.
		 * Since innermost assertions must be self-framing, combining hUsed, hOps and hLhs
		 * is sound.
		 */
		h := s.ReserveHeaps()
		return v.HeapSupporter().MergeReserveHeaps(h[0], h[1], h[2], s, v, v.Decider().DefaultAnalysisInfos())
	}
	return s.H()
}

func (mw *MagicWandSupporterT) GetExecutionHeap(s *State) Heap {
	if s.ExhaleExt() {
		return s.ReserveHeaps()[0]
	}
	return s.H()
}

func (mw *MagicWandSupporterT) MoveToReserveHeap(newState *State, v Verifier) *State {
	if newState.ExhaleExt() {
		/* newState.reserveHeaps = [hUsed, hOps, ...]
		 * During execution permissions are consumed or transferred from hOps and new
		 * ones are generated onto the state's heap. E.g. for a fold the body of a predicate
		 * is consumed from hOps and permissions for the predicate are added to the state's
		 * heap. After a statement is executed those permissions are transferred to hOps.
		 */
		analysisInfos := v.Decider().DefaultAnalysisInfos().WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("merge", silver.NoPosition), silver.InternalObj)
		emptyHeap := v.HeapSupporter().GetEmptyHeap(newState.Program(), v, true)
		merged := v.StateConsolidator(newState).Merge(newState.FunctionRecorder(), newState, newState.ReserveHeaps()[1], newState.H(), v, analysisInfos)
		fr, hOpsJoinUsed := merged.F1, merged.F2
		return newState.Copy(func(c *StateFields) {
			c.functionRecorder = fr
			c.h = emptyHeap
			c.reserveHeaps = rt.Prepend(emptyHeap, rt.Prepend(hOpsJoinUsed, rt.Drop(newState.ReserveHeaps(), 2)))
		})
	}
	return newState
}

func (mw *MagicWandSupporterT) GetOutEdges(s *State, b silver.SilverBlock) []silver.SilverEdge {
	if s.ExhaleExt() {
		return s.ReserveCfgs()[0].OutEdges(b)
	}
	return s.MethodCfg().OutEdges(b)
}
