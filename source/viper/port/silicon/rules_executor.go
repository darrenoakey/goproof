// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/rules/Executor.scala

package silicon

import (
	"fmt"
	"reflect"
	"strings"
	"sync"
	"sync/atomic"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ExecutionRules interface {
	SymbolicExecutionRules
	Is_ExecutionRules()
	// Exec is exec(s, cfg: SilverCfg, v)(Q).
	Exec(s *State,
		cfg *silver.SilverCfg,
		v Verifier,
		Q func(*State, Verifier) VerificationResult) VerificationResult
	// Exec2 is exec(s, stmt: ast.Stmt, v)(Q).
	Exec2(s *State, stmt silver.Stmt, v Verifier,
		Q func(*State, Verifier) VerificationResult) VerificationResult
	Execs(s *State, stmts []silver.Stmt, v Verifier,
		Q func(*State, Verifier) VerificationResult) VerificationResult
}

type ExecutorT struct {
	SymbolicExecutionRulesBase
 sourceExecutor *sourceExecutorModuleOwner
 sourceNativeExecutor bool
	pathIdGenerator atomic.Int32
	// pathCompleteMutex is the monitor of pathComplete (pathComplete.synchronized).
	pathCompleteMutex sync.Mutex
	pathComplete      *rt.MutSet[int]
}

var Executor = newExecutorT()

func newExecutorT() *ExecutorT {
	x := &ExecutorT{pathComplete: rt.NewMutSet[int]()}
	x.InitSelf(x)
	return x
}

var _ ExecutionRules = Executor

func (*ExecutorT) Is_ExecutionRules() {}

// executorWhen is Scala's Option.when(cond)(f).
func executorWhen[T any](cond bool, f func() T) rt.Option[T] {
	if cond {
		return rt.Some(f())
	}
	return rt.None[T]()
}

// executorBinding converts the result of decider.fresh(x: AbstractLocalVar) to the value type of a Store.
func executorBinding(f rt.Tuple2[*Var, rt.Option[*silver.LocalVarWithVersion]]) rt.Tuple2[Term, rt.Option[silver.Exp]] {
	return rt.T2[Term](f.F1, rt.UpOption[silver.Exp](f.F2))
}

// executorPvef is the constant function `_ => pve`.
func executorPvef(pve silver.PartialVerificationError) func(silver.Exp) silver.PartialVerificationError {
	return func(silver.Exp) silver.PartialVerificationError { return pve }
}

// executorSetMinus is `a -- b` on insertion-ordered sets.
func executorSetMinus(a, b *InsertionOrderedSet[*Var]) *InsertionOrderedSet[*Var] {
	for _, x := range b.Iterator() {
		a = a.Excl(x)
	}
	return a
}

func (x *ExecutorT) NextPathId() int { x.requireOrdinarySourceExecutor();
	return int(x.pathIdGenerator.Add(1))
}

func (x *ExecutorT) follow(s *State, edge silver.SilverEdge, v Verifier, joinPoint rt.Option[silver.SilverBlock], pathId int,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	if joinPoint.Contains(edge.Target()) {
		// Join point reached, stop following edges.
		s1 := x.HandleOutEdge(s, edge, v)
		return Q(s1, v)
	}

	switch ce := edge.(type) {
	case *silver.ConditionalEdge[silver.Stmt, silver.Exp]:
		condEdgeRecord := NewConditionalEdgeRecord(ce.Condition(), s, v.Decider().Pcs())
		sepIdentifier := v.SymbExLog().OpenScope(condEdgeRecord)
		s1 := x.HandleOutEdge(s, edge, v)
		analysisInfos := v.Decider().AnalysisHooks().EnterNode(v.Decider().DefaultAnalysisInfos(), ce.Condition().Info(), ce.Condition())
		return Evaluator.Eval(s1, ce.Condition(), silver.Errors.IfFailed(ce.Condition()), v, analysisInfos,
			func(s2 *State, tCond Term, condNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				/* Using branch(...) here ensures that the edge condition is recorded
				 * as a branch condition on the pathcondition stack.
				 */
				return Brancher.Branch(s2.Copy(func(c *StateFields) { c.parallelizeBranches = false }), tCond, rt.T2(ce.Condition(), condNew), v1, analysisInfos, false,
					func(s3 *State, v3 Verifier) VerificationResult {
						return x.Exec3(s3.Copy(func(c *StateFields) { c.parallelizeBranches = s2.ParallelizeBranches() }), ce.Target(), ce.Kind(), v3, joinPoint, pathId,
							func(s4 *State, v4 Verifier) VerificationResult {
								v4.SymbExLog().CloseScope(sepIdentifier)
								return Q(s4, v4)
							})
					},
					func(_ *State, v3 Verifier) VerificationResult {
						v3.SymbExLog().CloseScope(sepIdentifier)
						return NewSuccess()
					})
			})

	case *silver.UnconditionalEdge[silver.Stmt, silver.Exp]:
		s1 := x.HandleOutEdge(s, edge, v)
		return x.Exec3(s1, ce.Target(), ce.Kind(), v, joinPoint, pathId, Q)

	default:
		panic(rt.NewMatchError(edge))
	}
}

func (x *ExecutorT) HandleOutEdge(s *State, edge silver.SilverEdge, v Verifier) *State { x.requireOrdinarySourceExecutor();
	debugOn := x.DebugOn()
	if edge.Kind() == silver.Kind.Out() && !v.Decider().IsPathMarkedInfeasible() {
		analysisInfos := v.Decider().DefaultAnalysisInfos()
		s1 := s
		if debugOn {
			s1 = v.StartKeyHeap(s, "nil", StateMerge)
		}
		merged := v.StateConsolidator(s1).Merge(s1.FunctionRecorder(), s1, s1.H(), rt.Head(s1.InvariantContexts()), v, analysisInfos)
		fr1, h1 := merged.F1, merged.F2
		s2 := s1.Copy(func(c *StateFields) {
			c.functionRecorder = fr1
			c.h = h1
			c.invariantContexts = rt.Tail(s1.InvariantContexts())
		})
		if debugOn {
			return v.FinishKeyHeap(s2)
		}
		return s2
	}
	/* No need to do anything special. See also the handling of loop heads in exec below. */
	return s
}

// follows is executor.follows. The parameter pvef is marked @unused upstream.
func (x *ExecutorT) follows(s *State,
	edges []silver.SilverEdge,
	pvef func(silver.Exp) silver.PartialVerificationError,
	v Verifier,
	joinPoint rt.Option[silver.SilverBlock],
	pathId int,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	// If joining branches is enabled, find join point if it exists.
	jp := rt.None[silver.SilverBlock]()
	if s.MoreJoins().Id() >= JoinMode.All().Id() && len(edges) > 0 {
		jp = s.MethodCfg().JoinPoints().Get(edges[0].Source())
	}

	if len(edges) == 0 {
		return Q(s, v)
	}

	if len(edges) == 1 {
		return x.follow(s, edges[0], v, joinPoint, pathId, Q)
	}

	if len(edges) == 2 && jp.IsDefined() {
		edge1, edge2 := edges[0], edges[1]
		newJoinPoint := jp.Get()
		_, isCond1 := edge1.(*silver.ConditionalEdge[silver.Stmt, silver.Exp])
		_, isCond2 := edge2.(*silver.ConditionalEdge[silver.Stmt, silver.Exp])
		_, isStmtBlock1 := edge1.Source().(*silver.StatementBlock[silver.Stmt, silver.Exp])
		_, isStmtBlock2 := edge2.Source().(*silver.StatementBlock[silver.Stmt, silver.Exp])

		if (s.MoreJoins().Id() >= JoinMode.All().Id() &&
			// Can't directly match type because of type erasure ...
			isCond1 &&
			isCond2 &&
			// We only join branches that originate from if statements
			// this is the case if the source is a statement block,
			// as opposed to a loop head block.
			isStmtBlock1 &&
			isStmtBlock2) ||
			v.Decider().IsPathMarkedInfeasible() {

			isPathMarkedInfeasibleBefore := v.Decider().IsPathMarkedInfeasible()
			rt.Assert(rt.Equal(edge1.Source(), edge2.Source()), nil)

			cedge1 := edge1.(*silver.ConditionalEdge[silver.Stmt, silver.Exp])
			cedge2 := edge2.(*silver.ConditionalEdge[silver.Stmt, silver.Exp])

			// Here we assume that edge1.condition is the negation of edge2.condition.
			isNegation := false
			if not2, ok := cedge2.Condition().(*silver.Not); ok {
				isNegation = rt.Equal(cedge1.Condition(), not2.Exp())
			} else if not1, ok := cedge1.Condition().(*silver.Not); ok {
				isNegation = rt.Equal(not1.Exp(), cedge2.Condition())
			}
			rt.Assert(isNegation, nil)

			analysisInfos := v.Decider().AnalysisHooks().EnterNode(v.Decider().DefaultAnalysisInfos(), cedge1.Condition().Info(), cedge1.Condition())

			return Evaluator.Eval(s, cedge1.Condition(), pvef(cedge1.Condition()), v, analysisInfos,
				func(s1 *State, t0 Term, condNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					// The type arguments here are Null because there is no need to pass any join data.
					return Joiner.Join(s1, v1, analysisInfos, false,
						func(s2 *State, v2 Verifier, QB func(*State, any, Verifier) VerificationResult) VerificationResult {
							return Brancher.Branch(s2, t0, rt.T2(cedge1.Condition(), condNew), v2, analysisInfos, false,
								// Follow only until join point.
								func(s3 *State, v3 Verifier) VerificationResult {
									return x.follow(s3, edge1, v3, rt.Some(newJoinPoint), pathId,
										func(s *State, v Verifier) VerificationResult { return QB(s, nil, v) })
								},
								func(s3 *State, v3 Verifier) VerificationResult {
									return x.follow(s3, edge2, v3, rt.Some(newJoinPoint), x.NextPathId(),
										func(s *State, v Verifier) VerificationResult { return QB(s, nil, v) })
								})
						},
						func(entries []*JoinDataEntry[any]) (*State, any) {
							var s2 *State
							switch {
							case len(entries) == 1: // One branch is dead
								s2 = entries[0].S()
							case len(entries) == 2 && isPathMarkedInfeasibleBefore: // no need to merge since path is infeasible anyway
								s2 = entries[0].S()
							case len(entries) == 2: // Both branches are alive
								s2 = entries[0].PathConditionAwareMerge(entries[1], v1)
							default:
								panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected join data entries: %s", rt.Str(entries))))
							}
							return s2, nil
						},
						func(s4 *State, _ any, v4 Verifier) VerificationResult {
							if joinPoint.Contains(newJoinPoint) {
								return Q(s4, v4)
							}
							// Continue after merging at join point.
							return x.Exec3(s4, newJoinPoint, rt.Head(s4.MethodCfg().InEdges(newJoinPoint)).Kind(), v4, joinPoint, pathId, Q)
						})
				})
		}
	}

	if len(edges) == 2 {
		thenEdge, isCond1 := edges[0].(*silver.ConditionalEdge[silver.Stmt, silver.Exp])
		elseEdge, isCond2 := edges[1].(*silver.ConditionalEdge[silver.Stmt, silver.Exp])
		if isCond1 && isCond2 && VerifierObj.Config().ParallelizeBranches().Apply() &&
			rt.Equal(elseEdge.Condition(), silver.NewNot(thenEdge.Condition(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)) {

			condEdgeRecord := NewConditionalEdgeRecord(thenEdge.Condition(), s, v.Decider().Pcs())
			// The scope is never closed upstream either: its identifier is not used.
			_ = v.SymbExLog().OpenScope(condEdgeRecord)
			analysisInfos := v.Decider().AnalysisHooks().EnterNode(v.Decider().DefaultAnalysisInfos(), thenEdge.Condition().Info(), thenEdge.Condition())
			res := Evaluator.Eval(s, thenEdge.Condition(), silver.Errors.IfFailed(thenEdge.Condition()), v, analysisInfos,
				func(s2 *State, tCond Term, eCondNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
					return Brancher.Branch(s2, tCond, rt.T2(thenEdge.Condition(), eCondNew), v1, analysisInfos, false,
						func(s3 *State, v3 Verifier) VerificationResult {
							return x.follow(s3, thenEdge, v3, joinPoint, pathId, Q)
						},
						func(s3 *State, v3 Verifier) VerificationResult {
							return x.follow(s3, elseEdge, v3, joinPoint, x.NextPathId(), Q)
						})
				})
			return res
		}
	}

	uidBranchPoint := v.SymbExLog().InsertBranchPoint(len(edges), rt.None[Term](), rt.None[silver.Exp]())
	var res VerificationResult = NewSuccess()
	for edgeIndex, edge := range edges {
		branchPathId := pathId
		if edgeIndex != 0 {
			v.SymbExLog().SwitchToNextBranch(uidBranchPoint)
			branchPathId = x.NextPathId()
		}
		v.SymbExLog().MarkReachable(uidBranchPoint)
		res = res.Combine(func() VerificationResult {
			return x.follow(s, edge, v, joinPoint, branchPathId, Q)
		}, false)
	}
	v.SymbExLog().EndBranchPoint(uidBranchPoint)
	return res
}

// Exec is exec(s, graph: SilverCfg, v)(Q).
func (x *ExecutorT) Exec(s *State, graph *silver.SilverCfg, v Verifier,
	Q func(*State, Verifier) VerificationResult) VerificationResult { x.requireOrdinarySourceExecutor();

	return x.Exec3(s, graph.Entry(), silver.Kind.Normal(), v, rt.None[silver.SilverBlock](), x.NextPathId(), Q)
}

// executorPhaseData is the local type PhaseData = (State, RecordedPathConditions, Set[FunctionDecl], Seq[MacroDecl]).
type executorPhaseData = rt.Tuple4[*State, RecordedPathConditions, rt.Set[*FunctionDecl], []*MacroDecl]

// Exec3 is exec(s, block, incomingEdgeKind, v, joinPoint, pathId)(Q).
func (x *ExecutorT) Exec3(s *State, block silver.SilverBlock, incomingEdgeKind silver.KindValue, v Verifier, joinPoint rt.Option[silver.SilverBlock], pathId int,
	Q func(*State, Verifier) VerificationResult) VerificationResult { x.requireOrdinarySourceExecutor();

	blockLabel := rt.None[string]()
	methodName := rt.None[string]()
	sLocal := s
	if VerifierObj.Config().GenerateBlockMessages().Apply() && s.IsMethodVerification() && len(block.Elements()) > 0 {
		if head := block.Elements()[0]; head.IsLeft() {
			if label, ok := head.LeftGet().(*silver.Label); ok {
				blockLabel = rt.Some(label.Name())
				methodName = rt.Some(s.CurrentMember().Get().(*silver.Method).Name())
				sLocal = s.SetCurrentBlock(rt.T2(blockLabel.Get(), pathId))
				v.Reporter().Report(silver.NewBlockReachedMessage(methodName.Get(), blockLabel.Get(), pathId))
				func() {
					x.pathCompleteMutex.Lock()
					defer x.pathCompleteMutex.Unlock()
					if !x.pathComplete.Contains(pathId) {
						x.pathComplete.Add(pathId)
					}
				}()
			}
		}
	}

	var executed VerificationResult
	switch b := block.(type) {
	case *silver.StatementBlock[silver.Stmt, silver.Exp]:
		executed = x.Execs(sLocal, b.Stmts(), v,
			func(s1 *State, v1 Verifier) VerificationResult {
				return x.follows(s1, MagicWandSupporter.GetOutEdges(s1, block), silver.Errors.IfFailed, v1, joinPoint, pathId, Q)
			})

	case *silver.PreconditionBlock[silver.Stmt, silver.Exp], *silver.PostconditionBlock[silver.Stmt, silver.Exp]:
		/* It is expected that the CFG of a method *body* is executed, not that of
		 * the whole method (which includes pre-/postcondition blocks).
		 * See also the MethodSupporter.
		 */
		panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected block: %s", rt.Str(block))))

	case *silver.LoopHeadBlock[silver.Stmt, silver.Exp]:
		executed = x.execLoopHead(s, sLocal, b, incomingEdgeKind, v, joinPoint, pathId, Q)

	default:
		panic(rt.NewMatchError(block))
	}

	// Only send a path processed message from the last explored node of a path
	if VerifierObj.Config().GenerateBlockMessages().Apply() && blockLabel.IsDefined() {
		func() {
			x.pathCompleteMutex.Lock()
			defer x.pathCompleteMutex.Unlock()
			if x.pathComplete.Contains(pathId) {
				x.pathComplete.Remove(pathId)
				v.Reporter().Report(silver.NewPathProcessedMessage(methodName.Get(), pathId, reflect.TypeOf(executed).Elem().Name()))
			}
		}()
	}

	return executed
}

// execLoopHead is the case `block @ cfg.LoopHeadBlock(invs, stmts, _)` of exec(s, block, ...).
func (x *ExecutorT) execLoopHead(s *State, sLocal *State, block *silver.SilverLoopHeadBlock, incomingEdgeKind silver.KindValue, v Verifier, joinPoint rt.Option[silver.SilverBlock], pathId int,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	debugOn := x.DebugOn()
	invs, stmts := block.Invs(), block.Stmts()

	if incomingEdgeKind != silver.Kind.In() {
		/* We've reached a loop head block via an edge other than an in-edge: a normal edge or
		 * and out-edge. We consider this edge to be a back-edge and we break the cycle by
		 * attempting to re-establish the invariant.
		 */
		v.Decider().Prover().Comment(func() string { return "Loop head block: Re-establish invariant" })
		analysisInfosInv := v.Decider().DefaultAnalysisInfos()
		return Consumer.Consumes(sLocal, invs, false, silver.Errors.LoopInvariantNotPreserved, v, analysisInfosInv,
			func(*State, rt.Option[Term], Verifier) VerificationResult { return NewSuccess() })
	}

	/* We've reached a loop head block via an in-edge. Steps to perform:
	 *   - Check loop invariant for self-framingness
	 *   - Check that the loop guard is framed by the invariant
	 *   - Exhale invariant of the target block
	 *   - Push leftover state onto invariant context stack
	 *   - Create state in which to execute the loop body by producing the
	 *     invariant into an empty heap
	 *   - Execute the statements in the loop head block
	 *   - Follow the outgoing edges
	 */

	/* Havoc local variables that are assigned to in the loop body */
	wvs := sLocal.MethodCfg().WrittenVars(block)
	/* TODO: BUG: Variables declared by LetWand show up in this list, but shouldn't! */

	bodyValues := sLocal.G().Values()
	for _, wv := range wvs {
		xNew := v.Decider().Fresh4(wv)
		bodyValues = bodyValues.Updated(wv, executorBinding(xNew))
	}
	gBody := StoreObj.Apply6(bodyValues)
	sBody := sLocal.Copy(func(c *StateFields) {
		c.g = gBody
		c.h = v.HeapSupporter().GetEmptyHeap(s.Program(), v, true)
	})

	analysisInfosInv := v.Decider().DefaultAnalysisInfos()
	analysisInfosLoopInternal := v.Decider().DefaultAnalysisInfos().WithInfo2(
		silver.NewStringDependencyAnalysisSourceInfo(fmt.Sprintf("Loop %d\"", block.Id()), silver.NoPosition), silver.InternalObj)

	edges := sLocal.MethodCfg().OutEdges(block)
	outEdges, otherEdges := rt.Partition(edges, func(e silver.SilverEdge) bool { return e.Kind() == silver.Kind.Out() })
	sortedEdges := rt.Concat(otherEdges, outEdges)
	edgeConditions := rt.Distinct(rt.Collect(sortedEdges, func(e silver.SilverEdge) (silver.Exp, bool) {
		if ce, ok := e.(*silver.ConditionalEdge[silver.Stmt, silver.Exp]); ok {
			return ce.Condition(), true
		}
		return nil, false
	}))

	var phase1data []executorPhaseData

	return ExecutionFlowController.Locally(sBody, v, func(s0 *State, v0 Verifier) VerificationResult {
		v0.Decider().Prover().Comment(func() string { return "Loop head block: Check well-definedness of invariant" })
		mark := v0.Decider().SetPathConditionMark()
		s0a := s0
		if debugOn {
			s0a = v.StartKeyHeap(s0, "nil", InhaleInv)
		}
		return Producer.Produces(s0a, UtilsPkg.FreshSnap, invs, silver.Errors.ContractNotWellformed, v0, analysisInfosInv,
			func(s1 *State, v1 Verifier) VerificationResult {
				s1a := s1
				if debugOn {
					s1a = v1.FinishKeyHeap(s1)
				}
				phase1data = rt.Append(phase1data, rt.T4(s1a,
					v1.Decider().Pcs().After(mark),
					v1.Decider().FreshFunctions(), /* [BRANCH-PARALLELISATION] */
					v1.Decider().FreshMacros() /* [BRANCH-PARALLELISATION] */))
				return NewSuccess()
			})
	}).Combine(func() VerificationResult {
		return ExecutionFlowController.Locally(sLocal, v, func(s0 *State, v0 Verifier) VerificationResult {
			v0.Decider().Prover().Comment(func() string { return "Loop head block: Establish invariant" })
			s0a := s0
			if debugOn {
				s0a = v0.StartKeyHeap(s0, v0.GetDebugHeapLabel(s0, rt.None[Heap]()).GetOrElse(func() string { return "missingHeap" }), ExhaleInv)
			}
			return Consumer.Consumes(s0a, invs, false, silver.Errors.LoopInvariantNotEstablished, v0, analysisInfosInv,
				func(sLeftover *State, _ rt.Option[Term], v1 Verifier) VerificationResult {
					sLeftover2 := sLeftover
					if debugOn {
						sLeftover2 = v1.FinishKeyHeap(sLeftover)
					}
					exhaleHeapRecord := executorWhen(debugOn, func() rt.Tuple2[string, *HeapRecord] {
						label := v1.GetDebugHeapLabel(sLeftover2, rt.None[Heap]()).Get()
						return rt.T2(label, sLeftover2.DebugOldHeaps().Apply(label))
					})

					v1.Decider().Prover().Comment(func() string { return "Loop head block: Execute statements of loop head block (in invariant state)" })
					var result VerificationResult = NewSuccess()
					for _, phase := range phase1data {
						if !result.ContinueVerification() {
							continue
						}
						s1, pcs, ff1, fm1 := phase.F1, phase.F2, phase.F3, phase.F4 /* [BRANCH-PARALLELISATION] ff1, m1 */
						s1a := s1.Copy(func(c *StateFields) {
							c.invariantContexts = rt.Prepend(sLeftover2.H(), s1.InvariantContexts())
						})
						s1b := s1a
						if debugOn {
							s1b = v1.MergeHeapRecord(s1a, exhaleHeapRecord.Get())
						}
						result = result.Combine(func() VerificationResult {
							return ExecutionFlowController.Locally(s1b, v1, func(s2 *State, v2 Verifier) VerificationResult {
								v2.Decider().DeclareAndRecordAsFreshFunctions(ff1.Diff(v2.Decider().FreshFunctions())) /* [BRANCH-PARALLELISATION] */
								v2.Decider().DeclareAndRecordAsFreshMacros(rt.FilterNot(fm1, func(m *MacroDecl) bool {
									return rt.Contains(v2.Decider().FreshMacros(), m)
								})) /* [BRANCH-PARALLELISATION] */
								v2.Decider().Pcs().MarkPathInfeasible(v2.Decider().Pcs().IsPathMarkedInfeasible() || pcs.IsPathMarkedInfeasible())
								if v2.Decider().Pcs().InfeasibilityNodeId().IsEmpty() {
									v2.Decider().Pcs().SetCurrentInfeasibilityNode(pcs.InfeasibilityNodeId())
								}
								v2.Decider().Assume4(
									rt.Map1(pcs.AssumptionsWithNodeIds(), func(p rt.Tuple2[Term, rt.Option[int]]) Term {
										return v.Decider().AnalysisHooks().WithLabel(p.F1, p.F2)
									}),
									executorWhen(debugOn, func() DebugExp {
										return DebugExpObj.CreateInstance3("Loop invariant", pcs.AssumptionExps())
									}), false, analysisInfosLoopInternal)
								v2.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterInhale())
								if InfeasiblePath.SkipInfeasiblePaths() && v2.Decider().CheckSmoke(analysisInfosLoopInternal, false) {
									return NewSuccess()
								}
								return x.Execs(s2, stmts, v2, func(s3 *State, v3 Verifier) VerificationResult {
									v1.Decider().Prover().Comment(func() string { return "Loop head block: Check well-definedness of edge conditions" })
									var edgeCondWelldefinedness VerificationResult = NewSuccess()
									for _, eCond := range edgeConditions {
										if !edgeCondWelldefinedness.ContinueVerification() {
											continue
										}
										edgeCondWelldefinedness = edgeCondWelldefinedness.Combine(func() VerificationResult {
											return ExecutionFlowController.Locally(s3, v3, func(s4 *State, v4 Verifier) VerificationResult {
												return Evaluator.Eval(s4, eCond, silver.Errors.WhileFailed(eCond), v4, v4.Decider().DefaultAnalysisInfos(),
													func(*State, Term, rt.Option[silver.Exp], Verifier) VerificationResult { return NewSuccess() })
											})
										}, false)
									}
									v3.Decider().Prover().Comment(func() string { return "Loop head block: Follow loop-internal edges" })
									return edgeCondWelldefinedness.Combine(func() VerificationResult {
										return x.follows(s3, sortedEdges, silver.Errors.WhileFailed, v3, joinPoint, pathId, Q)
									}, false)
								})
							})
						}, false)
					}
					return result
				})
		})
	}, false)
}

func (x *ExecutorT) Execs(s *State, stmts []silver.Stmt, v Verifier,
	Q func(*State, Verifier) VerificationResult) VerificationResult { x.requireOrdinarySourceExecutor();

	if len(stmts) > 0 {
		return x.Exec2(s, stmts[0], v, func(s1 *State, v1 Verifier) VerificationResult {
			return x.Execs(s1, stmts[1:], v1, Q)
		})
	}
	return Q(s, v)
}

// Exec2 is exec(s, stmt: ast.Stmt, v)(Q).
func (x *ExecutorT) Exec2(s *State, stmt silver.Stmt, v Verifier,
	Q func(*State, Verifier) VerificationResult) VerificationResult { x.requireOrdinarySourceExecutor();

	sepIdentifier := v.SymbExLog().OpenScope(NewExecuteRecord(stmt, s, v.Decider().Pcs()))
	analysisInfos := v.Decider().AnalysisHooks().EnterNode(v.Decider().DefaultAnalysisInfos(), stmt.Info(), stmt)
	return x.Exec2_(s, stmt, v, analysisInfos, func(s1 *State, v1 Verifier) VerificationResult {
		v1.SymbExLog().CloseScope(sepIdentifier)
		return Q(s1, v1)
	})
}

/**
 * @return the values to bind a called method's formal arguments to. With the dependency analysis, the call is encoded
 *         as a sequence of assignments to fresh variables (one for each argument) and a call using these variables
 *         as arguments, such that the dependencies of the arguments can be tracked.
 */
func (x *ExecutorT) callArgumentBindings(tArgs []Term, eArgsWithDAInfo []silver.Exp, eArgsNew rt.Option[[]silver.Exp],
	analysisInfos AnalysisInfos, v Verifier) []rt.Tuple2[Term, rt.Option[silver.Exp]] {

	if VerifierObj.Config().IsDependencyAnalysisEnabled() {
		return rt.Map1(rt.Zip(tArgs, eArgsWithDAInfo), func(p rt.Tuple2[Term, silver.Exp]) rt.Tuple2[Term, rt.Option[silver.Exp]] {
			tArg, eArg := p.F1, p.F2
			argNew := v.Decider().Fresh3(tArg.Sort(), rt.None[silver.PType]())
			v.Decider().Assume2(EqualsObj.Apply(argNew, tArg), rt.None[DebugExp](),
				analysisInfos.WithMergeInfo(silver.NewSimpleDependencyAnalysisMerge(silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(eArg))))
			return rt.T2[Term](argNew, rt.None[silver.Exp]())
		})
	}
	if x.DebugOn() {
		return rt.Zip(tArgs, rt.Map1(eArgsNew.Get(), rt.Some[silver.Exp]))
	}
	return rt.Map1(tArgs, func(tArg Term) rt.Tuple2[Term, rt.Option[silver.Exp]] {
		return rt.T2(tArg, rt.None[silver.Exp]())
	})
}

// Exec2_ is exec2(state, stmt, v, analysisInfos)(continuation).
func (x *ExecutorT) Exec2_(state *State, stmt silver.Stmt, v Verifier, analysisInfos AnalysisInfos,
	continuation func(*State, Verifier) VerificationResult) VerificationResult { x.requireOrdinarySourceExecutor();

	debugOn := x.DebugOn()
	s := state.Copy(func(c *StateFields) { c.h = MagicWandSupporter.GetExecutionHeap(state) })
	Q := func(s *State, v Verifier) VerificationResult {
		return continuation(MagicWandSupporter.MoveToReserveHeap(s, v), v)
	}
	oldLabel := v.GetDebugHeapLabel(s, rt.None[Heap]()).GetOrElse(func() string { return "missingHeap" })
	oldPCS := v.Decider().Pcs().Duplicate()

	// start is `if (debugOn) v.startKeyHeap(s, label, ExecStmt(stmt)) else s`.
	start := func(v Verifier, s *State) *State {
		if debugOn {
			return v.StartKeyHeap(s, oldLabel, NewExecStmt(stmt))
		}
		return s
	}
	// finish is `if (debugOn) v.finishKeyHeap(s) else s`.
	finish := func(v Verifier, s *State) *State {
		if debugOn {
			return v.FinishKeyHeap(s)
		}
		return s
	}
	// conjunctInfos is needed to ensure that each top-level conjunct gets a dedicated assertion node.
	conjunctInfos := func(a silver.Exp) AnalysisInfos {
		if len(a.TopLevelConjuncts()) > 1 {
			return analysisInfos.WithoutSourceInfos()
		}
		return analysisInfos
	}

	/* For debugging-purposes only */
	if _, isSeqn := stmt.(*silver.Seqn); !isSeqn {
		v.Logger().Debug(fmt.Sprintf("\nEXECUTE %s: %s", SourceLineColumn(stmt), rt.Str(stmt)))
		v.Logger().Debug(v.StateFormatter().Format(s, v.Decider().Pcs()))
		if len(s.ReserveHeaps()) > 0 {
			v.Logger().Debug("hR = " + rt.MkString(rt.Map1(s.ReserveHeaps(), v.StateFormatter().Format3), "", ",\n     ", ""))
		}
		v.Decider().Prover().Comment(func() string { return "[exec]" })
		v.Decider().Prover().Comment(func() string { return rt.Str(stmt) })
	}

	switch st := stmt.(type) {
	case *silver.Seqn:
		return x.Execs(s, st.Ss(), v, Q)

	case *silver.Label:
		name := st.Name()
		s1 := s.Copy(func(c *StateFields) {
			c.oldHeaps = s.OldHeaps().Updated(name, MagicWandSupporter.GetEvalHeap(s, v))
		})
		s2 := s1
		if debugOn {
			s2 = v.RecordHeap2(s1, name, oldLabel, CreateLabel, oldPCS)
		}
		return Q(s2, v)

	case *silver.LocalVarDeclStmt:
		lv := st.Decl().LocalVar()
		fresh := v.Decider().Fresh4(lv)
		return Q(s.Copy(func(c *StateFields) {
			c.g = s.G().Plus(rt.T2[silver.AbstractLocalVar](lv, executorBinding(fresh)))
		}), v)

	case *silver.LocalVarAssign:
		lv, rhs := st.Lhs().(*silver.LocalVar), st.Rhs()
		s0 := start(v, s)
		return Evaluator.Eval(s0, rhs, silver.Errors.AssignmentFailed(st), v, analysisInfos,
			func(s1 *State, tRhs Term, rhsNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				t, e := x.ssaifyRhs(tRhs, rhs, rhsNew, lv.Name(), lv.Typ(), v, s1, analysisInfos)
				s1a := finish(v, s1)
				return Q(s1a.Copy(func(c *StateFields) {
					c.g = s1a.G().Plus(rt.T2[silver.AbstractLocalVar](lv, rt.T2(t, e)))
				}), v1)
			})

	/* TODO: Encode assignments e1.f := e2 as
	 *         exhale acc(e1.f)
	 *         inhale acc(e1.f) && e1.f == e2
	 *       and benchmark possible performance effects.
	 */

	case *silver.FieldAssign:
		fa := st.Lhs().(*silver.FieldAccess)
		eRcvr, field, rhs := fa.Rcv(), fa.Field(), st.Rhs()
		rt.Assert(!s.ExhaleExt(), nil)
		pve := silver.Errors.AssignmentFailed(st)
		return Evaluator.Eval(s, eRcvr, pve, v, analysisInfos,
			func(s1 *State, tRcvr Term, eRcvrNew rt.Option[silver.Exp], v1 Verifier) VerificationResult {
				s1a := start(v1, s1)
				return Evaluator.Eval(s1a, rhs, pve, v1, analysisInfos,
					func(s2 *State, tRhs Term, eRhsNew rt.Option[silver.Exp], v2 Verifier) VerificationResult {
						tSnap, _ := x.ssaifyRhs(tRhs, rhs, eRhsNew, field.Name(), field.Typ(), v2, s2, analysisInfos)
						return v2.HeapSupporter().ExecFieldAssign(s2, st, tRcvr, eRcvrNew, tSnap, eRhsNew, pve, v2, analysisInfos,
							func(s3 *State, v3 Verifier) VerificationResult {
								s3a := finish(v3, s3)
								return Q(s3a, v3)
							})
					})
			})

	case *silver.NewStmt:
		lv, fields := st.Lhs(), st.Fields()
		rcvrBinding := executorBinding(v.Decider().Fresh4(lv))
		tRcvr, eRcvrNew := rcvrBinding.F1, rcvrBinding.F2
		neNull := func(e silver.Exp) silver.Exp {
			return silver.NewNeCmp(e, silver.NewNullLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		}
		debugExp := executorWhen(debugOn, func() silver.Exp { return neNull(lv) })
		debugExpSubst := executorWhen(debugOn, func() silver.Exp { return neNull(eRcvrNew.Get()) })

		v.Decider().Assume(NotObj.Apply(EqualsObj.Apply(tRcvr, NullObj)), debugExp, debugExpSubst, analysisInfos)

		eRcvr := executorWhen(debugOn, func() []silver.Exp { return []silver.Exp{lv} })
		p := FullPerm
		pExp := executorWhen(debugOn, func() silver.Exp { return silver.NewFullPerm(st.Pos(), st.Info(), st.ErrT()) })

		var addFieldPerms func(s *State, flds []*silver.Field, v Verifier, QB func(*State, Verifier) VerificationResult) VerificationResult
		addFieldPerms = func(s *State, flds []*silver.Field, v Verifier, QB func(*State, Verifier) VerificationResult) VerificationResult {
			if len(flds) == 0 {
				return QB(s, v)
			}
			fld := flds[0]
			snap := v.Decider().Fresh(fld.Name(), v.SymbolConverter().ToSort(fld.Typ()), executorWhen(debugOn, func() silver.PType { return Ast.ExtractPTypeFromExp(lv) }))
			return v.HeapSupporter().ProduceSingle(s, fld, []Term{tRcvr}, eRcvr, snap, rt.None[silver.Exp](), p, pExp, silver.NullPartialVerificationError, false,
				v, analysisInfos, func(s1 *State, v1 Verifier) VerificationResult {
					return addFieldPerms(s1, flds[1:], v1, QB)
				})
		}
		ts := UtilsPkgObj.ComputeReferenceDisjointnesses(s, tRcvr)
		esNew := eRcvrNew.Map(func(rcvr silver.Exp) silver.Exp {
			return Ast.BigAnd(UtilsPkgObj.ComputeReferenceDisjointnessesExp(s, rcvr))
		})
		return addFieldPerms(s, fields, v, func(s1 *State, v1 Verifier) VerificationResult {
			s1a := s1.Copy(func(c *StateFields) {
				c.g = s1.G().Plus(rt.T2[silver.AbstractLocalVar](lv, rt.T2(tRcvr, eRcvrNew)))
			})
			s1b := s1a
			if debugOn {
				s1b = v1.RecordHeap(s1a, oldLabel, NewExecStmt(st), oldPCS)
			}
			v1.Decider().Assume4(ts, executorWhen(debugOn, func() DebugExp {
				return DebugExpObj.CreateInstance2(rt.Some("Reference Disjointness"), esNew, esNew, InsertionOrderedSetObj_Empty[DebugExp]())
			}), false, analysisInfos)
			return Q(s1b, v1)
		})

	case *silver.Inhale:
		a := st.Exp()
		_, isFalseLit := a.(*silver.FalseLit)
		if isFalseLit && InfeasiblePath.SkipInfeasiblePaths() {
			/* We're done */
			return NewSuccess()
		}
		if _, isTrueLit := a.(*silver.TrueLit); isTrueLit {
			return Q(s, v)
		}
		s0 := start(v, s)
		return Producer.Produce(s0, UtilsPkg.FreshSnap, a, silver.Errors.InhaleFailed(st), v, analysisInfos,
			func(s1 *State, v1 Verifier) VerificationResult {
				v1.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterInhale())
				if isFalseLit {
					v1.Decider().CheckSmoke(analysisInfos, false)
				}
				s1a := finish(v, s1)
				return Q(s1a, v1)
			})

	case *silver.Exhale:
		a := st.Exp()
		pve := silver.Errors.ExhaleFailed(st)
		s0 := start(v, s)
		// needed to ensure that each top-level conjunct gets a dedicated assertion node
		analysisInfos1 := conjunctInfos(a)
		return Consumer.Consume(s0, a, false, pve, v, analysisInfos1,
			func(s1 *State, _ rt.Option[Term], v1 Verifier) VerificationResult {
				s1a := finish(v1, s1)
				return Q(s1a, v1)
			})

	case *silver.Assert:
		if a, ok := st.Exp().(*silver.FalseLit); ok && !s.IsInPackage() {
			/* "assert false" triggers a smoke check. If successful, we backtrack. */
			return ExecutionFlowController.TryOrFail0(s.Copy(func(c *StateFields) { c.h = MagicWandSupporter.GetEvalHeap(s, v) }), v,
				func(s1 *State, v1 Verifier, QS func(*State, Verifier) VerificationResult) VerificationResult {
					if v1.Decider().CheckSmoke(analysisInfos, true) {
						return QS(s1.Copy(func(c *StateFields) { c.h = s.H() }), v1)
					}
					failure := x.CreateFailure6(silver.Errors.AssertFailed(st).DueTo(silver.NewAssertionFalse(a)), v1, s1, FalseObj, true,
						executorWhen(debugOn, func() silver.Exp { return a }))
					x.RecordFailedFalseAssertion(s1, v1, analysisInfos)
					if s1.RetryLevel() == 0 && v1.ReportFurtherErrors() {
						return failure.Combine(func() VerificationResult { return QS(s1, v1) }, false)
					}
					return failure
				},
				func(s2 *State, v2 Verifier) VerificationResult {
					return InfeasiblePath.ContinueIfExplorationEnabled2(func() VerificationResult { return NewSuccess() }, func() VerificationResult { return Q(s2, v2) })
				})
		}

		a := st.Exp()

		if VerifierObj.Config().DisableSubsumption().Apply() {
			// needed to ensure that each top-level conjunct gets a dedicated assertion node
			analysisInfos1 := conjunctInfos(a)
			r := Consumer.Consume(s, a, false, silver.Errors.AssertFailed(st), v, analysisInfos1,
				func(*State, rt.Option[Term], Verifier) VerificationResult { return NewSuccess() })

			return r.Combine(func() VerificationResult { return Q(s, v) }, false)
		}

		pve := silver.Errors.AssertFailed(st)
		s0 := start(v, s)

		// needed to ensure that each top-level conjunct gets a dedicated assertion node
		analysisInfos1 := conjunctInfos(a)

		if s.ExhaleExt() {
			v.HeapSupporter().CheckEmptyExhaleExtState(s)

			/* When exhaleExt is set magicWandSupporter.transfer is used to transfer permissions to
			 * hUsed (reserveHeaps.head) instead of consuming them. hUsed is later discarded and replaced
			 * by s.h. By copying hUsed to s.h the contained permissions remain available inside the wand.
			 */
			return Consumer.Consume(s0, a, false, pve, v, analysisInfos1,
				func(s1 *State, _ rt.Option[Term], v1 Verifier) VerificationResult {
					s1a := s1.Copy(func(c *StateFields) { c.h = rt.Head(s1.ReserveHeaps()) })
					s1b := finish(v1, s1a)
					return Q(s1b, v1)
				})
		}
		return Consumer.Consume(s0, a, false, pve, v, analysisInfos1,
			func(s1 *State, _ rt.Option[Term], v1 Verifier) VerificationResult {
				s1a := s1.Copy(func(c *StateFields) {
					c.h = s.H()
					c.reserveHeaps = s.ReserveHeaps()
				})
				s1b := finish(v1, s1a)
				return Q(s1b, v1)
			})

	case *silver.MethodCall:
		methodName := st.MethodName()

		// Calling hack407_R() results in Silicon efficiently havocking all instances of resource R.
		// See also Silicon issue #407.
		if !VerifierObj.Config().DisableHavocHack407().Apply() && strings.HasPrefix(methodName, hack407_method_name_prefix) {
			return x.execHavocHack407(s, methodName, v, analysisInfos, Q)
		}

		// Calling hack510() triggers a state consolidation.
		// See also Silicon issue #510.
		if methodName == hack510_method_name {
			s1 := v.StateConsolidator(s).Consolidate(s, v)
			return Q(s1, v)
		}

		return x.execMethodCall(s, st, v, analysisInfos, start, finish, Q)

	case *silver.Fold:
		pap := st.Acc()
		predAcc := pap.Loc().(*silver.PredicateAccess)
		eArgs := predAcc.Args()
		rt.Assert(s.ConstrainableARPs().IsEmpty(), nil)
		v.Decider().StartDebugSubExp()
		ePerm := pap.Perm()
		pve := silver.Errors.FoldFailed(st)
		s0 := start(v, s)
		return Evaluator.Evals(s0, eArgs, executorPvef(pve), v, analysisInfos,
			func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				return Evaluator.Eval(s1, ePerm, pve, v1, analysisInfos,
					func(s2 *State, tPerm Term, ePermNew rt.Option[silver.Exp], v2 Verifier) VerificationResult {
						ePermToCheck := ePerm
						if debugOn {
							ePermToCheck = ePermNew.Get()
						}
						return PermissionSupporter.AssertPositive(s2, tPerm, ePermToCheck, pve, v2, analysisInfos,
							func(s3 *State, v3 Verifier) VerificationResult {
								wildcards := executorSetMinus(s3.ConstrainableARPs(), s1.ConstrainableARPs())
								return PredicateSupporter.Fold(s3, predAcc, tArgs, eArgsNew, tPerm, ePermNew, wildcards, pve, v3, analysisInfos,
									func(s4 *State, v4 Verifier) VerificationResult {
										v4.Decider().FinishDebugSubExp(fmt.Sprintf("folded %s", rt.Str(predAcc)))
										s4a := finish(v4, s4)
										return Q(s4a, v4)
									})
							})
					})
			})

	case *silver.Unfold:
		pap := st.Acc()
		pa := pap.Loc().(*silver.PredicateAccess)
		eArgs, predicateName := pa.Args(), pa.PredicateName()
		rt.Assert(s.ConstrainableARPs().IsEmpty(), nil)
		v.Decider().StartDebugSubExp()
		ePerm := pap.Perm()
		predicate := s.Program().FindPredicate(predicateName)
		pve := silver.Errors.UnfoldFailed(st)
		s0 := start(v, s)
		return Evaluator.Evals(s0, eArgs, executorPvef(pve), v, analysisInfos,
			func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
				return Evaluator.Eval(s1, ePerm, pve, v1, analysisInfos,
					func(s2 *State, tPerm Term, ePermNew rt.Option[silver.Exp], v2 Verifier) VerificationResult {
						s2a := v2.HeapSupporter().TriggerResourceIfNeeded(s2, pa, tArgs, eArgsNew, v2, analysisInfos)

						ePermToCheck := ePerm
						if debugOn {
							ePermToCheck = ePermNew.Get()
						}
						return PermissionSupporter.AssertPositive(s2a, tPerm, ePermToCheck, pve, v2, analysisInfos,
							func(s3 *State, v3 Verifier) VerificationResult {
								wildcards := executorSetMinus(s3.ConstrainableARPs(), s1.ConstrainableARPs())
								return PredicateSupporter.Unfold(s3, predicate, tArgs, eArgsNew, tPerm, ePermNew, wildcards, pve, v3, pa, analysisInfos,
									func(s4 *State, v4 Verifier) VerificationResult {
										v2.Decider().FinishDebugSubExp(fmt.Sprintf("unfolded %s", rt.Str(pa)))
										s4a := finish(v4, s4)
										return Q(s4a, v4)
									})
							})
					})
			})

	case *silver.Package:
		wand, proofScript := st.Wand(), st.ProofScript()
		pve := silver.Errors.PackageFailed(st)
		// The result (s0) is not used upstream either; packageWand starts from s.
		_ = start(v, s)
		return MagicWandSupporter.PackageWand(s.Copy(func(c *StateFields) { c.isInPackage = true }), wand, proofScript, pve, v, analysisInfos,
			func(s1 *State, chWand Chunk, v1 Verifier) VerificationResult {
				hOps := v1.HeapSupporter().AddWandChunk(rt.Head(s1.ReserveHeaps()), chWand, s1, v1)
				rt.Assert(s.ExhaleExt() || len(s1.ReserveHeaps()) == 1, nil)
				var s2 *State
				if s.ExhaleExt() {
					s2 = s1.Copy(func(c *StateFields) {
						c.h = v1.HeapSupporter().GetEmptyHeap(s1.Program(), v1, true)
						c.exhaleExt = true
						/* It is assumed, that s.reserveHeaps.head (hUsed) is not used or changed
						 * by the packageWand method. hUsed is normally used during transferring
						 * consume to store permissions that have already been consumed. The
						 * permissions on this heap should be discarded after a statement finishes
						 * execution. hUsed should therefore be empty unless the package statement
						 * was triggered by heuristics during a consume operation.
						 */
						c.reserveHeaps = rt.Prepend(rt.Head(s.ReserveHeaps()), rt.Prepend(hOps, rt.Tail(s1.ReserveHeaps())))
					})
				} else {
					/* c1.reserveHeap is expected to be [σ.h'], i.e. the remainder of σ.h */
					s2 = s1.Copy(func(c *StateFields) {
						c.h = hOps
						c.exhaleExt = false
						c.reserveHeaps = nil
					})
				}
				rt.Assert(len(s2.ReserveHeaps()) == len(s.ReserveHeaps()), nil)

				s3 := v1.HeapSupporter().TriggerWandIfNeeded(s2, wand, chWand, v1, analysisInfos)

				s4 := finish(v1, s3)
				return continuation(s4.Copy(func(c *StateFields) { c.isInPackage = s.IsInPackage() }), v1)
			})

	case *silver.Apply:
		pve := silver.Errors.ApplyFailed(st)
		s0 := start(v, s)
		return MagicWandSupporter.ApplyWand(s0, st.Exp(), pve, v, analysisInfos,
			func(s1 *State, v1 Verifier) VerificationResult {
				s1a := finish(v1, s1)
				return Q(s1a, v1)
			})

	case *silver.Quasihavoc:
		return HavocSupporter.ExecHavoc(st, v, s, analysisInfos, Q)

	case *silver.Quasihavocall:
		return HavocSupporter.ExecHavocall(st, v, s, analysisInfos, Q)

	case *TryBlock:
		bodySucceeded := false
		bodyResult := x.Exec2(s, st.Body(), v, func(s1 *State, v2 Verifier) VerificationResult {
			bodySucceeded = true
			return Q(s1, v2)
		})
		if bodySucceeded {
			return bodyResult
		}
		return Q(s, v)

	/* These cases should not occur when working with the CFG-representation of the program. */
	/* ast.Label and ast.Seqn are listed here upstream too, but are already handled above. */
	case *silver.Goto, *silver.If, *silver.Assume, silver.ExtensionStmt, *silver.While:
		panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected statement (%s): %s", rt.JavaClassName("viper.silver.ast", stmt), rt.Str(stmt))))

	default:
		panic(rt.NewMatchError(stmt))
	}
}

// execHavocHack407 is the first ast.MethodCall case of exec2 (see hack407_method_name_prefix).
func (x *ExecutorT) execHavocHack407(s *State, methodName string, v Verifier, analysisInfos AnalysisInfos,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	resourceName := strings.TrimPrefix(methodName, hack407_method_name_prefix)
	member := rt.CollectFirst(s.Program().Iterator(), func(n silver.Node) (silver.Location, bool) {
		switch m := n.(type) {
		case *silver.Field:
			if m.Name() == resourceName {
				return m, true
			}
		case *silver.Predicate:
			if m.Name() == resourceName {
				return m, true
			}
		}
		return nil, false
	}).GetOrElse(func() silver.Location {
		panic(rt.NewRuntimeException(fmt.Sprintf("Found %s, but no matching field or predicate %s", methodName, resourceName)))
	})
	hasMemberName := func(id ChunkIdentifer) bool {
		return id.(*BasicChunkIdentifier).Name() == member.Name()
	}
	h1 := HeapObj.Apply2(rt.Map1(s.H().Values(), func(ch Chunk) Chunk {
		switch c := ch.(type) {
		case *BasicChunk:
			if hasMemberName(c.Id()) {
				return v.ChunkFactory().WithSnap(c, UtilsPkg.FreshSnap(c.Snap().Sort(), v), rt.None[silver.Exp](), analysisInfos.ForChunk())
			}
		case *QuantifiedFieldChunk:
			if hasMemberName(c.Id()) {
				return v.ChunkFactory().WithSnapshotMap(c, UtilsPkg.FreshSnap(c.Fvf().Sort(), v), analysisInfos.ForChunk())
			}
		case *QuantifiedPredicateChunk:
			if hasMemberName(c.Id()) {
				return v.ChunkFactory().WithSnapshotMap(c, UtilsPkg.FreshSnap(c.Psf().Sort(), v), analysisInfos.ForChunk())
			}
		}
		return ch
	}))
	return Q(s.Copy(func(c *StateFields) { c.h = h1 }), v)
}

// execMethodCall is the general ast.MethodCall case of exec2.
func (x *ExecutorT) execMethodCall(s *State, call *silver.MethodCall, v Verifier, analysisInfos AnalysisInfos,
	start func(Verifier, *State) *State, finish func(Verifier, *State) *State,
	Q func(*State, Verifier) VerificationResult) VerificationResult {

	eArgs, lhs := call.Args(), call.Targets()
	meth := s.Program().FindMethod(call.MethodName())
	fargs := rt.Map1(meth.FormalArgs(), func(a silver.AnyLocalVarDecl) *silver.LocalVar {
		return a.(*silver.LocalVarDecl).LocalVar()
	})
	formalsToActuals := rt.MapOf(rt.Map1(rt.Zip(fargs, eArgs), func(p rt.Tuple2[*silver.LocalVar, silver.Exp]) rt.Tuple2[*silver.LocalVar, silver.Node] {
		return rt.T2[*silver.LocalVar, silver.Node](p.F1, p.F2)
	})...)
	reasonTransformer := func(n silver.ErrorNode) silver.ErrorNode {
		return silver.Node_Replace2(silver.Node(n), formalsToActuals).(silver.ErrorNode)
	}
	pveCall := silver.Errors.CallFailed(call)
	pveCallTransformed := pveCall.WithReasonNodeTransformed(reasonTransformer)

	// make sure method calls are represented as a node, even if there are no postconditions
	v.Decider().AnalysisHooks().RecordAssumption(TrueObj, analysisInfos, rt.None[string]())

	mcLog := NewMethodCallRecord(call, s, v.Decider().Pcs())
	sepIdentifier := v.SymbExLog().OpenScope(mcLog)
	paramLog := NewCommentRecord(rt.Some("Parameters"), s, v.Decider().Pcs())
	paramId := v.SymbExLog().OpenScope(paramLog)
	s0 := start(v, s)

	// withExpMergeInfo is the shared shape of presWithDAInfo and postsWithDAInfo.
	withExpMergeInfo := func(es []silver.Exp) []silver.Exp {
		if !VerifierObj.Config().IsDependencyAnalysisEnabled() {
			return es
		}
		return silver.DependencyAnalysisMergeInfoObj.AttachExpMergeInfo(
			rt.FlatMap(es, func(e silver.Exp) []silver.Exp { return e.TopLevelConjuncts() }), rt.Some(analysisInfos.GetSourceInfo()))
	}

	eArgsWithDAInfo := silver.DependencyAnalysisMergeInfoObj.AttachExpMergeInfo(eArgs, rt.None[silver.DependencyAnalysisSourceInfo]())
	return Evaluator.Evals(s0, eArgsWithDAInfo, executorPvef(pveCall), v, analysisInfos,
		func(s1 *State, tArgs []Term, eArgsNew rt.Option[[]silver.Exp], v1 Verifier) VerificationResult {
			v1.SymbExLog().CloseScope(paramId)
			exampleTrafo := silver.CounterexampleTransformerObj.Apply(func(ce silver.Counterexample) silver.Counterexample {
				if sce, ok := ce.(SiliconCounterexample); ok {
					return sce.WithStore(s1.G())
				}
				return ce
			})
			pvePre := silver.Errors.ErrorWrapperWithExampleTransformer(silver.Errors.PreconditionInCallFalse(call).WithReasonNodeTransformed(reasonTransformer), exampleTrafo)
			preCondLog := NewCommentRecord(rt.Some("Precondition"), s1, v1.Decider().Pcs())
			preCondId := v1.SymbExLog().OpenScope(preCondLog)
			argBindings := x.callArgumentBindings(tArgs, eArgsWithDAInfo, eArgsNew, analysisInfos, v1)
			s1a := s1.Copy(func(c *StateFields) {
				c.g = StoreObj.Apply7(rt.Zip(rt.Up[silver.AbstractLocalVar](fargs), argBindings))
				c.recordVisited = true
			})
			// Check if we need to reconstruct an old heap for producing the postcondition, which is
			// the case if we're inside a package statement and the postcondition contains and old expression.
			needsOldHeapReconstruct := s.ExhaleExt() && rt.Exists(meth.Posts(), func(post silver.Exp) bool {
				return rt.Exists(post.Iterator(), func(n silver.Node) bool {
					_, isOld := n.(*silver.Old)
					return isOld
				})
			})
			presWithDAInfo := withExpMergeInfo(meth.Pres())
			presDAInfo := analysisInfos.WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Source(), silver.EdgeType.Up()))
			return Consumer.Consumes(s1a, presWithDAInfo, needsOldHeapReconstruct, executorPvef(pvePre), v1, presDAInfo,
				func(s2 *State, preSnap rt.Option[Term], v2 Verifier) VerificationResult {
					v2.SymbExLog().CloseScope(preCondId)
					postCondLog := NewCommentRecord(rt.Some("Postcondition"), s2, v2.Decider().Pcs())
					postCondId := v2.SymbExLog().OpenScope(postCondLog)
					outs := rt.Map1(meth.FormalReturns(), func(d *silver.LocalVarDecl) *silver.LocalVar { return d.LocalVar() })
					gOuts := StoreObj.Apply6(rt.MapOf(rt.Map1(outs, func(o *silver.LocalVar) rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]] {
						return rt.T2[silver.AbstractLocalVar](o, executorBinding(v2.Decider().Fresh4(o)))
					})...))

					// Produces the postcondition using the given old heap and continues with Q.
					producePost := func(sPre *State, oldHeap Heap, vPre Verifier) VerificationResult {
						s2a := sPre.Copy(func(c *StateFields) {
							c.g = sPre.G().Plus2(gOuts)
							c.oldHeaps = sPre.OldHeaps().Updated(VerifierObj.PRE_STATE_LABEL(), oldHeap)
						})
						postsWithDAInfo := withExpMergeInfo(meth.Posts())
						// The postcondition should not introduce any proof obligations as they are guaranteed by the fact / assumption that the callee verifies. Hence, we mark them as internal assertions.
						analysisInfosForPost := analysisInfos.WithAssertionType(silver.InternalObj).
							WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Sink(), silver.EdgeType.Down()))
						return Producer.Produces(s2a, UtilsPkg.FreshSnap, postsWithDAInfo, executorPvef(pveCallTransformed), vPre, analysisInfosForPost,
							func(s3 *State, v3 Verifier) VerificationResult {
								v3.SymbExLog().CloseScope(postCondId)
								v3.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterInhale())
								gLhs := StoreObj.Apply6(rt.MapOf(rt.Map1(rt.Zip(lhs, outs), func(p rt.Tuple2[*silver.LocalVar, *silver.LocalVar]) rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]] {
									return rt.T2[silver.AbstractLocalVar](p.F1, s3.G().Values().Apply(p.F2))
								})...))
								s3a := s3.Copy(func(c *StateFields) {
									c.g = s1.G().Plus2(gLhs)
									c.oldHeaps = s1.OldHeaps()
									c.recordVisited = s1.RecordVisited()
								})
								v3.Decider().AnalysisHooks().AddCustomDependencies(presWithDAInfo, postsWithDAInfo)
								v3.SymbExLog().CloseScope(sepIdentifier)
								s3b := finish(v3, s3a)
								return Q(s3b, v3)
							})
					}

					if needsOldHeapReconstruct {
						// We're in the process of packaging a wand, which means that we cannot simply use the
						// heap before the call as the old heap for producing the postcondition.
						// Instead, we produce the preconditions again to get an evalHeap that contains all permissions
						// that were consumed by the call, but does *not* contain arbitrary permissions from outer
						// heaps. This is not pretty, but it seems necessary:
						// If we simply take the evalHeap of s1, we might be missing permissions that were moved
						// into the wand heaps from outer reserveHeaps while consuming the precondition (see issue #996).
						// If we simply make an evalHeap out of *all* reserveHeaps, we may get a heap that contains
						// e.g. duplicate permissions for the same field (from the wand lhs and the surrounding
						// context), which would be inconsistent, so that if state consolidation happens during
						// the postcondition consume, we'll assume false.
						// The rest of the call is executed inside the continuation of the re-production, such that
						// every branch of the precondition gets its own old heap, together with its branch
						// conditions (see issue #1021).
						return Producer.Produces(s2, UtilsPkg.ToSf(preSnap.Get()), presWithDAInfo, executorPvef(pveCallTransformed), v2, presDAInfo,
							func(so *State, vo Verifier) VerificationResult {
								oldHeap := MagicWandSupporter.GetEvalHeap(so, vo)
								return producePost(s2.Copy(func(c *StateFields) { c.functionRecorder = so.FunctionRecorder() }), oldHeap, vo)
							})
					}
					return producePost(s2, MagicWandSupporter.GetEvalHeap(s1, v2), v2)
				})
		})
}

func (x *ExecutorT) ssaifyRhs(rhs Term, rhsExp silver.Exp, rhsExpNew rt.Option[silver.Exp], name string, typ silver.Type, v Verifier, s *State,
	analysisInfos AnalysisInfos) (Term, rt.Option[silver.Exp]) {

	_, isVar := rhs.(*Var)
	_, isLiteral := rhs.(Literal)
	if (isVar || isLiteral) && !VerifierObj.Config().IsDependencyAnalysisEnabled() {
		return rhs, rhsExpNew
	}

	/* 2018-06-05 Malte:
	 *   This case was previously guarded by the condition
	 *     rhs.existsDefined {
	 *       case t if v.triggerGenerator.isForbiddenInTrigger(t) => true
	 *     }
	 *   and followed by a catch-all case in which rhs was returned.
	 *   However, reducing the number of fresh symbols does not appear to improve
	 *   performance; instead, it can cause an exponential blow-up in term size, as
	 *   reported by Silicon issue #328.
	 */
	debugOn := x.DebugOn()
	t := v.Decider().Fresh(name, v.SymbolConverter().ToSort(typ), executorWhen(debugOn, func() silver.PType { return Ast.ExtractPTypeFromExp(rhsExp) }))
	eNewOpt := rt.None[silver.Exp]()
	debugExpOpt := rt.None[DebugExp]()
	if debugOn {
		eRhs := rhsExp
		eNew := silver.NewLocalVarWithVersion(Ast.SimplifyVariableName(t.Id().Name()), typ, eRhs.Pos(), eRhs.Info(), eRhs.ErrT())
		exp := silver.NewEqCmp(silver.NewLocalVar(name, typ, silver.NoPosition, silver.NoInfo, silver.NoTrafos), eRhs, eRhs.Pos(), eRhs.Info(), eRhs.ErrT())
		expNew := silver.NewEqCmp(eNew, rhsExpNew.Get(), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
		debugExp := DebugExpObj.CreateInstance7(exp, expNew)
		eNewOpt, debugExpOpt = rt.Some[silver.Exp](eNew), rt.Some(debugExp)
	}
	v.Decider().AssumeDefinition2(BuiltinEqualsObj.Apply(rt.T2[Term, Term](t, rhs)), debugExpOpt, analysisInfos)
	return t, eNewOpt
}

const hack407_method_name_prefix = "___silicon_hack407_havoc_all_"

func (x *ExecutorT) Hack407_havoc_all_resources_method_name(id string) string { x.requireOrdinarySourceExecutor();
	return hack407_method_name_prefix + id
}

func (x *ExecutorT) Hack407_havoc_all_resources_method_call(id string) *silver.MethodCall { x.requireOrdinarySourceExecutor();
	return silver.NewMethodCall(
		x.Hack407_havoc_all_resources_method_name(id),
		nil,
		nil,
		silver.NoPosition, silver.NoInfo, silver.NoTrafos)
}

const hack510_method_name = "___silicon_hack510_consolidate_state"
