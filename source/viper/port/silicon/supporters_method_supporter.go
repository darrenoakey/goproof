// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/MethodSupporter.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/* TODO: Consider changing the DefaultMethodVerificationUnitProvider into a SymbolicExecutionRule */

type MethodVerificationUnit interface {
	VerificationUnit[*silver.Method]
	Is_MethodVerificationUnit()
}

// DefaultMethodVerificationUnitProvider is trait DefaultMethodVerificationUnitProvider
// extends VerifierComponent { v: Verifier => }.
type DefaultMethodVerificationUnitProvider interface {
	VerifierComponent
	Is_DefaultMethodVerificationUnitProvider()
	Logger() *logging.Logger
	Decider() Decider
	MethodSupporter() MethodSupporter
	DefaultMethodSupporter() *DefaultMethodSupporterT
}

// MethodSupporter is trait MethodSupporter extends MethodVerificationUnit with StatefulComponent.
type MethodSupporter interface {
	MethodVerificationUnit
	Is_MethodSupporter()
	silver.StatefulComponent
	Analyze(program *silver.Program)
	Verify2(sInit *State, method *silver.Method) []VerificationResult
}

// MethodSupporterBase holds the state and concrete members of trait MethodSupporter.
type MethodSupporterBase struct {
 sourceMethod *sourceMethodSupporterOwner
	rt.SelfHolder
	verifier Verifier
	units_   []*silver.Method
}

// InitMethodSupporter initialises the trait base.
func (b *MethodSupporterBase) InitMethodSupporter(self any, v Verifier) {
 b.requireOrdinarySourceMethodSupporter()
	b.InitSelf(self)
	b.verifier = v
}

func (*MethodSupporterBase) Is_MethodSupporter()        {}
func (*MethodSupporterBase) Is_MethodVerificationUnit() {}
func (*MethodSupporterBase) Is_VerificationUnit()       {}

func (b *MethodSupporterBase) Analyze(program *silver.Program) {
 if b.sourceMethod!=nil{if !sourceMethodSupporterAnalyze(b,program){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected MethodSupporter analysis held"})};return}
	b.units_ = program.Methods()
}

func (b *MethodSupporterBase) Units() []*silver.Method { b.requireOrdinarySourceMethodSupporter(); return b.units_ }

// Verify is the inherited name of VerificationUnit.verify; the overridable member is Verify2 (its name in members.tsv).
func (b *MethodSupporterBase) Verify(sInit *State, method *silver.Method) []VerificationResult { b.requireOrdinarySourceMethodSupporter();
	return b.Self().(MethodSupporter).Verify2(sInit, method)
}

func (b *MethodSupporterBase) Verify2(sInit *State, method *silver.Method) []VerificationResult { b.requireOrdinarySourceMethodSupporter();
	v := b.verifier
	v.Logger().Debug("\n\n" + strings.Repeat("-", 10) + " METHOD " + method.Name() + strings.Repeat("-", 10) + "\n")
	// Scala: "%s %s %s".format("-" * 10, method.name, "-" * 10)
	v.Decider().Prover().Comment(func() string {
		return fmt.Sprintf("%s %s %s", strings.Repeat("-", 10), method.Name(), strings.Repeat("-", 10))
	})

	proverOptions := AnnotationSupporter.GetProverConfigArgs(method, v.Reporter())
	v.Decider().SetProverOptions(proverOptions)

	v.OpenSymbExLogger(method)

	pres := method.Pres()
	posts := method.Posts()

	body := method.BodyOrAssumeFalse().ToCfg(true, true)
	/* TODO: Might be worth special-casing on methods with empty bodies */

	var ignoredInvLabels []*silver.Label
	for _, b := range body.Blocks() {
		sb, ok := b.(*silver.StatementBlock[silver.Stmt, silver.Exp])
		if !ok {
			continue
		}
		if sb.Invs().IsDefined() {
			for _, st := range sb.Stmts() {
				if l, ok := st.(*silver.Label); ok {
					ignoredInvLabels = append(ignoredInvLabels, l)
					break
				}
			}
		}
	}
	if len(ignoredInvLabels) != 0 {
		var warnings []*silver.VerifierWarning
		for _, l := range ignoredInvLabels {
			warnings = append(warnings, silver.NewVerifierWarning(
				fmt.Sprintf("Label %s declares an invariant, but is not the head of a loop. The invariant will be ignored.", l.Name()),
				l.Pos()))
		}
		v.Reporter().Report(silver.NewWarningsDuringVerification(warnings))
	}

	postViolated := func(offendingNode silver.Exp) silver.PartialVerificationError {
		return silver.Errors.PostconditionViolated(offendingNode, method)
	}

	ins := rt.Map1(method.FormalArgs(), func(a silver.AnyLocalVarDecl) *silver.LocalVar { return a.(*silver.LocalVarDecl).LocalVar() })
	outs := rt.Map1(method.FormalReturns(), func(a *silver.LocalVarDecl) *silver.LocalVar { return a.LocalVar() })

	bindings := []rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]{}
	bindFresh := func(x *silver.LocalVar) {
		fresh := v.Decider().Fresh4(x)
		bindings = append(bindings, rt.T2[silver.AbstractLocalVar](x, rt.T2[Term](fresh.F1, rt.UpOption[silver.Exp](fresh.F2))))
	}
	rt.Foreach(ins, bindFresh)
	rt.Foreach(outs, bindFresh)
	for _, d := range method.ScopedDecls() {
		if l, ok := d.(*silver.LocalVarDecl); ok {
			bindFresh(l.LocalVar())
		}
	}
	g := StoreObj.Apply7(bindings)

	s := sInit.Copy(func(c *StateFields) {
		c.g = g
		c.h = v.HeapSupporter().GetEmptyHeap(sInit.Program(), v, true)
		c.oldHeaps = rt.EmptyMap[string, Heap]()
		c.debugOldHeaps = rt.EmptyMap[string, *HeapRecord]()
		c.methodCfg = body
	})

	s0 := s
	if Producer.DebugOn() {
		s0 = v.StartKeyHeap(s, "nil", InhalePre)
	}
	emptyPCS := v.Decider().Pcs().Duplicate()

	if VerifierObj.Config().PrintMethodCFGs().Apply() {
		content := body.ToDot()
		f := rt.NewPath(fmt.Sprintf("%s/%s.dot", VerifierObj.Config().TempDirectory().Apply(), method.Name()))
		IoPkg.ToFile(content, f)
	}

	analysisInfosPrecondition := v.Decider().DefaultAnalysisInfos().WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Sink(), silver.EdgeType.Up()))
	analysisInfosPostcondition := v.Decider().DefaultAnalysisInfos().WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Source(), silver.EdgeType.Down()))

	v.ErrorsReportedSoFar().Set(0)
	var result VerificationResult
	/* Combined the well-formedness check and the execution of the body, which are two separate
	 * rules in Smans' paper.
	 */
	result = ExecutionFlowController.Locally(s0, v, func(s1 *State, v1 Verifier) VerificationResult {
		return Producer.Produces(s1, UtilsPkg.FreshSnap, pres, func(e silver.Exp) silver.PartialVerificationError {
			return silver.Errors.ContractNotWellformed(e)
		}, v1, analysisInfosPrecondition, func(s2 *State, v2 Verifier) VerificationResult {
			v2.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterContract())
			oldHeaps := s2.OldHeaps().Updated(VerifierObj.PRE_STATE_LABEL(), s2.H())
			s2a := s2.Copy(func(c *StateFields) { c.oldHeaps = oldHeaps })
			s2b := s2a
			if Producer.DebugOn() {
				tmp := v2.FinishKeyHeap(s2a)
				parentLabel := v2.GetDebugHeapLabel(tmp, rt.None[Heap]()).GetOrElse(func() string { return "nil" })
				s2b = v2.RecordHeap2(tmp, VerifierObj.PRE_STATE_LABEL(), parentLabel, CreateLabel, emptyPCS)
			}
			postResult := ExecutionFlowController.Locally(s2b, v2, func(s3 *State, v3 Verifier) VerificationResult {
				s3a := s3.Copy(func(c *StateFields) {
					c.h = v3.HeapSupporter().GetEmptyHeap(s3.Program(), v3, true)
				})
				impLog := NewWellformednessCheckRecord(rt.Some(posts), s, v.Decider().Pcs())
				sepIdentifier := v.SymbExLog().OpenScope(impLog)
				return Producer.Produces(s3a, UtilsPkg.FreshSnap, posts, func(e silver.Exp) silver.PartialVerificationError {
					return silver.Errors.ContractNotWellformed(e)
				}, v3, analysisInfosPostcondition, func(*State, Verifier) VerificationResult {
					v.SymbExLog().CloseScope(sepIdentifier)
					return NewSuccess()
				})
			})
			return postResult.AndAnd(func() VerificationResult {
				return ExecutionFlowController.Locally(s2b, v2, func(s3 *State, v3 Verifier) VerificationResult {
					return Executor.Exec(s3, body, v3, func(s4 *State, v4 Verifier) VerificationResult {
						currentLabel := v4.GetDebugHeapLabel(s4, rt.None[Heap]()).GetOrElse(func() string { return "finalHeapMissing" })
						s4a := s4
						if Producer.DebugOn() {
							s4a = v4.StartKeyHeap(s4, currentLabel, ExhalePost)
						}
						return Consumer.Consumes(s4a, posts, false, postViolated, v4, analysisInfosPostcondition, func(*State, rt.Option[Term], Verifier) VerificationResult {
							return NewSuccess()
						})
					})
				})
			})
		})
	})

	v.Decider().ResetProverOptions()

	v.SymbExLog().CloseMemberScope()
	return []VerificationResult{result}
}

func (b *MethodSupporterBase) Start() {}

func (b *MethodSupporterBase) Reset() {}

func (b *MethodSupporterBase) Stop() {}

// DefaultMethodSupporterT is the private object DefaultMethodSupporter extends MethodSupporter.
type DefaultMethodSupporterT struct {
	MethodSupporterBase
}

func NewDefaultMethodSupporterT(v Verifier) *DefaultMethodSupporterT {
	x := &DefaultMethodSupporterT{}
	x.InitMethodSupporter(x, v)
	return x
}
