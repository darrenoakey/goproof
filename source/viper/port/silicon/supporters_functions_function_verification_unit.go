// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/functions/FunctionVerificationUnit.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type FunctionVerificationUnit[SO, SY, AX any] interface {
	VerifyingPreambleContributor[SO, SY, AX, *silver.Function]
	Is_FunctionVerificationUnit()
}

// Phase1Data is the private case class Phase1Data(sPre, bcsPre, bcsPreExp, pcsPre, pcsPreExp).
type Phase1Data struct {
 sourcePhase1 *sourcePhase1DataOwner
	sPre      *State
	bcsPre    []rt.Tuple2[Term, rt.Option[int]]
	bcsPreExp []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]
	pcsPre    []rt.Tuple2[Term, rt.Option[int]]
	pcsPreExp rt.Option[*InsertionOrderedSet[DebugExp]]
}

func NewPhase1Data(sPre *State, bcsPre []rt.Tuple2[Term, rt.Option[int]], bcsPreExp []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]],
	pcsPre []rt.Tuple2[Term, rt.Option[int]], pcsPreExp rt.Option[*InsertionOrderedSet[DebugExp]]) *Phase1Data {
 if sPre!=nil&&sPre.sourceInitialState!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Phase1Data native constructor held"})}
	return &Phase1Data{sPre: sPre, bcsPre: bcsPre, bcsPreExp: bcsPreExp, pcsPre: pcsPre, pcsPreExp: pcsPreExp}
}

func (*Phase1Data) ProductPrefix() string { return "Phase1Data" }
func (p *Phase1Data) ProductElements() []any { p.requireOrdinaryPhase1Data();
	return []any{p.sPre, p.bcsPre, p.bcsPreExp, p.pcsPre, p.pcsPreExp}
}

func (p *Phase1Data) SPre() *State                                              { p.requireOrdinaryPhase1Data(); return p.sPre }
func (p *Phase1Data) BcsPre() []rt.Tuple2[Term, rt.Option[int]]                 { p.requireOrdinaryPhase1Data(); return p.bcsPre }
func (p *Phase1Data) BcsPreExp() []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]] { p.requireOrdinaryPhase1Data(); return p.bcsPreExp }
func (p *Phase1Data) PcsPre() []rt.Tuple2[Term, rt.Option[int]]                 { p.requireOrdinaryPhase1Data(); return p.pcsPre }
func (p *Phase1Data) PcsPreExp() rt.Option[*InsertionOrderedSet[DebugExp]]      { p.requireOrdinaryPhase1Data(); return p.pcsPreExp }

// DefaultFunctionVerificationUnitProvider is trait DefaultFunctionVerificationUnitProvider extends VerifierComponent.
type DefaultFunctionVerificationUnitProvider interface {
	VerifierComponent
	Is_DefaultFunctionVerificationUnitProvider()
	Logger() *logging.Logger
	Decider() Decider
	SymbolConverter() SymbolConverter
	FunctionsSupporter() FunctionsSupporter
}

// FunctionsSupporter is trait FunctionsSupporter extends FunctionVerificationUnit[Sort, Decl, Term] with StatefulComponent.
type FunctionsSupporter interface {
	FunctionVerificationUnit[Sort, Decl, Term]
	silver.StatefulComponent
	Is_FunctionsSupporter()

	FunctionData() rt.Map[string, *FunctionData]
	SetFunctionData(m rt.Map[string, *FunctionData])
	EmittedFunctionAxiomsWithInfo() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]
	SetEmittedFunctionAxiomsWithInfo(v []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo])
	EmittedFunctionAxioms() []Term
	FunctionEncoding() FunctionEncoding
	PredicateData() rt.Map[string, *PredicateData]
	SetPredicateData(v rt.Map[string, *PredicateData])
	Units() []*silver.Function
	Analyze(program *silver.Program)
	EmitAxiomsAfterAnalysis2()
	SortsAfterAnalysis() []Sort
	DeclareSortsAfterAnalysis(sink ProverLike)
	SymbolsAfterAnalysis() []Decl
	DeclareSymbolsAfterAnalysis(sink ProverLike)
	AxiomsAfterAnalysis() []Term
	EmitAxiomsAfterAnalysis(sink ProverLike)
	GetPostConditionAxioms() []Term
	Verify2(sInit *State, function *silver.Function) []VerificationResult
	HandleFunction(sInit *State, function *silver.Function) VerificationResult
	EmitAndRecordFunctionAxioms(axioms ...rt.Tuple2[Term, *DependencyAnalysisAxiomInfo])
	SortsAfterVerification() []Sort
	DeclareSortsAfterVerification(sink ProverLike)
	SymbolsAfterVerification() []Decl
	DeclareSymbolsAfterVerification(sink ProverLike)
	AxiomsAfterVerification() []Term
	EmitAxiomsAfterVerification(sink ProverLike)
	Start()
	Reset()
	Stop()
}

// FunctionsSupporterBase holds the state and the concrete behaviour of trait FunctionsSupporter.
type FunctionsSupporterBase struct {
    sourceFunctionsSupporter *sourceFunctionsSupporterOwner
	rt.SelfHolder
	verifier                      Verifier
	program                       *silver.Program // @unused
	functionData                  rt.Map[string, *FunctionData]
	emittedFunctionAxiomsWithInfo []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]
	freshVars                     []*Var
	postConditionAxiomsWithInfo   []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]
	functionEncodingField         FunctionEncoding
	expressionTranslator          *HeapAccessReplacingExpressionTranslator
	predicateDataField            rt.Map[string, *PredicateData]
	sortsAfterAnalysis            []Sort
	axiomsAfterAnalysis           []Term
	sortsAfterVerification        []Sort
	symbolsAfterVerification      []Decl
	axiomsAfterVerification       []Term
}

// InitFunctionsSupporter initialises the trait base (constructor body).
func (b *FunctionsSupporterBase) InitFunctionsSupporter(self any, v Verifier) {
    b.requireOrdinarySourceFunctionsSupporter()
	b.InitSelf(self)
	b.verifier = v
	b.functionData = rt.EmptyMap[string, *FunctionData]()
	b.emittedFunctionAxiomsWithInfo = []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]{}
	b.freshVars = []*Var{}
	b.postConditionAxiomsWithInfo = []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]{}
	b.predicateDataField = rt.EmptyMap[string, *PredicateData]()

	if VerifierObj.Config().MaskHeapMode().Apply() {
		b.functionEncodingField = NewMaskHeapFunctionEncoding(v.SymbolConverter(), v.IdentifierFactory())
	} else {
		b.functionEncodingField = NewDefaultFunctionEncoding()
	}

	resolutionFailureMessage := func(exp silver.Positioned, data *FunctionData) string {
		return fmt.Sprintf("Could not resolve expression %s (%s) during the axiomatisation of function %s. This typically happens if the expression is on an infeasible path, i.e. is dead code. The unresolved expression will be replaced by a fresh symbol, i.e. an arbitrary value.",
			rt.Str(exp), rt.Str(exp.Pos()), data.ProgramFunction().Name())
	}

	b.expressionTranslator = NewHeapAccessReplacingExpressionTranslator(
		v.SymbolConverter(),
		func(id string, s Sort, pt rt.Option[silver.PType]) *Var { return b.fresh(id, s, pt) },
		resolutionFailureMessage,
		func(silver.Positioned, *FunctionData) bool { return false },
		v.Reporter(),
		b.functionEncodingField)

	/* Function supporter generates no sorts during program analysis */
	b.sortsAfterAnalysis = []Sort{}
	/* Function supporter generates no axioms during program analysis */
	b.axiomsAfterAnalysis = []Term{}
	/* Function supporter generates no additional sorts during verification */
	b.sortsAfterVerification = []Sort{}
	// The two members below are vals in Scala, i.e. evaluated here, once, when functionData is still empty.
	b.symbolsAfterVerification = []Decl{}
	for _, e := range b.generateFunctionSymbolsAfterVerification() {
		if e.IsRight() {
			b.symbolsAfterVerification = append(b.symbolsAfterVerification, e.RightGet())
		}
	}
	b.axiomsAfterVerification = b.EmittedFunctionAxioms()
}

func (*FunctionsSupporterBase) Is_FunctionsSupporter()           {}
func (*FunctionsSupporterBase) Is_FunctionVerificationUnit()     {}
func (*FunctionsSupporterBase) Is_VerifyingPreambleContributor() {}
func (*FunctionsSupporterBase) Is_PreambleContributor()          {}
func (*FunctionsSupporterBase) Is_VerificationUnit()             {}

func (b *FunctionsSupporterBase) FunctionData() rt.Map[string, *FunctionData] {
    b.requireOrdinarySourceFunctionsSupporter()
	return b.functionData
}
func (b *FunctionsSupporterBase) SetFunctionData(m rt.Map[string, *FunctionData]) { b.requireOrdinarySourceFunctionsSupporter(); b.functionData = m }
func (b *FunctionsSupporterBase) EmittedFunctionAxiomsWithInfo() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] {
    b.requireOrdinarySourceFunctionsSupporter()
	return b.emittedFunctionAxiomsWithInfo
}
func (b *FunctionsSupporterBase) SetEmittedFunctionAxiomsWithInfo(v []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) {
    b.requireOrdinarySourceFunctionsSupporter()
	b.emittedFunctionAxiomsWithInfo = v
}
func (b *FunctionsSupporterBase) EmittedFunctionAxioms() []Term {
    b.requireOrdinarySourceFunctionsSupporter()
	return rt.Map1(b.emittedFunctionAxiomsWithInfo, func(t rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) Term { return t.F1 })
}
func (b *FunctionsSupporterBase) postConditionAxioms() []Term {
    b.requireOrdinarySourceFunctionsSupporter()
	return rt.Map1(b.postConditionAxiomsWithInfo, func(t rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) Term { return t.F1 })
}
func (b *FunctionsSupporterBase) FunctionEncoding() FunctionEncoding { b.requireOrdinarySourceFunctionsSupporter(); return b.functionEncodingField }
func (b *FunctionsSupporterBase) PredicateData() rt.Map[string, *PredicateData] {
    b.requireOrdinarySourceFunctionsSupporter()
	return b.predicateDataField
}
func (b *FunctionsSupporterBase) SetPredicateData(v rt.Map[string, *PredicateData]) {
    b.requireOrdinarySourceFunctionsSupporter()
	b.predicateDataField = v
}

func (b *FunctionsSupporterBase) Units() []*silver.Function {
    b.requireOrdinarySourceFunctionsSupporter()
	var out []*silver.Function
	for _, d := range b.functionData.Values() {
		out = append(out, d.ProgramFunction())
	}
	return out
}

/* Preamble contribution */

/** Wrapper around `v.decider.fresh` that records the newly introduced variable, such that
 * these can later on (after the analysis and/or the verification phase) be declared to
 * the other verifiers.
 */
func (b *FunctionsSupporterBase) fresh(id string, sort_ Sort, pType rt.Option[silver.PType]) *Var {
    b.requireOrdinarySourceFunctionsSupporter()
	x := b.verifier.Decider().Fresh(id, sort_, pType)
	b.freshVars = rt.Append(b.freshVars, x)

	return x
}

func (b *FunctionsSupporterBase) Analyze(program *silver.Program) {
    b.requireOrdinarySourceFunctionsSupporter()
	b.program = program

	functionOrderInProgram := rt.EmptyMap[string, int]()
	for i, f := range program.Functions() {
		functionOrderInProgram = functionOrderInProgram.Updated(f.Name(), i)
	}
	heightMap := silver.Functions.Heights(program, VerifierObj.Config().AlternativeFunctionVerificationOrder().Apply())
	heightEntries := heightMap.Entries()
	// Order functions with the same height by the order in which they are declared in the program.
	// The order here is relevant because it determines the output of units(), which determines verification order.
	sorted := rt.SortWith(heightEntries, func(fh1, fh2 rt.Tuple2[string, int]) bool {
		ai, bi := fh1.F2, fh2.F2
		if ai != bi {
			return ai > bi
		}
		return -functionOrderInProgram.Apply(fh1.F1) > -functionOrderInProgram.Apply(fh2.F1)
	})

	fd := rt.EmptyMap[string, *FunctionData]()
	for _, fh := range sorted {
		func_ := program.FindFunction(fh.F1)
		quantifiedFields := InsertionOrderedSetObj_Apply4[*silver.Field](silver.QuantifiedPermissions.QuantifiedFields(func_, program).ToSeq())
		data := NewFunctionData(func_, fh.F2, quantifiedFields, program,
			b.verifier.SymbolConverter(), b.expressionTranslator, b.verifier.IdentifierFactory(),
			func(p *silver.Predicate) *PredicateData { return b.predicateDataField.Apply(p.Name()) },
			b.functionEncodingField, VerifierObj.Config(), b.verifier.Reporter())
		fd = fd.Updated(fh.F1, data)
	}
	b.functionData = fd

	/* TODO: FunctionData and HeapAccessReplacingExpressionTranslator depend
	 *       on each other. Refactor s.t. this delayed assignment is no
	 *       longer needed.
	 */
	b.expressionTranslator.SetFunctionData(b.functionData)
}

func (b *FunctionsSupporterBase) EmitAxiomsAfterAnalysis2() {
    b.requireOrdinarySourceFunctionsSupporter()
	/* No axioms need to be emitted before function verification starts */
}

/* Function supporter generates no sorts during program analysis */
func (b *FunctionsSupporterBase) SortsAfterAnalysis() []Sort { b.requireOrdinarySourceFunctionsSupporter(); return b.sortsAfterAnalysis }

func (b *FunctionsSupporterBase) DeclareSortsAfterAnalysis(sink ProverLike) { b.requireOrdinarySourceFunctionsSupporter();}

func (b *FunctionsSupporterBase) generateFunctionSymbolsAfterAnalysis() []rt.Either[string, Decl] {
    b.requireOrdinarySourceFunctionsSupporter()
	out := []rt.Either[string, Decl]{rt.Left[string, Decl]("Declaring symbols related to program functions (from program analysis)")}
	for _, data := range b.functionData.Values() {
		out = append(out, rt.Right[string, Decl](FunctionDeclObj.Apply(data.Function())))
		out = append(out, rt.Right[string, Decl](FunctionDeclObj.Apply(data.LimitedFunction())))
		out = append(out, rt.Right[string, Decl](FunctionDeclObj.Apply(data.StatelessFunction())))
		out = append(out, rt.Right[string, Decl](FunctionDeclObj.Apply(data.PreconditionFunction())))
		for _, f := range b.functionEncodingField.AuxiliaryFunctions(data) {
			out = append(out, rt.Right[string, Decl](FunctionDeclObj.Apply(f)))
		}
	}
	return out
}

func (b *FunctionsSupporterBase) SymbolsAfterAnalysis() []Decl {
    b.requireOrdinarySourceFunctionsSupporter()
	out := []Decl{}
	for _, e := range b.generateFunctionSymbolsAfterAnalysis() {
		if e.IsRight() {
			out = append(out, e.RightGet())
		}
	}
	out = append(out, ConstDecl.Apply(Predef.Qs()))
	return out
}

func (b *FunctionsSupporterBase) DeclareSymbolsAfterAnalysis(sink ProverLike) {
    b.requireOrdinarySourceFunctionsSupporter()
	for _, e := range b.generateFunctionSymbolsAfterAnalysis() {
		if e.IsLeft() {
			sink.Comment(func() string { return e.LeftGet() })
		} else {
			sink.Declare(e.RightGet())
		}
	}

	sink.Comment(func() string { return "Snapshot variable to be used during function verification" })
	sink.Declare(ConstDecl.Apply(Predef.Qs()))

	/* The analysis phase should not have introduced any fresh (via decider.fresh)
	 * variables. If it needs to, freshVars might need to be reset after the
	 * analysis phase/before the verification phase.
	 */
	rt.Assert(len(b.freshVars) == 0, nil)
}

/* Function supporter generates no axioms during program analysis */
func (b *FunctionsSupporterBase) AxiomsAfterAnalysis() []Term             { b.requireOrdinarySourceFunctionsSupporter(); return b.axiomsAfterAnalysis }
func (b *FunctionsSupporterBase) EmitAxiomsAfterAnalysis(sink ProverLike) { b.requireOrdinarySourceFunctionsSupporter();}

func (b *FunctionsSupporterBase) GetPostConditionAxioms() []Term {
    b.requireOrdinarySourceFunctionsSupporter()
	return b.postConditionAxioms()
}

/* Verification and subsequent preamble contribution */

// Verify2 is the table name of Verify (the public overload of verify).
func (b *FunctionsSupporterBase) Verify2(sInit *State, function *silver.Function) []VerificationResult {
    b.requireOrdinarySourceFunctionsSupporter()
	return b.Verify(sInit, function)
}

func (b *FunctionsSupporterBase) Verify(sInit *State, function *silver.Function) []VerificationResult {
    b.requireOrdinarySourceFunctionsSupporter()
	comment := strings.Repeat("-", 10) + " FUNCTION " + function.Name() + strings.Repeat("-", 10)
	b.verifier.Logger().Debug("\n\n" + comment + "\n")
	b.verifier.Decider().Prover().Comment(func() string { return comment })

	proverOptions := AnnotationSupporter.GetProverConfigArgs(function, b.verifier.Reporter())
	b.verifier.Decider().SetProverOptions(proverOptions)

	b.verifier.OpenSymbExLogger(function)

	data := b.functionData.Apply(function.Name())
	for _, v := range data.FormalArgs().Values() {
		b.verifier.Decider().Prover().Declare(ConstDecl.Apply(v))
	}
	b.verifier.Decider().Prover().Declare(ConstDecl.Apply(data.FormalResult()))

	res := []VerificationResult{b.self().HandleFunction(sInit, function)}

	b.verifier.Decider().ResetProverOptions()
	b.verifier.SymbExLog().CloseMemberScope()
	return res
}

func (b *FunctionsSupporterBase) handleFunction(sInit *State, function *silver.Function) VerificationResult {
    b.requireOrdinarySourceFunctionsSupporter()
	data := b.functionData.Apply(function.Name())
	s := sInit.Copy(func(c *StateFields) {
		c.functionRecorder = NewActualFunctionRecorder(rt.Left[*FunctionData, rt.Tuple2[*silver.Predicate, []*Var]](data),
			rt.EmptyMap[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]](),
			rt.EmptyMap[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]](),
			InsertionOrderedSetObj_Empty[*SnapshotMapDefinition](), InsertionOrderedSetObj_Empty[*PermMapDefinition](),
			InsertionOrderedSetObj_Empty[*InverseFunctions](), InsertionOrderedSetObj_Empty[rt.Tuple2[*Var, Term]](),
			InsertionOrderedSetObj_Empty[Term](), InsertionOrderedSetObj_Empty[Function](),
			InsertionOrderedSetObj_Empty[Function](), InsertionOrderedSetObj_Empty[*MacroDecl](), 0, []ExpContext{})
		c.conservingSnapshotGeneration = true
		c.assertReadAccessOnly = !VerifierObj.Config().RespectFunctionPrePermAmounts().Apply()
	})

	/* Phase 1: Check well-definedness of the specifications */
	result1, phase1data := b.checkSpecificationWelldefinedness(s, function)
	if fatal, ok := result1.(FatalResult); ok {
		data.SetVerificationFailures(rt.Append(data.VerificationFailures(), fatal))
		return fatal
	}

	b.self().EmitAndRecordFunctionAxioms(rt.T2[Term](data.LimitedAxiomWithInfo().F1, data.LimitedAxiomWithInfo().F2))
	b.self().EmitAndRecordFunctionAxioms(rt.T2[Term](data.TriggerAxiomWithInfo().F1, data.TriggerAxiomWithInfo().F2))
	for _, d := range b.functionEncodingField.DeclsAfterWellDefinedness(data) {
		b.verifier.Decider().Prover().Declare(d)
	}
	var auxAxioms []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]
	for _, a := range b.functionEncodingField.AuxiliaryAxioms(data) {
		auxAxioms = append(auxAxioms, rt.T2(a, data.AuxiliaryAxiomInfo()))
	}
	b.self().EmitAndRecordFunctionAxioms(auxAxioms...)
	b.self().EmitAndRecordFunctionAxioms(data.PostAxiomWithInfo()...)
	b.self().EmitAndRecordFunctionAxioms(data.PostPreconditionPropagationAxiomWithInfo()...)
	b.postConditionAxiomsWithInfo = rt.Concat(b.postConditionAxiomsWithInfo, data.PostAxiomWithInfo())

	if function.Body().IsEmpty() {
		return result1
	}

	/* Phase 2: Verify the function's postcondition */
	result2 := b.verify(function, phase1data)

	if fatalResult, ok := result2.(FatalResult); ok {
		data.SetVerificationFailures(rt.Append(data.VerificationFailures(), fatalResult))
	} else {
		b.self().EmitAndRecordFunctionAxioms(data.DefinitionalAxiomWithInfo().ToSeq()...)
		b.self().EmitAndRecordFunctionAxioms(data.BodyPreconditionPropagationAxiomWithInfo()...)
	}

	return result1.AndAnd(func() VerificationResult { return result2 })
}

func (b *FunctionsSupporterBase) HandleFunction(sInit *State, function *silver.Function) VerificationResult {
    b.requireOrdinarySourceFunctionsSupporter()
	return b.handleFunction(sInit, function)
}

func (b *FunctionsSupporterBase) checkSpecificationWelldefinedness(sInit *State, function *silver.Function) (VerificationResult, []*Phase1Data) {
    b.requireOrdinarySourceFunctionsSupporter()
	comment := strings.Repeat("-", 5) + " Well-definedness of specifications " + strings.Repeat("-", 5)
	b.verifier.Logger().Debug("\n\n" + comment + "\n")
	b.verifier.Decider().Prover().Comment(func() string { return comment })

	data := b.functionData.Apply(function.Name())
	pres := function.Pres()
	posts := function.Posts()

	argsStore := rt.EmptyMap[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]()
	for _, kv := range data.FormalArgs().Entries() {
		exp := rt.None[silver.Exp]()
		if Evaluator.DebugOn() {
			exp = rt.Some[silver.Exp](silver.NewLocalVarWithVersion(Ast.SimplifyVariableName(kv.F2.Id().Name()), kv.F1.Typ(), kv.F1.Pos(), kv.F1.Info(), kv.F1.ErrT()))
		}
		argsStore = argsStore.Updated(kv.F1, rt.T2[Term](kv.F2, exp))
	}
	g := StoreObj.Apply6(argsStore.Updated(function.Result(), rt.T2[Term](data.FormalResult(), rt.UpOption[silver.Exp](data.ValFormalResultExp()))))
	s := sInit.Copy(func(c *StateFields) {
		c.g = g
		c.h = b.verifier.HeapSupporter().GetEmptyHeap(sInit.Program(), b.verifier, false)
		c.oldHeaps = rt.EmptyMap[string, Heap]()
	})
	s0 := s
	if Evaluator.DebugOn() {
		s0 = b.verifier.StartKeyHeap(s, "nil", InhalePre)
	}

	analysisInfosPrecondition := b.verifier.Decider().DefaultAnalysisInfos().WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Sink(), silver.EdgeType.Up()))
	analysisInfosPostcondition := b.verifier.Decider().DefaultAnalysisInfos().WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Source(), silver.EdgeType.Down()))

	var phase1Data []*Phase1Data
	var recorders []FunctionRecorder

	result := ExecutionFlowController.Locally(s0, b.verifier, func(s1 *State, _ Verifier) VerificationResult {
		preMark := b.verifier.Decider().SetPathConditionMark()
		return Producer.Produces(s1, UtilsPkg.ToSf(Predef.Qs()), pres, func(e silver.Exp) silver.PartialVerificationError {
			return silver.Errors.ContractNotWellformed(e)
		}, b.verifier, analysisInfosPrecondition, func(s2 *State, _ Verifier) VerificationResult {
			s2a := s2
			if Evaluator.DebugOn() {
				s2a = b.verifier.FinishKeyHeap(s2)
			}
			relevantPCS := b.verifier.Decider().Pcs().After(preMark)
			var pcsPreExp rt.Option[*InsertionOrderedSet[DebugExp]]
			if Evaluator.DebugOn() {
				pcsPreExp = rt.Some(relevantPCS.AssumptionExps())
			} else {
				pcsPreExp = rt.None[*InsertionOrderedSet[DebugExp]]()
			}
			phase1Data = rt.Append(phase1Data, NewPhase1Data(s2a, relevantPCS.BranchConditionsWithNodeIds(),
				relevantPCS.BranchConditionExps(), relevantPCS.AssumptionsWithNodeIds(), pcsPreExp))
			// The postcondition must be produced with a fresh snapshot (different from `?s`) because
			// the postcondition's snapshot structure is most likely different than that of the
			// precondition
			return Producer.Produces(s2a, UtilsPkg.FreshSnap, posts, func(e silver.Exp) silver.PartialVerificationError {
				return silver.Errors.ContractNotWellformed(e)
			}, b.verifier, analysisInfosPostcondition, func(s3 *State, _ Verifier) VerificationResult {
				recorders = rt.Append(recorders, s3.FunctionRecorder())
				return NewSuccess()
			})
		})
	})

	data.AdvancePhase(recorders)

	return result, phase1Data
}

func (b *FunctionsSupporterBase) verify(function *silver.Function, phase1data []*Phase1Data) VerificationResult {
    b.requireOrdinarySourceFunctionsSupporter()
	comment := strings.Repeat("-", 5) + " Verification of function body and postcondition " + strings.Repeat("-", 5)
	b.verifier.Logger().Debug("\n\n" + comment + "\n")
	b.verifier.Decider().Prover().Comment(func() string { return comment })

	data := b.functionData.Apply(function.Name())
	posts := function.Posts()
	body := function.Body().Get() /* NOTE: Only non-abstract functions are expected! */

	var recorders []FunctionRecorder

	precondAnalysisSourceInfos := b.verifier.Decider().DefaultAnalysisInfos().WithInfo2(
		silver.NewStringDependencyAnalysisSourceInfo("preconditions", silver.NoPosition), silver.InternalObj)
	analysisInfosPostcondition := b.verifier.Decider().DefaultAnalysisInfos().WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Source(), silver.EdgeType.Down()))
	analysisInfosBody := b.verifier.Decider().AnalysisHooks().EnterNode(b.verifier.Decider().DefaultAnalysisInfos(), body.Info(), body).
		WithJoinInfo(silver.NewSimpleDependencyAnalysisJoin(silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(body), silver.JoinType.Source(), silver.EdgeType.Down(), false))

	result := VerificationResult(NewSuccess())
	for _, phase := range phase1data {
		if _, ok := result.(FatalResult); ok {
			continue
		}
		intermediateResult := result
		result = intermediateResult.AndAnd(func() VerificationResult {
			return ExecutionFlowController.Locally(phase.SPre(), b.verifier, func(s1 *State, _ Verifier) VerificationResult {
				labelledBcsTerms := []Term{}
				for _, bc := range phase.BcsPre() {
					labelledBcsTerms = append(labelledBcsTerms, b.verifier.Decider().AnalysisHooks().WithLabel(bc.F1, bc.F2))
				}
				labelledBcsPre := AndObj.Apply2(labelledBcsTerms)
				bcsPreExps := rt.Map1(phase.BcsPreExp(), func(x rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) silver.Exp { return x.F1 })
				var bcsPreExpsNew rt.Option[silver.Exp]
				if Evaluator.DebugOn() {
					bcsPreExpsNew = rt.Some(Ast.BigAnd(rt.Map1(phase.BcsPreExp(), func(x rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]) silver.Exp { return x.F2.Get() })))
				} else {
					bcsPreExpsNew = rt.None[silver.Exp]()
				}
				b.verifier.Decider().SetCurrentBranchCondition(labelledBcsPre, rt.T2(Ast.BigAnd(bcsPreExps), bcsPreExpsNew), precondAnalysisSourceInfos)

				labelledPcsTerms := []Term{}
				for _, pc := range phase.PcsPre() {
					labelledPcsTerms = append(labelledPcsTerms, b.verifier.Decider().AnalysisHooks().WithLabel(pc.F1, pc.F2))
				}
				var pcsDebug rt.Option[DebugExp]
				if Evaluator.DebugOn() {
					pcsDebug = rt.Some(DebugExpObj.CreateInstance3("precondition of "+function.Name(), phase.PcsPreExp().Get()))
				} else {
					pcsDebug = rt.None[DebugExp]()
				}
				b.verifier.Decider().Assume4(labelledPcsTerms, pcsDebug, false, precondAnalysisSourceInfos)
				b.verifier.Decider().Prover().Saturate2(VerifierObj.Config().ProverSaturationTimeouts().AfterContract())

				s1a := s1
				if Evaluator.DebugOn() {
					s1a = b.verifier.StartKeyHeap(s1, "nil", NewEvalExp(body))
				}
				return Evaluator.Eval(s1a, body, silver.Errors.FunctionNotWellformed(function), b.verifier, analysisInfosBody, func(s2 *State, tBody Term, bodyNew rt.Option[silver.Exp], _ Verifier) VerificationResult {
					var debugExp rt.Option[DebugExp]
					if Evaluator.DebugOn() {
						e := silver.NewEqCmp(silver.NewResult(function.Typ(), silver.NoPosition, silver.NoInfo, silver.NoTrafos), body, function.Pos(), function.Info(), function.ErrT())
						eNew := silver.NewEqCmp(silver.NewResult(function.Typ(), silver.NoPosition, silver.NoInfo, silver.NoTrafos), bodyNew.Get(), function.Pos(), function.Info(), function.ErrT())
						debugExp = rt.Some(DebugExpObj.CreateInstance7(e, eNew))
					} else {
						debugExp = rt.None[DebugExp]()
					}
					b.verifier.Decider().Assume2(BuiltinEqualsObj.Apply(rt.T2[Term, Term](data.FormalResult(), tBody)), debugExp, analysisInfosBody)
					s2a := s2
					if Evaluator.DebugOn() {
						tmp := b.verifier.FinishKeyHeap(s2)
						s2a = b.verifier.StartKeyHeap(tmp, b.verifier.GetDebugHeapLabel(tmp, rt.None[Heap]()).GetOrElse(func() string { return "missingFunctionHeap" }), ExhalePost)
					}
					return Consumer.Consumes(s2a, posts, false, func(e silver.Exp) silver.PartialVerificationError {
						return silver.Errors.PostconditionViolated(e, function)
					}, b.verifier, analysisInfosPostcondition, func(s3 *State, _ rt.Option[Term], _ Verifier) VerificationResult {
						recorders = rt.Append(recorders, s3.FunctionRecorder())
						return NewSuccess()
					})
				})
			})
		})
	}

	data.AdvancePhase(recorders)

	return result
}

func (b *FunctionsSupporterBase) EmitAndRecordFunctionAxioms(axioms ...rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) {
    b.requireOrdinarySourceFunctionsSupporter()
	terms := rt.Map1(axioms, func(a rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) Term { return a.F1 })
	b.verifier.Decider().Prover().AssumeAxioms(InsertionOrderedSetObj_Apply4[Term](terms), "Function axioms")
	b.emittedFunctionAxiomsWithInfo = rt.Concat(b.emittedFunctionAxiomsWithInfo, axioms)
}

func (b *FunctionsSupporterBase) generateFunctionSymbolsAfterVerification() []rt.Either[string, Decl] {
    b.requireOrdinarySourceFunctionsSupporter()
	// TODO: It can currently happen that a pTaken macro (see QuantifiedChunkSupporter, def removePermissions)
	//       is recorded as a fresh macro before a snapshot map that is used in the macro definition (body)
	//       is recorded, which will yield a Z3 syntax error (undeclared symbol). To work around this,
	//       macros are declared last. This work-around shouldn't be necessary, though.
	var macroDecls []Decl
	var otherDecls []Decl
	for _, d := range b.functionData.Values() {
		for _, s := range d.GetFreshSymbolsAcrossAllPhases().Iterator() {
			if _, ok := s.(*MacroDecl); ok {
				macroDecls = append(macroDecls, s)
			} else {
				otherDecls = append(otherDecls, s)
			}
		}
	}

	out := []rt.Either[string, Decl]{rt.Left[string, Decl]("Declaring symbols related to program functions (from verification)")}
	for _, d := range otherDecls {
		out = append(out, rt.Right[string, Decl](d))
	}
	for _, d := range macroDecls {
		out = append(out, rt.Right[string, Decl](d))
	}
	return out
}

/* Function supporter generates no additional sorts during verification */
func (b *FunctionsSupporterBase) SortsAfterVerification() []Sort                { b.requireOrdinarySourceFunctionsSupporter(); return b.sortsAfterVerification }
func (b *FunctionsSupporterBase) DeclareSortsAfterVerification(sink ProverLike) { b.requireOrdinarySourceFunctionsSupporter();}

func (b *FunctionsSupporterBase) SymbolsAfterVerification() []Decl { b.requireOrdinarySourceFunctionsSupporter(); return b.symbolsAfterVerification }

func (b *FunctionsSupporterBase) DeclareSymbolsAfterVerification(sink ProverLike) {
    b.requireOrdinarySourceFunctionsSupporter()
	for _, e := range b.generateFunctionSymbolsAfterVerification() {
		if e.IsLeft() {
			sink.Comment(func() string { return e.LeftGet() })
		} else {
			sink.Declare(e.RightGet())
		}
	}

	for _, x := range b.freshVars {
		sink.Declare(ConstDecl.Apply(x))
	}
}

func (b *FunctionsSupporterBase) AxiomsAfterVerification() []Term { b.requireOrdinarySourceFunctionsSupporter(); return b.axiomsAfterVerification }

func (b *FunctionsSupporterBase) EmitAxiomsAfterVerification(sink ProverLike) {
    b.requireOrdinarySourceFunctionsSupporter()
	sink.AssumeAxioms(InsertionOrderedSetObj_Apply4[Term](b.EmittedFunctionAxioms()), "Function axioms")
}

/* Lifetime */

func (b *FunctionsSupporterBase) Start() {if b.sourceFunctionsSupporter!=nil{if b.sourceFunctionsSupporter.base!=b||b.Self()!=b.sourceFunctionsSupporter.self||!sourceFunctionsSupporterKnown(b.sourceFunctionsSupporter.self){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected FunctionsSupporter lifecycle held"})};return};b.requireOrdinarySourceFunctionsSupporter()}

func (b *FunctionsSupporterBase) Reset() {
    b.requireOrdinarySourceFunctionsSupporter()
	b.program = nil
	b.functionData = rt.EmptyMap[string, *FunctionData]()
	b.emittedFunctionAxiomsWithInfo = []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]{}
	b.freshVars = []*Var{}
}

func (b *FunctionsSupporterBase) Stop() {if b.sourceFunctionsSupporter!=nil{if b.sourceFunctionsSupporter.base!=b||b.Self()!=b.sourceFunctionsSupporter.self||!sourceFunctionsSupporterKnown(b.sourceFunctionsSupporter.self){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected FunctionsSupporter lifecycle held"})};return};b.requireOrdinarySourceFunctionsSupporter()}

func (b *FunctionsSupporterBase) self() FunctionsSupporter {
    b.requireOrdinarySourceFunctionsSupporter()
	return b.Self().(FunctionsSupporter)
}

// DefaultFunctionsSupporterT is the object DefaultFunctionsSupporter extends FunctionsSupporter.
type DefaultFunctionsSupporterT struct {
	FunctionsSupporterBase
}

func NewDefaultFunctionsSupporterT(v Verifier) *DefaultFunctionsSupporterT {
	x := &DefaultFunctionsSupporterT{}
	x.InitFunctionsSupporter(x, v)
	return x
}
