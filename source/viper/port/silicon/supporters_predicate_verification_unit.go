// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/PredicateVerificationUnit.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// PredicateData is class PredicateData(predicate)(symbolConvert, triggerSort).
/* Note: Holding a reference to a fixed symbol converter (instead of going
 *       through a verifier) is only safe if the converter is effectively
 *       independent of the verifiers.
 */
type PredicateData struct {
	FunctionRecorderHandlerBase
 sourcePredicateData *sourcePredicateDataOwner
	predicate       *silver.Predicate
	symbolConvert   SymbolConverter
	predContents    rt.Option[PredicateContentsTree]
	params          rt.Option[[]*Var]
	argumentSorts   []Sort
	triggerFunction *Fun
}

func NewPredicateData(predicate *silver.Predicate, symbolConvert SymbolConverter, triggerSort Sort) *PredicateData {
	x := &PredicateData{predicate: predicate, symbolConvert: symbolConvert}
	x.InitFunctionRecorderHandler(x)
	x.predContents = rt.None[PredicateContentsTree]()
	x.params = rt.None[[]*Var]()
	x.argumentSorts = rt.Map1(predicate.FormalArgs(), func(fm silver.AnyLocalVarDecl) Sort {
		return symbolConvert.ToSort(fm.Typ())
	})
	x.triggerFunction = FunObj.Apply2(IdentifierObj.Apply(predicate.Name()+"%trigger"),
		rt.Prepend(triggerSort, x.argumentSorts), Bool)
	return x
}

func (x *PredicateData) Predicate() *silver.Predicate                       { if x.sourcePredicateData!=nil&&!sourcePredicateDataKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PredicateData owner unavailable"})}; return x.predicate }
func (x *PredicateData) PredContents() rt.Option[PredicateContentsTree]     { x.requireOrdinaryPredicateData(); return x.predContents }
func (x *PredicateData) SetPredContents(v rt.Option[PredicateContentsTree]) { x.requireOrdinaryPredicateData(); x.predContents = v }
func (x *PredicateData) Params() rt.Option[[]*Var]                          { x.requireOrdinaryPredicateData(); return x.params }
func (x *PredicateData) SetParams(v rt.Option[[]*Var])                      { x.requireOrdinaryPredicateData(); x.params = v }
func (x *PredicateData) ArgumentSorts() []Sort                              { x.requireOrdinaryPredicateData(); return x.argumentSorts }
func (x *PredicateData) TriggerFunction() *Fun                              { if x.sourcePredicateData!=nil&&!sourcePredicateDataKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source PredicateData owner unavailable"})}; return x.triggerFunction }

type PredicateContentsTree interface {
	Is_PredicateContentsTree()
}

// PredicateBranchNode is case class PredicateBranchNode(cond, condExp, left, right).
type PredicateBranchNode struct {
	cond    Term
	condExp rt.Tuple2[silver.Exp, rt.Option[silver.Exp]]
	left    PredicateContentsTree
	right   PredicateContentsTree
}

func NewPredicateBranchNode(cond Term, condExp rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], left PredicateContentsTree, right PredicateContentsTree) *PredicateBranchNode {
	return &PredicateBranchNode{cond: cond, condExp: condExp, left: left, right: right}
}
func (*PredicateBranchNode) Is_PredicateContentsTree() {}
func (*PredicateBranchNode) ProductPrefix() string     { return "PredicateBranchNode" }
func (x *PredicateBranchNode) ProductElements() []any {
	return []any{x.cond, x.condExp, x.left, x.right}
}
func (x *PredicateBranchNode) Cond() Term              { return x.cond }
func (x *PredicateBranchNode) CondExp() rt.Tuple2[silver.Exp, rt.Option[silver.Exp]] {
	return x.condExp
}
func (x *PredicateBranchNode) Left() PredicateContentsTree  { return x.left }
func (x *PredicateBranchNode) Right() PredicateContentsTree { return x.right }

// PredicateLeafNode is case class PredicateLeafNode(heap, assumptions).
type PredicateLeafNode struct {
	heap        Heap
	assumptions *InsertionOrderedSet[Term]
}

func NewPredicateLeafNode(heap Heap, assumptions *InsertionOrderedSet[Term]) *PredicateLeafNode {
	return &PredicateLeafNode{heap: heap, assumptions: assumptions}
}
func (*PredicateLeafNode) Is_PredicateContentsTree() {}
func (*PredicateLeafNode) ProductPrefix() string     { return "PredicateLeafNode" }
func (x *PredicateLeafNode) ProductElements() []any  { return []any{x.heap, x.assumptions} }
func (x *PredicateLeafNode) Heap() Heap              { return x.heap }
func (x *PredicateLeafNode) Assumptions() *InsertionOrderedSet[Term] {
	return x.assumptions
}

// PredicateVerificationUnit is trait PredicateVerificationUnit
// extends VerifyingPreambleContributor[Sort, Decl, Term, ast.Predicate].
type PredicateVerificationUnit interface {
	VerifyingPreambleContributor[Sort, Decl, Term, *silver.Predicate]
	Is_PredicateVerificationUnit()
	Data() rt.Map[string, *PredicateData]
}

// DefaultPredicateVerificationUnitProvider is trait DefaultPredicateVerificationUnitProvider extends VerifierComponent.
type DefaultPredicateVerificationUnitProvider interface {
	VerifierComponent
	Is_DefaultPredicateVerificationUnitProvider()
	Logger() *logging.Logger
	Decider() Decider
	SymbolConverter() SymbolConverter
	PredicateSupporter() PredicateVerificationUnit
}

// PredicateSupporterObjT is the object predicateSupporter extends PredicateVerificationUnit with StatefulComponent.
type PredicateSupporterObjT struct {
	rt.SelfHolder
 sourcePredicateSupporter *sourcePredicateSupporterOwner
	verifier      Verifier
	predicateData rt.Map[string, *PredicateData]

	sortsAfterAnalysis       []Sort
	axiomsAfterAnalysis      []Term
	sortsAfterVerification   []Sort
	symbolsAfterVerification []Decl
	axiomsAfterVerification  []Term
}

// NewPredicateSupporterObj creates the nested object; Scala has one instance per enclosing verifier.
func NewPredicateSupporterObj(v Verifier) *PredicateSupporterObjT {
	x := &PredicateSupporterObjT{verifier: v}
	x.InitSelf(x)
	x.predicateData = rt.EmptyMap[string, *PredicateData]()
	/* Predicate supporter generates no sorts */
	x.sortsAfterAnalysis = []Sort{}
	/* Predicate supporter generates no axioms */
	x.axiomsAfterAnalysis = []Term{}
	/* Predicate supporter generates no sorts */
	x.sortsAfterVerification = []Sort{}
	// A val in Scala, i.e. evaluated here, once, when predicateData is still empty.
	x.symbolsAfterVerification = []Decl{}
	for _, e := range x.generateFunctionSymbolsAfterVerification() {
		if e.IsRight() {
			x.symbolsAfterVerification = append(x.symbolsAfterVerification, e.RightGet())
		}
	}
	/* Predicate supporter generates no axioms */
	x.axiomsAfterVerification = []Term{}
	return x
}

func (*PredicateSupporterObjT) Is_PredicateVerificationUnit()    {}
func (*PredicateSupporterObjT) Is_PreambleContributor()          {}
func (*PredicateSupporterObjT) Is_VerifyingPreambleContributor() {}
func (*PredicateSupporterObjT) Is_VerificationUnit()             {}

func (x *PredicateSupporterObjT) PredicateData() rt.Map[string, *PredicateData] { x.requireOrdinaryPredicateSupporter();
	return x.predicateData
}
func (x *PredicateSupporterObjT) Data() rt.Map[string, *PredicateData] { x.requireOrdinaryPredicateSupporter(); return x.predicateData }

func (x *PredicateSupporterObjT) Units() []*silver.Predicate { x.requireOrdinaryPredicateSupporter();
	var out []*silver.Predicate
	for _, d := range x.predicateData.Values() {
		out = append(out, d.Predicate())
	}
	return out
}

/* Preamble contribution */

func (x *PredicateSupporterObjT) Analyze(program *silver.Program) { x.requireOrdinaryPredicateSupporter();
	pd := rt.EmptyMap[string, *PredicateData]()
	for _, pred := range program.Predicates() {
		pd = pd.Updated(pred.Name(), NewPredicateData(pred, x.verifier.SymbolConverter(), x.verifier.HeapSupporter().PredicateTriggerSort()))
	}
	x.predicateData = pd
}

/* Predicate supporter generates no sorts */
func (x *PredicateSupporterObjT) SortsAfterAnalysis() []Sort                { x.requireOrdinaryPredicateSupporter(); return x.sortsAfterAnalysis }
func (x *PredicateSupporterObjT) DeclareSortsAfterAnalysis(sink ProverLike) {}

func (x *PredicateSupporterObjT) SymbolsAfterAnalysis() []*Fun { x.requireOrdinaryPredicateSupporter();
	var out []*Fun
	for _, d := range x.predicateData.Values() {
		out = append(out, d.TriggerFunction())
	}
	return out
}

func (x *PredicateSupporterObjT) DeclareSymbolsAfterAnalysis(sink ProverLike) { x.requireOrdinaryPredicateSupporter();
	sink.Comment(func() string { return "Declaring predicate trigger functions" })
	for _, f := range x.SymbolsAfterAnalysis() {
		sink.Declare(FunctionDeclObj.Apply(f))
	}
}

/* Predicate supporter generates no axioms */
func (x *PredicateSupporterObjT) AxiomsAfterAnalysis() []Term { x.requireOrdinaryPredicateSupporter(); return x.axiomsAfterAnalysis }
func (x *PredicateSupporterObjT) EmitAxiomsAfterAnalysis(sink ProverLike) {
}

/* Verification and subsequent preamble contribution */

func (x *PredicateSupporterObjT) Verify(sInit *State, predicate *silver.Predicate) []VerificationResult { x.requireOrdinaryPredicateSupporter();
	x.verifier.Logger().Debug("\n\n" + strings.Repeat("-", 10) + " PREDICATE " + predicate.Name() + strings.Repeat("-", 10) + "\n")
	x.verifier.Decider().Prover().Comment(func() string {
		return fmt.Sprintf("%s %s %s", strings.Repeat("-", 10), predicate.Name(), strings.Repeat("-", 10))
	})

	x.verifier.OpenSymbExLogger(predicate)

	ins := rt.Map1(predicate.FormalArgs(), func(a silver.AnyLocalVarDecl) *silver.LocalVar {
		return a.(*silver.LocalVarDecl).LocalVar()
	})
	snap := UtilsPkg.FreshSnap(Snap, x.verifier)
	argVars := rt.Map1(ins, func(a *silver.LocalVar) rt.Tuple2[*silver.LocalVar, rt.Tuple2[*Var, rt.Option[*silver.LocalVarWithVersion]]] {
		return rt.T2(a, x.verifier.Decider().Fresh4(a))
	})

	var funcRecorder FunctionRecorder
	if !VerifierObj.Config().EnableSimplifiedUnfolds().Apply() {
		funcRecorder = NoopFunctionRecorder
	} else {
		args := []*Var{rt.As[*Var](snap)}
		for _, av := range argVars {
			args = append(args, av.F2.F1)
		}
		funcRecorder = NewActualFunctionRecorder(rt.Right[*FunctionData, rt.Tuple2[*silver.Predicate, []*Var]](rt.T2(predicate, args)),
			rt.EmptyMap[rt.Tuple2[silver.LocationAccess, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]](),
			rt.EmptyMap[rt.Tuple2[*silver.FuncApp, []ExpContext], *InsertionOrderedSet[rt.Tuple2[[]Term, Term]]](),
			InsertionOrderedSetObj_Empty[*SnapshotMapDefinition](), InsertionOrderedSetObj_Empty[*PermMapDefinition](),
			InsertionOrderedSetObj_Empty[*InverseFunctions](), InsertionOrderedSetObj_Empty[rt.Tuple2[*Var, Term]](),
			InsertionOrderedSetObj_Empty[Term](), InsertionOrderedSetObj_Empty[Function](),
			InsertionOrderedSetObj_Empty[Function](), InsertionOrderedSetObj_Empty[*MacroDecl](), 0, []ExpContext{})
	}

	bindings := []rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]{}
	for _, av := range argVars {
		bindings = append(bindings, rt.T2[silver.AbstractLocalVar](av.F1, rt.T2[Term](av.F2.F1, rt.UpOption[silver.Exp](av.F2.F2))))
	}
	s := sInit.Copy(func(c *StateFields) {
		c.g = StoreObj.Apply7(bindings)
		c.h = x.verifier.HeapSupporter().GetEmptyHeap(sInit.Program(), x.verifier, true)
		c.oldHeaps = StateObj.OldHeaps()
		c.functionRecorder = funcRecorder
	})
	s0 := s
	if Producer.DebugOn() {
		s0 = x.verifier.StartKeyHeap(s, "nil", InhalePre)
	}

	err := silver.Errors.PredicateNotWellformed(predicate)

	var branchResults []rt.Tuple4[[]Term, []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], Heap, *InsertionOrderedSet[Term]]

	var result VerificationResult
	if body, ok := predicate.Body().Unpack(); !ok {
		result = NewSuccess()
	} else {
		/*    locallyXXX {
		      magicWandSupporter.checkWandsAreSelfFraming(σ.γ, σ.h, predicate, c)}
		  &&*/
		result = ExecutionFlowController.Locally(s0, x.verifier, func(s1 *State, _ Verifier) VerificationResult {
			return Producer.Produce(s1, UtilsPkg.ToSf(snap), body, err, x.verifier, x.verifier.Decider().DefaultAnalysisInfos(), func(s2 *State, v2 Verifier) VerificationResult {
				branchConds := rt.Reverse(v2.Decider().Pcs().BranchConditions())
				branchCondExps := rt.Reverse(v2.Decider().Pcs().BranchConditionExps())
				rt.Assert(len(branchConds) == len(branchCondExps), nil)
				heap := s2.H()
				assumptions := v2.Decider().Pcs().Assumptions()
				branchResults = append(branchResults, rt.T4[[]Term, []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], Heap, *InsertionOrderedSet[Term]](branchConds, branchCondExps, heap, assumptions))
				funcRecorder = funcRecorder.Merge(s2.FunctionRecorder())
				return NewSuccess()
			})
		})
	}

	overallResult := rt.None[PredicateContentsTree]()
	if _, ok := predicate.Body().Unpack(); ok && !result.IsFatal() && VerifierObj.Config().EnableSimplifiedUnfolds().Apply() {
		overallResult = rt.Some(x.MakePredTree(branchResults))
	}

	pd := x.predicateData.Apply(predicate.Name())
	pd.SetPredContents(overallResult)
	ps := []*Var{rt.As[*Var](snap)}
	for _, av := range argVars {
		ps = append(ps, av.F2.F1)
	}
	pd.SetParams(rt.Some(ps))
	pd.AddRecorders([]FunctionRecorder{funcRecorder}, []Decl{})

	x.verifier.SymbExLog().CloseMemberScope()
	return []VerificationResult{result}
}

func (x *PredicateSupporterObjT) MakePredTree(branches []rt.Tuple4[[]Term, []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], Heap, *InsertionOrderedSet[Term]]) PredicateContentsTree { x.requireOrdinaryPredicateSupporter();
	if len(branches[0].F1) == 0 {
		rt.Assert(len(branches) == 1, nil)
		return NewPredicateLeafNode(branches[0].F3, branches[0].F4)
	}
	branchCond := branches[0].F1[0]
	branchCondExp := branches[0].F2[0]
	var trueBranches, falseBranches []rt.Tuple4[[]Term, []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], Heap, *InsertionOrderedSet[Term]]
	for _, b := range branches {
		if rt.Equal(b.F1[0], branchCond) {
			trueBranches = append(trueBranches, b)
		} else {
			falseBranches = append(falseBranches, b)
		}
	}
	tail := func(bs []rt.Tuple4[[]Term, []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], Heap, *InsertionOrderedSet[Term]]) []rt.Tuple4[[]Term, []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], Heap, *InsertionOrderedSet[Term]] {
		var out []rt.Tuple4[[]Term, []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], Heap, *InsertionOrderedSet[Term]]
		for _, b := range bs {
			out = append(out, rt.T4[[]Term, []rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], Heap, *InsertionOrderedSet[Term]](
				rt.Tail(b.F1), rt.Tail(b.F2), b.F3, b.F4))
		}
		return out
	}
	if len(trueBranches) > 0 && len(falseBranches) > 0 {
		trueTree := x.MakePredTree(tail(trueBranches))
		falseTree := x.MakePredTree(tail(falseBranches))
		return NewPredicateBranchNode(branchCond, branchCondExp, trueTree, falseTree)
	}
	if len(trueBranches) > 0 {
		return x.MakePredTree(tail(trueBranches))
	}
	rt.Assert(len(falseBranches) > 0, nil)
	return x.MakePredTree(tail(falseBranches))
}

/* Predicate supporter generates no sorts */
func (x *PredicateSupporterObjT) SortsAfterVerification() []Sort { x.requireOrdinaryPredicateSupporter(); return x.sortsAfterVerification }
func (x *PredicateSupporterObjT) DeclareSortsAfterVerification(sink ProverLike) {
}

func (x *PredicateSupporterObjT) SymbolsAfterVerification() []Decl { x.requireOrdinaryPredicateSupporter();
	return x.symbolsAfterVerification
}

func (x *PredicateSupporterObjT) DeclareSymbolsAfterVerification(sink ProverLike) { x.requireOrdinaryPredicateSupporter();
	for _, e := range x.generateFunctionSymbolsAfterVerification() {
		if e.IsLeft() {
			sink.Comment(func() string { return e.LeftGet() })
		} else {
			sink.Declare(e.RightGet())
		}
	}
}

func (x *PredicateSupporterObjT) generateFunctionSymbolsAfterVerification() []rt.Either[string, Decl] { x.requireOrdinaryPredicateSupporter();
	// TODO: It can currently happen that a pTaken macro (see QuantifiedChunkSupporter, def removePermissions)
	//       is recorded as a fresh macro before a snapshot map that is used in the macro definition (body)
	//       is recorded, which will yield a Z3 syntax error (undeclared symbol). To work around this,
	//       macros are declared last. This work-around shouldn't be necessary, though.
	var macroDecls, otherDecls []Decl
	for _, d := range x.predicateData.Values() {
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

/* Predicate supporter generates no axioms */
func (x *PredicateSupporterObjT) AxiomsAfterVerification() []Term { x.requireOrdinaryPredicateSupporter(); return x.axiomsAfterVerification }
func (x *PredicateSupporterObjT) EmitAxiomsAfterVerification(sink ProverLike) {
}

/* Lifetime */

func (x *PredicateSupporterObjT) Start() {}

func (x *PredicateSupporterObjT) Reset() { x.requireOrdinaryPredicateSupporter();
	x.predicateData = rt.EmptyMap[string, *PredicateData]()
}

func (x *PredicateSupporterObjT) Stop() {}
