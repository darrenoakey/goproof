// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/decider/Decider.scala

package silicon

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/*
 * Interfaces
 */

// Decider is the trait viper.silicon.decider.Decider.
type Decider interface {
	Is_Decider()
	FunctionDecls() rt.Set[*FunctionDecl]
	MacroDecls() []*MacroDecl
	Prover() Prover
	SetProverOptions(options rt.Map[string, string])
	GetProverOptions() rt.Map[string, string]
	ResetProverOptions()
	CreateProver(proverName string, userArgsString rt.Option[string]) rt.Option[*silver.DependencyNotFoundError]
	Pcs() PathConditionStack
	DebugVariableTypes() rt.Map[string, silver.PType]
	PushScope()
	PopScope()
	CheckSmoke(analysisInfos AnalysisInfos, isAssert bool) bool
	SetCurrentBranchCondition(t Term, te rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], analysisInfos AnalysisInfos)
	SetPathConditionMark() int
	FinishDebugSubExp(description string)
	StartDebugSubExp()
	DebuggerAssume(terms []Term, de DebugExp)
	/** The interface for reporting to the analysis of this run, which does nothing if there is none. */
	AnalysisHooks() AnalysisHooks
	/**
	 * Whether dependencies are recorded for the member currently being verified. Always false if the analysis is not
	 * enabled overall (Config#isDependencyAnalysisEnabled).
	 */
	IsDependencyAnalysisEnabledForMember() bool
	IsPathMarkedInfeasible() bool
	HandleInfeasiblePath(hasAssertions bool, hasAssumptions bool, analysisInfos AnalysisInfos)
	Assume(t Term, e rt.Option[silver.Exp], finalExp rt.Option[silver.Exp], analysisInfos AnalysisInfos)
	Assume2(t Term, debugExp rt.Option[DebugExp], analysisInfos AnalysisInfos)
	Assume3(terms []Term, debugExps rt.Option[[]DebugExp], analysisInfos AnalysisInfos)
	AssumeDefinition(terms []Term, debugExp rt.Option[DebugExp], analysisInfos AnalysisInfos)
	AssumeDefinition2(t Term, debugExp rt.Option[DebugExp], analysisInfos AnalysisInfos)
	Assume4(terms []Term, debugExp rt.Option[DebugExp], enforceAssumption bool, analysisInfos AnalysisInfos)
	Check(t Term, timeout int, analysisInfos AnalysisInfos) bool
	/** Like `check`, but also returns the id of the dependency analysis node of a successful check, if there is one. */
	CheckWithNodeId(t Term, timeout int, analysisInfos AnalysisInfos) rt.Tuple2[bool, rt.Option[int]]
	/* TODO: Consider changing assert such that
	 *         1. It passes State and Operations to the continuation
	 *         2. The implementation reacts to a failing assertion by e.g. a state consolidation
	 */
	Assert(t Term, analysisInfos AnalysisInfos, Q func(bool) VerificationResult) VerificationResult
	Assert2(t Term, analysisInfos AnalysisInfos, timeout rt.Option[int], Q func(bool) VerificationResult) VerificationResult
	Fresh(id string, sort_ Sort, ptype rt.Option[silver.PType]) *Var
	Fresh2(id string, argSorts []Sort, resultSort Sort) Function
	FreshMacro(id string, formalArgs []*Var, body Term) *MacroDecl
	Fresh3(sort_ Sort, pType rt.Option[silver.PType]) *Var
	Fresh4(v silver.AbstractLocalVar) rt.Tuple2[*Var, rt.Option[*silver.LocalVarWithVersion]]
	FreshARP(id string) rt.Tuple3[*Var, Term, rt.Option[*silver.LocalVarWithVersion]]
	AppliedFresh(id string, sort_ Sort, appliedArgs []Term) *App
	CreateAlias(t Term, s *State) Term
	GenerateModel()
	GetModel() *silver.Model
	ClearModel()
	HasModel() bool
	IsModelValid() bool
	/* [BRANCH-PARALLELISATION] */
	// HashSets lead to non-deterministic order, but branch parallelization leads to highly non-deterministic prover
	// states anyway (and Scala does not seem to have efficient order-preserving sets). ListSets are significantly
	// slower, so this tradeoff seems worth it.
	FreshFunctions() rt.Set[*FunctionDecl]
	FreshMacros() []*MacroDecl
	DeclareAndRecordAsFreshFunctions(functions rt.Set[*FunctionDecl])
	DeclareAndRecordAsFreshMacros(functions []*MacroDecl)
	SetPcs(other PathConditionStack)
	Statistics() rt.Map[string, string]
	HandleFailedAssertion(failedAssertion Term, e rt.Option[silver.Exp], finalExp rt.Option[silver.Exp], analysisInfos AnalysisInfos, assumeFailedAssertion bool)
	DefaultAnalysisInfos() AnalysisInfos
}

/*
 * Implementations
 */

// DefaultDeciderProvider is the trait viper.silicon.decider.DefaultDeciderProvider.
type DefaultDeciderProvider interface {
	VerifierComponent
	Is_DefaultDeciderProvider()
	DebugMode() bool
	Logger() *logging.Logger
	SymbolConverter() SymbolConverter
	TermConverter() *TermToSMTLib2Converter
	/* TODO: Bad design: this decider chooses which prover to instantiate,
	 *       but relies on another component to provide a suitable TermConverter
	 */
	IdentifierFactory() IdentifierFactory
	Decider() Decider // always an AbstractDecider; Go keeps the signature of the root declaration in Verifier
}

// DefaultDeciderProviderBase holds the concrete member `decider` of the trait DefaultDeciderProvider.
type DefaultDeciderProviderBase struct {
    sourceDeciderWitness *sourceDefaultDeciderWitness
	rt.SelfHolder
	self_        DefaultDeciderProvider
	decider      AbstractDecider
	deciderReady bool
}

func (b *DefaultDeciderProviderBase) InitDefaultDeciderProvider(self DefaultDeciderProvider) {
    if b.sourceDeciderWitness!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Decider provider native reinit held"})}
	b.InitSelf(self)
	b.self_ = self
}

func (*DefaultDeciderProviderBase) Is_DefaultDeciderProvider() {}

// Decider is the overridable `def decider: AbstractDecider = DefaultDecider`.
func (b *DefaultDeciderProviderBase) Decider() Decider {
    if b.sourceDeciderWitness!=nil{x,k:=sourceDefaultDeciderModule(b,b.sourceDeciderWitness);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DefaultDecider module held"})};return x}
	if !b.deciderReady {
		b.decider = NewDefaultDeciderT(b.self_)
		b.deciderReady = true
	}
	return b.decider
}

// DefaultDeciderT is the per-instance object DefaultDeciderProvider.DefaultDecider of Scala.
type DefaultDeciderT struct {
	AbstractDeciderBase
}

func NewDefaultDeciderT(provider DefaultDeciderProvider) *DefaultDeciderT {
    sourceDeciderProviderNativeGuard(provider)
	x := &DefaultDeciderT{}
	x.InitAbstractDecider(x, provider)
	return x
}

func (*DefaultDeciderT) Is_AbstractDecider() {}

func (d *DefaultDeciderT) GetProver(prover string) Prover {
    if d.sourceDecider!=nil{x,k:=sourceDefaultDeciderGetProver(d,prover);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source selected Decider prover factory held"})};return x}
	switch prover {
	case Z3ProverStdIOObj.Name():
		return NewZ3ProverStdIO(d.verifier.UniqueId(), d.verifier.TermConverter(), d.verifier.IdentifierFactory(), d.verifier.Reporter())
	case Cvc5ProverStdIOObj.Name():
		return NewCvc5ProverStdIO(d.verifier.UniqueId(), d.verifier.TermConverter(), d.verifier.IdentifierFactory(), d.verifier.Reporter())
	case Z3ProverAPIObj.Name():
		return NewZ3ProverAPI(d.verifier.UniqueId(), NewTermToZ3APIConverter(), d.verifier.IdentifierFactory(), d.verifier.Reporter(), d.verifier.TriggerGenerator())
	default:
		msg1 := "Unknown prover '" + prover + "' provided. Defaulting to " + Z3ProverStdIOObj.Name() + "."
		d.verifier.Logger().Warn(msg1)
		return d.GetProver(Z3ProverStdIOObj.Name())
	}
}

// AbstractDecider is the trait DefaultDeciderProvider.AbstractDecider.
type AbstractDecider interface {
	Decider
	silver.StatefulComponent
	Is_AbstractDecider()
	Prover_() Prover
	SetProver_(p Prover)
	PathConditions() PathConditionStack
	SetPathConditionsState(p PathConditionStack)
	SetDebugVariableTypes(v rt.Map[string, silver.PType])
	GetProver(prover string) Prover
	AddDebugExp(e DebugExp)
	Assume5(assumptions *InsertionOrderedSet[rt.Tuple2[Term, rt.Option[DebugExp]]], enforceAssumption bool, isDefinition bool, analysisInfos AnalysisInfos)
	AssumeWithoutSmokeChecks(terms *InsertionOrderedSet[Term], analysisInfos AnalysisInfos, isDefinition bool)
	AssumeWithoutSmokeChecksInternal(terms *InsertionOrderedSet[Term], isDefinition bool, nodeIds func(Term) rt.Option[int], proverAssume func(Term))
	CheckSmokeInternal(isAssert bool) bool
	FailedAssertionInfos(analysisInfos AnalysisInfos) AnalysisInfos
	DeciderAssertInternal(t Term, timeout rt.Option[int], analysisInfos AnalysisInfos, isCheck bool) rt.Tuple2[bool, rt.Option[int]]
	IsKnownToBeTrue(t Term) bool
	ProverAssert(t Term, timeout rt.Option[int], invokeProver func() bool) bool
}

// AbstractDeciderBase holds the state and the concrete members of the trait AbstractDecider.
type AbstractDeciderBase struct {
    sourceDecider *sourceDefaultDeciderOwner
	rt.SelfHolder
	self_    AbstractDecider
	verifier DefaultDeciderProvider // the enclosing instance, i.e. the self-type `this: Verifier =>`

	prover_                 Prover
	pathConditions          PathConditionStack
	declaredFreshFunctions  rt.Set[*FunctionDecl]
	declaredFreshMacros     []*MacroDecl
	declaredFreshMacroNames rt.Set[string]
	proverOptions           rt.Map[string, string]
	proverResetOptions      rt.Map[string, string]
    sourceOptionOwner *sourceDeciderOptionOwner
	debuggerAssumedTerms    *rt.MutSet[Term]
	debugVariableTypes_     rt.Map[string, silver.PType]
}

func (b *AbstractDeciderBase) InitAbstractDecider(self AbstractDecider, verifier DefaultDeciderProvider) { b.requireOrdinarySourceDecider();
    b.initAbstractDecider(self,verifier,false)
}

func (b *AbstractDeciderBase) initAbstractDecider(self AbstractDecider, verifier DefaultDeciderProvider, sourceOptions bool) { b.requireOrdinarySourceDecider();sourceDeciderProviderNativeGuard(verifier);
	b.InitSelf(self)
	b.self_ = self
	b.verifier = verifier
	b.declaredFreshFunctions = rt.EmptySet[*FunctionDecl]()
	b.declaredFreshMacros = []*MacroDecl{}
	b.declaredFreshMacroNames = rt.EmptySet[string]()
    if sourceOptions{
        b.sourceOptionOwner=newSourceDeciderOptionOwner(b)
    }else{
	b.proverOptions = rt.EmptyMap[string, string]()
	b.proverResetOptions = rt.EmptyMap[string, string]()
    }
	b.debuggerAssumedTerms = rt.NewMutSet[Term]()
	b.debugVariableTypes_ = rt.EmptyMap[string, silver.PType]()
}

func (*AbstractDeciderBase) Is_Decider()         {}
func (*AbstractDeciderBase) Is_AbstractDecider() {}

func (b *AbstractDeciderBase) Prover_() Prover { b.requireOrdinarySourceDecider(); return b.prover_ }

func (b *AbstractDeciderBase) SetProver_(p Prover) { b.requireOrdinarySourceDecider(); b.prover_ = p }

func (b *AbstractDeciderBase) PathConditions() PathConditionStack { if b.sourceDecider!=nil{_,k:=b.sourceDeciderSelectedSelf();if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected source Decider path conditions held"})};return b.pathConditions};b.requireOrdinarySourceDecider();return b.pathConditions }

func (b *AbstractDeciderBase) SetPathConditionsState(p PathConditionStack) { b.requireOrdinarySourceDecider(); b.pathConditions = p }

func (b *AbstractDeciderBase) FunctionDecls() rt.Set[*FunctionDecl] { b.requireOrdinarySourceDecider(); return b.declaredFreshFunctions }

func (b *AbstractDeciderBase) MacroDecls() []*MacroDecl { b.requireOrdinarySourceDecider(); return b.declaredFreshMacros }

func (b *AbstractDeciderBase) Prover() Prover {if b.sourceDecider!=nil{x,k:=b.sourceDeciderSelectedSelf();if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Decider prover owner held"})};return x.prover_};return b.prover_}

func (b *AbstractDeciderBase) Pcs() PathConditionStack { if b.sourceDecider!=nil{return b.PathConditions()};b.requireOrdinarySourceDecider();return b.pathConditions }

func (b *AbstractDeciderBase) DebugVariableTypes() rt.Map[string, silver.PType] { b.requireOrdinarySourceDecider();
	return b.debugVariableTypes_
}

func (b *AbstractDeciderBase) SetDebugVariableTypes(v rt.Map[string, silver.PType]) { b.requireOrdinarySourceDecider();
	b.debugVariableTypes_ = v
}

func (b *AbstractDeciderBase) DefaultAnalysisInfos() AnalysisInfos { b.requireOrdinarySourceDecider(); return NoopAnalysisInfos }

func (b *AbstractDeciderBase) AnalysisHooks() AnalysisHooks { b.requireOrdinarySourceDecider(); NoAnalysisHooks.AnalysisHooksBase.requireOrdinaryNoAnalysisHooks(); return NoAnalysisHooks }

func (b *AbstractDeciderBase) IsDependencyAnalysisEnabledForMember() bool { b.requireOrdinarySourceDecider(); return false }

func (b *AbstractDeciderBase) SetPcs(other PathConditionStack) { b.requireOrdinarySourceDecider();
	/* [BRANCH-PARALLELISATION] */
	b.pathConditions = other
	for b.prover_.PushPopScopeDepth() > 1 {
		b.prover_.Pop(1)
	}
	// TODO: Change interface to make the cast unnecessary?
	layeredStack := rt.As[*LayeredPathConditionStack](other)
	layers := layeredStack.Layers()
	for i := len(layers) - 1; i >= 0; i-- {
		l := layers[i]
		for _, a := range l.Assumptions().Iterator() {
			b.prover_.Assume(a)
		}
		b.prover_.Push(1, VerifierObj.Config().PushTimeout().ToOption())
	}
}

func (b *AbstractDeciderBase) GetProver(prover string) Prover { b.requireOrdinarySourceDecider(); return b.self_.GetProver(prover) }

func (b *AbstractDeciderBase) CreateProver(proverName string, userArgsString rt.Option[string]) rt.Option[*silver.DependencyNotFoundError] { b.requireOrdinarySourceDecider();
	b.prover_ = b.self_.GetProver(proverName)

	b.prover_.Start2(userArgsString) /* Cannot query prover version otherwise */

	proverVersion := b.prover_.Version()
	// One can pass some options. This allows to check whether they have been received.

	var path any
	switch pio := b.prover_.(type) {
	case ProverStdIO:
		path = pio.(interface{ ProverPath() *rt.Path }).ProverPath()
	default:
		path = "No Path"
	}
	msg := "Using " + b.prover_.Name() + " " + rt.Str(proverVersion) + " located at " + rt.Str(path)
	b.verifier.Reporter().Report(silver.NewConfigurationConfirmation(msg))
	b.verifier.Logger().Debug(msg)

	if proverVersion.Lt(b.prover_.MinVersion()) {
		msg1 := "Expected at least " + b.prover_.Name() + " version " + b.prover_.MinVersion().Version() + ", but found " + rt.Str(proverVersion)
		b.verifier.Reporter().Report(silver.NewInternalWarningMessage(msg1))
		b.verifier.Logger().Warn(msg1)
	}

	if b.prover_.MaxVersion().Fold(func() bool { return false }, func(v *Version) bool { return v.Lt(proverVersion) }) {
		msg1 := "Silicon might not work with " + b.prover_.Name() + " version " + rt.Str(proverVersion) + ", consider using " + rt.Str(b.prover_.MaxVersion().Get())
		b.verifier.Reporter().Report(silver.NewInternalWarningMessage(msg1))
		b.verifier.Logger().Warn(msg1)
	}

	return rt.None[*silver.DependencyNotFoundError]()
}

func (b *AbstractDeciderBase) SetProverOptions(options rt.Map[string, string]) { b.requireOrdinarySourceDecider();
    b.requireOrdinaryOptionOwner()
	b.proverOptions = b.proverOptions.PlusPlus(options)
	resetOptions := rt.EmptyMap[string, string]()
	for _, e := range b.proverOptions.Entries() {
		resetOptions = resetOptions.Updated(e.F1, b.prover_.SetOption(e.F1, e.F2))
	}
	b.proverResetOptions = resetOptions.PlusPlus(b.proverResetOptions)
}

func (b *AbstractDeciderBase) GetProverOptions() rt.Map[string, string] { b.requireOrdinarySourceDecider(); b.requireOrdinaryOptionOwner(); return b.proverOptions }

func (b *AbstractDeciderBase) ResetProverOptions() { if b.sourceDecider!=nil{x,k:=b.sourceDeciderSelectedSelf();if !k||!sourceDefaultDeciderResetProverOptions(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected Decider reset options held"})};return};b.requireOrdinarySourceDecider();
    b.requireOrdinaryOptionOwner()
	for _, e := range b.proverResetOptions.Entries() {
		b.prover_.SetOption(e.F1, e.F2)
	}
	b.proverResetOptions = rt.EmptyMap[string, string]()
	b.proverOptions = rt.EmptyMap[string, string]()
}

/* Life cycle */

// emptyFreshFunctions is `if (Verifier.config.parallelizeBranches()) HashSet.empty else InsertionOrderedSet.empty`.
// rt.Set keeps the insertion order, hence it stands for both.
func (b *AbstractDeciderBase) emptyFreshFunctions() rt.Set[*FunctionDecl] { b.requireOrdinarySourceDecider();
	return rt.EmptySet[*FunctionDecl]()
}

func (b *AbstractDeciderBase) Start() { if b.sourceDecider!=nil{x,k:=b.sourceDeciderSelectedSelf();if !k||!sourceDefaultDeciderStart(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected source Decider start held"})};return};b.requireOrdinarySourceDecider();
    b.requireOrdinaryOptionOwner()
	b.pathConditions = NewLayeredPathConditionStack()
	b.declaredFreshFunctions = b.emptyFreshFunctions() /* [BRANCH-PARALLELISATION] */
	b.declaredFreshMacros = []*MacroDecl{}
	b.declaredFreshMacroNames = rt.EmptySet[string]()
	b.self_.CreateProver(VerifierObj.Config().Prover().Apply(), VerifierObj.Config().ProverArgs())
}

func (b *AbstractDeciderBase) Reset() { b.requireOrdinarySourceDecider();
    b.requireOrdinaryOptionOwner()
	b.prover_.Reset()
	b.pathConditions = NewLayeredPathConditionStack()
	b.declaredFreshFunctions = b.emptyFreshFunctions() /* [BRANCH-PARALLELISATION] */
	b.declaredFreshMacros = []*MacroDecl{}
	b.declaredFreshMacroNames = rt.EmptySet[string]()
	b.proverOptions = rt.EmptyMap[string, string]()
}

func (b *AbstractDeciderBase) Stop() { if b.sourceDecider!=nil{x,k:=b.sourceDeciderSelectedSelf();if !k||!sourceDefaultDeciderStop(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected source Decider stop held"})};return};b.requireOrdinarySourceDecider();
    b.requireOrdinaryOptionOwner()
	if b.prover_ != nil {
		b.prover_.Stop()
	}
}

/* Assumption scope handling */

func (b *AbstractDeciderBase) PushScope() { b.requireOrdinarySourceDecider();
	//val commentRecord = new CommentRecord("push", null, null)
	//val sepIdentifier = symbExLog.openScope(commentRecord)
	b.pathConditions.PushScope()
	b.prover_.Push(1, VerifierObj.Config().PushTimeout().ToOption())
	//symbExLog.closeScope(sepIdentifier)
}

func (b *AbstractDeciderBase) PopScope() { b.requireOrdinarySourceDecider();
	//val commentRecord = new CommentRecord("pop", null, null)
	//val sepIdentifier = symbExLog.openScope(commentRecord)
	b.prover_.Pop(1)
	b.pathConditions.PopScope()
	//symbExLog.closeScope(sepIdentifier)
}

func (b *AbstractDeciderBase) SetCurrentBranchCondition(t Term, te rt.Tuple2[silver.Exp, rt.Option[silver.Exp]], analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
	if !b.self_.IsPathMarkedInfeasible() {
		b.pathConditions.SetCurrentBranchCondition(t, te)
		var e rt.Option[silver.Exp]
		if te.F2.IsDefined() {
			e = rt.Some(te.F1)
		} else {
			e = rt.None[silver.Exp]()
		}
		b.self_.Assume(t, e, te.F2, analysisInfos)
	}
}

func (b *AbstractDeciderBase) SetPathConditionMark() int { b.requireOrdinarySourceDecider(); return b.pathConditions.Mark() }

/* Assuming facts */

func (b *AbstractDeciderBase) StartDebugSubExp() { b.requireOrdinarySourceDecider();
	if b.verifier.DebugMode() {
		b.pathConditions.StartDebugSubExp()
	}
}

func (b *AbstractDeciderBase) FinishDebugSubExp(description string) { b.requireOrdinarySourceDecider();
	if b.verifier.DebugMode() {
		b.pathConditions.FinishDebugSubExp(description)
	}
}

func (b *AbstractDeciderBase) IsPathMarkedInfeasible() bool { b.requireOrdinarySourceDecider();
	return VerifierObj.Config().AnalyzeInfeasiblePaths() && b.pathConditions.IsPathMarkedInfeasible()
}

/**
 * Called by [[viper.silicon.rules.InfeasiblePath.canPathBeSkipped]] when a rule skips its usual work because the
 * current path is known to be infeasible, in order to record what the rule would have contributed to the analysis.
 * Does nothing here since infeasible paths are only handled if the dependency analysis is enabled; see
 * DependencyAnalysisAwareDecider.
 */
func (b *AbstractDeciderBase) HandleInfeasiblePath(hasAssertions bool, hasAssumptions bool, analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
}

func (b *AbstractDeciderBase) AddDebugExp(e DebugExp) { b.requireOrdinarySourceDecider();
	if b.verifier.DebugMode() {
		b.pathConditions.AddDebugExp(e)
	}
}

/* Asserting facts */

func (b *AbstractDeciderBase) CheckSmoke(analysisInfos AnalysisInfos, isAssert bool) bool { b.requireOrdinarySourceDecider();
	return b.self_.CheckSmokeInternal(isAssert)
}

func (b *AbstractDeciderBase) CheckSmokeInternal(isAssert bool) bool { b.requireOrdinarySourceDecider();
	var timeout rt.Option[int]
	if isAssert {
		timeout = VerifierObj.Config().AssertTimeout().ToOption()
	} else {
		timeout = VerifierObj.Config().CheckTimeout().ToOption()
	}
	result := b.prover_.Check(timeout) == Unsat
	if result {
		b.pathConditions.MarkPathInfeasible(true)
	}
	return result
}

func (b *AbstractDeciderBase) HandleFailedAssertion(failedAssertion Term, e rt.Option[silver.Exp], finalExp rt.Option[silver.Exp], analysisInfos AnalysisInfos, assumeFailedAssertion bool) { b.requireOrdinarySourceDecider();
	if assumeFailedAssertion {
		b.self_.Assume(failedAssertion, e, finalExp, b.self_.FailedAssertionInfos(analysisInfos))
		if _, ok := failedAssertion.(*FalseObjT); ok {
			b.self_.CheckSmoke(analysisInfos, false)
		}
	}
}

/* The infos to use when a failed assertion is subsequently assumed. */
func (b *AbstractDeciderBase) FailedAssertionInfos(analysisInfos AnalysisInfos) AnalysisInfos { b.requireOrdinarySourceDecider();
	return analysisInfos
}

func (b *AbstractDeciderBase) Check(t Term, timeout int, analysisInfos AnalysisInfos) bool { b.requireOrdinarySourceDecider();
	return b.self_.CheckWithNodeId(t, timeout, analysisInfos).F1
}

func (b *AbstractDeciderBase) CheckWithNodeId(t Term, timeout int, analysisInfos AnalysisInfos) rt.Tuple2[bool, rt.Option[int]] { b.requireOrdinarySourceDecider();
	return b.deciderAssert(t, analysisInfos, rt.Some(timeout), true)
}

func (b *AbstractDeciderBase) Assert(t Term, analysisInfos AnalysisInfos, Q func(bool) VerificationResult) VerificationResult { b.requireOrdinarySourceDecider();
	return b.self_.Assert2(t, analysisInfos, VerifierObj.Config().AssertTimeout().ToOption(), Q)
}

func (b *AbstractDeciderBase) Assert2(t Term, analysisInfos AnalysisInfos, timeout rt.Option[int], Q func(bool) VerificationResult) VerificationResult { b.requireOrdinarySourceDecider();
	success := b.deciderAssert(t, analysisInfos, timeout, false).F1

	// If the SMT query was not successful, store it (possibly "overwriting"
	// any previously saved query), otherwise discard any query we had saved
	// previously (it did not cause a verification failure) and ignore the
	// current one, because it cannot cause a verification error.
	if success {
		b.verifier.SymbExLog().DiscardSMTQuery()
	} else {
		b.verifier.SymbExLog().SetSMTQuery(t)
	}

	return Q(success)
}

func (b *AbstractDeciderBase) deciderAssert(t Term, analysisInfos AnalysisInfos, timeout rt.Option[int], isCheck bool) rt.Tuple2[bool, rt.Option[int]] { b.requireOrdinarySourceDecider();
	assertRecord := NewDeciderAssertRecord(t, timeout)
	sepIdentifier := b.verifier.SymbExLog().OpenScope(assertRecord)

	var result rt.Tuple2[bool, rt.Option[int]]
	if b.self_.IsKnownToBeTrue(t) {
		result = rt.T2(true, rt.None[int]())
	} else {
		result = b.self_.DeciderAssertInternal(t, timeout, analysisInfos, isCheck)
	}

	b.verifier.SymbExLog().CloseScope(sepIdentifier)
	return result
}

func (b *AbstractDeciderBase) DeciderAssertInternal(t Term, timeout rt.Option[int], analysisInfos AnalysisInfos, isCheck bool) rt.Tuple2[bool, rt.Option[int]] { b.requireOrdinarySourceDecider();
	return rt.T2(b.self_.ProverAssert(t, timeout, func() bool { return b.prover_.Assert(t, timeout) }), rt.None[int]())
}

func (b *AbstractDeciderBase) IsKnownToBeTrue(t Term) bool { b.requireOrdinarySourceDecider();
	if _, ok := t.(*TrueObjT); ok {
		return true
	}
	// case eq: BuiltinEquals => eq.p0 == eq.p1 /* WARNING: Blocking trivial equalities might hinder axiom triggering. */
	if b.self_.Pcs().Assumptions().Contains(t) {
		return true
	}
	if q, ok := t.(*Quantification); ok && rt.Equal(q.Body(), TrueObj) {
		return true
	}
	if and, ok := t.(*And); ok {
		for _, t1 := range and.Ts() {
			if !b.self_.IsKnownToBeTrue(t1) {
				return false
			}
		}
		return true
	}
	return false
}

func (b *AbstractDeciderBase) ProverAssert(t Term, timeout rt.Option[int], invokeProver func() bool) bool { b.requireOrdinarySourceDecider();
	assertRecord := NewProverAssertRecord(t, timeout)
	sepIdentifier := b.verifier.SymbExLog().OpenScope(assertRecord)

	result := b.self_.IsPathMarkedInfeasible() || invokeProver()

	b.verifier.SymbExLog().WhenEnabled(func() {
		assertRecord.SetStatistics(rt.Some(b.verifier.SymbExLog().DeltaStatistics(b.prover_.Statistics())))
	})

	b.verifier.SymbExLog().CloseScope(sepIdentifier)

	return result
}

/* Fresh symbols */

func (b *AbstractDeciderBase) Fresh2(id string, argSorts []Sort, resultSort Sort) Function { b.requireOrdinarySourceDecider();
	return AbstractDecider_Prover_fresh[*Fun](b, id, argSorts, resultSort, false)
}

func (b *AbstractDeciderBase) Fresh(id string, sort_ Sort, ptype rt.Option[silver.PType]) *Var { b.requireOrdinarySourceDecider();
	term := AbstractDecider_Prover_fresh[*Var](b, id, []Sort{}, sort_, false)
	if b.verifier.DebugMode() {
		b.SetDebugVariableTypes(b.DebugVariableTypes().Updated(term.Id().Name(), ptype.Get()))
	}
	return term
}

func (b *AbstractDeciderBase) Fresh3(sort_ Sort, ptype rt.Option[silver.PType]) *Var { b.requireOrdinarySourceDecider();
	term := AbstractDecider_Prover_fresh[*Var](b, "$t", []Sort{}, sort_, false)
	if b.verifier.DebugMode() {
		b.SetDebugVariableTypes(b.DebugVariableTypes().Updated(term.Id().Name(), ptype.Get()))
	}
	return term
}

func (b *AbstractDeciderBase) Fresh4(v silver.AbstractLocalVar) rt.Tuple2[*Var, rt.Option[*silver.LocalVarWithVersion]] { b.requireOrdinarySourceDecider();
	withExp := b.verifier.DebugMode()
	term := b.self_.Fresh(v.Name(), b.verifier.SymbolConverter().ToSort(v.Typ()), OptionWhenDeciderDecider(withExp, func() silver.PType { return Ast.ExtractPTypeFromExp(v) }))
	var lv rt.Option[*silver.LocalVarWithVersion]
	if withExp {
		lv = rt.Some(silver.NewLocalVarWithVersion(Ast.SimplifyVariableName(term.Id().Name()), v.Typ(), v.Pos(), v.Info(), v.ErrT()))
	} else {
		lv = rt.None[*silver.LocalVarWithVersion]()
	}
	return rt.T2(term, lv)
}

func (b *AbstractDeciderBase) FreshARP(id string) rt.Tuple3[*Var, Term, rt.Option[*silver.LocalVarWithVersion]] { b.requireOrdinarySourceDecider();
	permVar := AbstractDecider_Prover_fresh[*Var](b, id, []Sort{}, Perm, true)
	permVarConstraints := IsReadPermVarObj.Apply(permVar)
	if b.verifier.DebugMode() {
		b.SetDebugVariableTypes(b.DebugVariableTypes().Updated(permVar.Id().Name(), silver.NewPPrimitiv[*silver.PermObjT](silver.NewPReserved(silver.PermObj, rt.T2[silver.Position, silver.Position](silver.NoPosition, silver.NoPosition)), rt.T2[silver.Position, silver.Position](silver.NoPosition, silver.NoPosition))))
	}
	var lv rt.Option[*silver.LocalVarWithVersion]
	if b.verifier.DebugMode() {
		lv = rt.Some(silver.NewLocalVarWithVersion(Ast.SimplifyVariableName(permVar.Id().Name()), silver.Perm, silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	} else {
		lv = rt.None[*silver.LocalVarWithVersion]()
	}
	return rt.T3[*Var, Term, rt.Option[*silver.LocalVarWithVersion]](permVar, permVarConstraints, lv)
}

func (b *AbstractDeciderBase) FreshMacro(id string, formalArgs []*Var, body Term) *MacroDecl { b.requireOrdinarySourceDecider();
	name := b.verifier.IdentifierFactory().Fresh(id)
	macroDecl := MacroDeclObj.Apply(rt.T3(name, formalArgs, body))

	b.prover_.Declare(macroDecl)

	b.declaredFreshMacros = rt.Append(b.declaredFreshMacros, macroDecl) /* [BRANCH-PARALLELISATION] */
	b.declaredFreshMacroNames = b.declaredFreshMacroNames.Plus(name.Name())

	return macroDecl
}

func (b *AbstractDeciderBase) AppliedFresh(id string, sort_ Sort, appliedArgs []Term) *App { b.requireOrdinarySourceDecider();
	appliedSorts := rt.Map1(appliedArgs, func(t Term) Sort { return t.Sort() })
	func_ := b.self_.Fresh2(id, appliedSorts, sort_)

	return AppObj.Apply2(func_, appliedArgs)
}

// AbstractDecider_Prover_fresh is `private def prover_fresh[F <: Function : ClassTag]`; F is the pointer type of the wanted class.
func AbstractDecider_Prover_fresh[F Function](b *AbstractDeciderBase, id string, argSorts []Sort, resultSort Sort, isARP bool) F {
    b.requireOrdinarySourceDecider()
	//      context.bookkeeper.freshSymbols += 1

	proverFun := b.prover_.Fresh(id, argSorts, resultSort)

	var fun F
	if f, ok := proverFun.(F); ok {
		fun = f
	} else {
		var destClass F
		switch any(destClass).(type) {
		case *Var:
			rt.Assert(len(proverFun.ArgSorts()) == 0, func() string { return "assertion failed" })
			fun = any(VarObj.Apply(rt.T3(proverFun.Id(), proverFun.ResultSort(), isARP))).(F)
		case *Fun:
			fun = rt.As[F](proverFun)
		case *DomainFun:
			fun = any(DomainFunObj.Apply2(proverFun.Id(), proverFun.ArgSorts(), proverFun.ResultSort())).(F)
		case *HeapDepFun:
			fun = any(HeapDepFunObj.Apply2(proverFun.Id(), proverFun.ArgSorts(), proverFun.ResultSort())).(F)
		default:
			panic(rt.NewMatchError(destClass))
		}
	}

	decl := FunctionDeclObj.Apply(fun)
	b.declaredFreshFunctions = b.declaredFreshFunctions.Plus(decl) /* [BRANCH-PARALLELISATION] */

	return fun
}

func (b *AbstractDeciderBase) CreateAlias(t Term, s *State) Term { b.requireOrdinarySourceDecider();
	/* No aliases are introduced while a wand is being packaged (packagingWandSnapshots
	 * is non-empty): terms may then contain the wand's snapshot root, which ends up as a
	 * quantified variable in the MWSF definition. A macro whose body mentions the root
	 * would refer to the global constant rather than the bound variable. */
	if hvr, ok := t.(HasVarRepr); ok && hvr.VarRepr().IsEmpty() && len(s.QuantifiedVariables()) == 0 && len(s.PackagingWandSnapshots()) == 0 && s.IsMethodVerification() {
		md := b.self_.FreshMacro("tmpTerm", []*Var{}, t)
		mcr := MacroObj.Apply(rt.T3(md.Id(), []Sort{}, md.Body().Sort()))
		hvr.SetVarRepr(rt.Some(AppObj.Apply2(mcr, []Term{})))
		return t
	}
	return t
}

/* [BRANCH-PARALLELISATION] */
func (b *AbstractDeciderBase) FreshFunctions() rt.Set[*FunctionDecl] { b.requireOrdinarySourceDecider();
	return b.declaredFreshFunctions
}

func (b *AbstractDeciderBase) FreshMacros() []*MacroDecl { b.requireOrdinarySourceDecider(); return b.declaredFreshMacros }

func (b *AbstractDeciderBase) DeclareAndRecordAsFreshFunctions(functions rt.Set[*FunctionDecl]) { b.requireOrdinarySourceDecider();
	for _, f := range functions.ToSeq() {
		if !b.declaredFreshFunctions.Contains(f) {
			b.prover_.Declare(f)
			b.declaredFreshFunctions = b.declaredFreshFunctions.Plus(f)
		}
	}
}

func (b *AbstractDeciderBase) DeclareAndRecordAsFreshMacros(macros []*MacroDecl) { b.requireOrdinarySourceDecider();
	for _, m := range macros {
		if !b.declaredFreshMacroNames.Contains(m.Id().Name()) {
			b.prover_.Declare(m)
			b.declaredFreshMacros = rt.Append(b.declaredFreshMacros, m)
			b.declaredFreshMacroNames = b.declaredFreshMacroNames.Plus(m.Id().Name())
		}
	}
}

/* Misc */

func (b *AbstractDeciderBase) Statistics() rt.Map[string, string] { b.requireOrdinarySourceDecider(); return b.prover_.Statistics() }

func (b *AbstractDeciderBase) GenerateModel() { b.requireOrdinarySourceDecider();
	timeout := VerifierObj.Config().AssertTimeout().ToOption()
	b.self_.ProverAssert(FalseObj, timeout, func() bool { return b.prover_.Assert(FalseObj, timeout) })
}

func (b *AbstractDeciderBase) GetModel() *silver.Model { b.requireOrdinarySourceDecider(); return b.prover_.GetModel() }

func (b *AbstractDeciderBase) HasModel() bool { b.requireOrdinarySourceDecider(); return b.prover_.HasModel() }

func (b *AbstractDeciderBase) IsModelValid() bool { b.requireOrdinarySourceDecider(); return b.prover_.IsModelValid() }

func (b *AbstractDeciderBase) ClearModel() { b.requireOrdinarySourceDecider(); b.prover_.ClearLastAssert() }

// OptionWhenDeciderDecider is Option.when(cond)(f).
func OptionWhenDeciderDecider[T any](cond bool, f func() T) rt.Option[T] {
	if cond {
		return rt.Some(f())
	}
	return rt.None[T]()
}

func (b *AbstractDeciderBase) Assume5(assumptions *InsertionOrderedSet[rt.Tuple2[Term, rt.Option[DebugExp]]], enforceAssumption bool, isDefinition bool, analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
	var filteredAssumptions *InsertionOrderedSet[rt.Tuple2[Term, rt.Option[DebugExp]]]
	if enforceAssumption {
		filteredAssumptions = assumptions
	} else {
		filteredAssumptions = InsertionOrderedSetObj_Empty[rt.Tuple2[Term, rt.Option[DebugExp]]]()
		for _, a := range assumptions.Iterator() {
			if !b.self_.IsKnownToBeTrue(a.F1) {
				filteredAssumptions = filteredAssumptions.Incl(a)
			}
		}
	}

	if b.verifier.DebugMode() {
		for _, a := range filteredAssumptions.Iterator() {
			b.self_.AddDebugExp(a.F2.Get().WithTerm(a.F1))
		}
	}

	if !filteredAssumptions.IsEmpty() {
		terms := InsertionOrderedSetObj_Empty[Term]()
		for _, a := range filteredAssumptions.Iterator() {
			terms = terms.Incl(a.F1)
		}
		b.self_.AssumeWithoutSmokeChecks(terms, analysisInfos, isDefinition)
	}
}

func (b *AbstractDeciderBase) Assume3(assumptions []Term, debugExps rt.Option[[]DebugExp], analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
	b.self_.AssumeWithoutSmokeChecks(InsertionOrderedSetObj_Apply4[Term](assumptions), analysisInfos, false)
	if b.verifier.DebugMode() {
		for _, e := range debugExps.Get() {
			b.self_.AddDebugExp(e)
		}
	}
}

func (b *AbstractDeciderBase) Assume4(terms []Term, debugExp rt.Option[DebugExp], enforceAssumption bool, analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
	var filteredTerms []Term
	if enforceAssumption {
		filteredTerms = terms
	} else {
		filteredTerms = rt.FilterNot(terms, func(t Term) bool { return b.self_.IsKnownToBeTrue(t) })
	}

	if len(filteredTerms) > 0 {
		if b.verifier.DebugMode() {
			b.self_.AddDebugExp(debugExp.Get().WithTerm(AndObj.Apply2(filteredTerms)))
		}

		b.self_.AssumeWithoutSmokeChecks(InsertionOrderedSetObj_Apply4[Term](filteredTerms), analysisInfos, false)
	}
}

func (b *AbstractDeciderBase) Assume(t Term, e rt.Option[silver.Exp], finalExp rt.Option[silver.Exp], analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
	if finalExp.IsDefined() {
		assumption := rt.T2[Term, rt.Option[DebugExp]](t, rt.Some(DebugExpObj.CreateInstance7(e.Get(), finalExp.Get())))
		b.self_.Assume5(InsertionOrderedSetObj_Apply2(assumption), false, false, analysisInfos)
	} else {
		assumption := rt.T2[Term, rt.Option[DebugExp]](t, rt.None[DebugExp]())
		b.self_.Assume5(InsertionOrderedSetObj_Apply2(assumption), false, false, analysisInfos)
	}
}

func (b *AbstractDeciderBase) Assume2(t Term, debugExp rt.Option[DebugExp], analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
	assumption := rt.T2[Term, rt.Option[DebugExp]](t, debugExp)
	b.self_.Assume5(InsertionOrderedSetObj_Apply2(assumption), false, false, analysisInfos)
}

func (b *AbstractDeciderBase) AssumeDefinition2(t Term, debugExp rt.Option[DebugExp], analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
	assumption := rt.T2[Term, rt.Option[DebugExp]](t, debugExp)
	b.self_.Assume5(InsertionOrderedSetObj_Apply2(assumption), false, true, analysisInfos)
}

func (b *AbstractDeciderBase) AssumeDefinition(terms []Term, debugExp rt.Option[DebugExp], analysisInfos AnalysisInfos) { b.requireOrdinarySourceDecider();
	filteredTerms := rt.FilterNot(terms, func(t Term) bool { return b.self_.IsKnownToBeTrue(t) })

	if b.verifier.DebugMode() && len(filteredTerms) > 0 {
		b.self_.AddDebugExp(debugExp.Get().WithTerm(AndObj.Apply2(filteredTerms)))
	}

	if len(filteredTerms) > 0 {
		b.self_.AssumeWithoutSmokeChecks(InsertionOrderedSetObj_Apply4[Term](filteredTerms), analysisInfos, true)
	}
}

func (b *AbstractDeciderBase) DebuggerAssume(terms []Term, de DebugExp) { b.requireOrdinarySourceDecider();
	for _, t := range terms {
		if !b.debuggerAssumedTerms.Contains(t) {
			b.debuggerAssumedTerms.Add(t)
			b.prover_.Assume(t)
			//TODODELETEtermSources.put(t, de)
		}
	}
}

func (b *AbstractDeciderBase) AssumeWithoutSmokeChecks(terms *InsertionOrderedSet[Term], analysisInfos AnalysisInfos, isDefinition bool) { b.requireOrdinarySourceDecider();
	b.self_.AssumeWithoutSmokeChecksInternal(terms, isDefinition, func(Term) rt.Option[int] { return rt.None[int]() }, func(t Term) { b.prover_.Assume(t) })
}

func (b *AbstractDeciderBase) AssumeWithoutSmokeChecksInternal(terms *InsertionOrderedSet[Term], isDefinition bool, nodeIds func(Term) rt.Option[int], proverAssume func(Term)) { b.requireOrdinarySourceDecider();
	if !b.self_.IsPathMarkedInfeasible() {
		assumeRecord := NewDeciderAssumeRecord(terms)
		sepIdentifier := b.verifier.SymbExLog().OpenScope(assumeRecord)

		/* Add terms to Silicon-managed path conditions */
		if isDefinition {
			for _, t := range terms.Iterator() {
				b.pathConditions.AddDefinition(t, nodeIds(t))
			}
		} else {
			for _, t := range terms.Iterator() {
				b.pathConditions.Add(t, nodeIds(t))
			}
		}

		/* Add terms to the prover's assumptions */
		for _, t := range terms.Iterator() {
			proverAssume(t)
		}

		b.verifier.SymbExLog().CloseScope(sepIdentifier)
	}
}

