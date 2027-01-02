// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/supporters/functions/FunctionData.scala

package silicon

import (
	"fmt"
	"reflect"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type FunctionRecorderHandler interface {
	Is_FunctionRecorderHandler()
	LocToSnap() rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], Term]
	SetLocToSnap(v rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], Term])
	FappToSnap() rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], Term]
	SetFappToSnap(v rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], Term])
	FreshFvfsAndDomains() *InsertionOrderedSet[*SnapshotMapDefinition]
	SetFreshFvfsAndDomains(v *InsertionOrderedSet[*SnapshotMapDefinition])
	FreshPermMaps() *InsertionOrderedSet[*PermMapDefinition]
	SetFreshPermMaps(v *InsertionOrderedSet[*PermMapDefinition])
	FreshFieldInvs() *InsertionOrderedSet[*InverseFunctions]
	SetFreshFieldInvs(v *InsertionOrderedSet[*InverseFunctions])
	FreshConstrainedVars() *InsertionOrderedSet[rt.Tuple2[*Var, Term]]
	SetFreshConstrainedVars(v *InsertionOrderedSet[rt.Tuple2[*Var, Term]])
	FreshConstraints() *InsertionOrderedSet[Term]
	SetFreshConstraints(v *InsertionOrderedSet[Term])
	FreshSnapshots() *InsertionOrderedSet[Function]
	SetFreshSnapshots(v *InsertionOrderedSet[Function])
	FreshPathSymbols() *InsertionOrderedSet[Function]
	SetFreshPathSymbols(v *InsertionOrderedSet[Function])
	FreshMacros() *InsertionOrderedSet[*MacroDecl]
	SetFreshMacros(v *InsertionOrderedSet[*MacroDecl])
	FreshSymbolsAcrossAllPhases() *InsertionOrderedSet[Decl]
	SetFreshSymbolsAcrossAllPhases(v *InsertionOrderedSet[Decl])
	GetFreshFieldInvs() *InsertionOrderedSet[*InverseFunctions]
	GetFreshConstrainedVars() *InsertionOrderedSet[*Var]
	GetFreshSymbolsAcrossAllPhases() *InsertionOrderedSet[Decl]
	AddRecorders(recorders []FunctionRecorder, additionalFunctionDecls []Decl)
}

// FunctionRecorderHandlerBase holds the protected state of trait FunctionRecorderHandler.
type FunctionRecorderHandlerBase struct {
	rt.SelfHolder
 sourceRecorderHandler *sourceRecorderHandlerOwner
	locToSnap                   rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], Term]
	fappToSnap                  rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], Term]
	freshFvfsAndDomains         *InsertionOrderedSet[*SnapshotMapDefinition]
	freshPermMaps               *InsertionOrderedSet[*PermMapDefinition]
	freshFieldInvs              *InsertionOrderedSet[*InverseFunctions]
	freshConstrainedVars        *InsertionOrderedSet[rt.Tuple2[*Var, Term]]
	freshConstraints            *InsertionOrderedSet[Term]
	freshSnapshots              *InsertionOrderedSet[Function]
	freshPathSymbols            *InsertionOrderedSet[Function]
	freshMacros                 *InsertionOrderedSet[*MacroDecl]
	freshSymbolsAcrossAllPhases *InsertionOrderedSet[Decl]
}

// InitFunctionRecorderHandler initialises the trait state and the self reference.
func (b *FunctionRecorderHandlerBase) InitFunctionRecorderHandler(self any) {
 b.requireOrdinaryRecorderHandler()
	b.InitSelf(self)
	b.locToSnap = rt.EmptyMap[rt.Tuple2[silver.LocationAccess, []ExpContext], Term]()
	b.fappToSnap = rt.EmptyMap[rt.Tuple2[*silver.FuncApp, []ExpContext], Term]()
	b.freshFvfsAndDomains = InsertionOrderedSetObj_Empty[*SnapshotMapDefinition]()
	b.freshPermMaps = InsertionOrderedSetObj_Empty[*PermMapDefinition]()
	b.freshFieldInvs = InsertionOrderedSetObj_Empty[*InverseFunctions]()
	b.freshConstrainedVars = InsertionOrderedSetObj_Empty[rt.Tuple2[*Var, Term]]()
	b.freshConstraints = InsertionOrderedSetObj_Empty[Term]()
	b.freshSnapshots = InsertionOrderedSetObj_Empty[Function]()
	b.freshPathSymbols = InsertionOrderedSetObj_Empty[Function]()
	b.freshMacros = InsertionOrderedSetObj_Empty[*MacroDecl]()
	b.freshSymbolsAcrossAllPhases = InsertionOrderedSetObj_Empty[Decl]()
}

func (*FunctionRecorderHandlerBase) Is_FunctionRecorderHandler() {}

func (b *FunctionRecorderHandlerBase) LocToSnap() rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], Term] {
 b.requireOrdinaryRecorderHandler()
	return b.locToSnap
}
func (b *FunctionRecorderHandlerBase) SetLocToSnap(v rt.Map[rt.Tuple2[silver.LocationAccess, []ExpContext], Term]) {
 b.requireOrdinaryRecorderHandler()
	b.locToSnap = v
}
func (b *FunctionRecorderHandlerBase) FappToSnap() rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], Term] {
 b.requireOrdinaryRecorderHandler()
	return b.fappToSnap
}
func (b *FunctionRecorderHandlerBase) SetFappToSnap(v rt.Map[rt.Tuple2[*silver.FuncApp, []ExpContext], Term]) {
 b.requireOrdinaryRecorderHandler()
	b.fappToSnap = v
}
func (b *FunctionRecorderHandlerBase) FreshFvfsAndDomains() *InsertionOrderedSet[*SnapshotMapDefinition] {
 b.requireOrdinaryRecorderHandler()
	return b.freshFvfsAndDomains
}
func (b *FunctionRecorderHandlerBase) SetFreshFvfsAndDomains(v *InsertionOrderedSet[*SnapshotMapDefinition]) {
 b.requireOrdinaryRecorderHandler()
	b.freshFvfsAndDomains = v
}
func (b *FunctionRecorderHandlerBase) FreshPermMaps() *InsertionOrderedSet[*PermMapDefinition] {
 b.requireOrdinaryRecorderHandler()
	return b.freshPermMaps
}
func (b *FunctionRecorderHandlerBase) SetFreshPermMaps(v *InsertionOrderedSet[*PermMapDefinition]) {
 b.requireOrdinaryRecorderHandler()
	b.freshPermMaps = v
}
func (b *FunctionRecorderHandlerBase) FreshFieldInvs() *InsertionOrderedSet[*InverseFunctions] {
 b.requireOrdinaryRecorderHandler()
	return b.freshFieldInvs
}
func (b *FunctionRecorderHandlerBase) SetFreshFieldInvs(v *InsertionOrderedSet[*InverseFunctions]) {
 b.requireOrdinaryRecorderHandler()
	b.freshFieldInvs = v
}
func (b *FunctionRecorderHandlerBase) FreshConstrainedVars() *InsertionOrderedSet[rt.Tuple2[*Var, Term]] {
 b.requireOrdinaryRecorderHandler()
	return b.freshConstrainedVars
}
func (b *FunctionRecorderHandlerBase) SetFreshConstrainedVars(v *InsertionOrderedSet[rt.Tuple2[*Var, Term]]) {
 b.requireOrdinaryRecorderHandler()
	b.freshConstrainedVars = v
}
func (b *FunctionRecorderHandlerBase) FreshConstraints() *InsertionOrderedSet[Term] {
 b.requireOrdinaryRecorderHandler()
	return b.freshConstraints
}
func (b *FunctionRecorderHandlerBase) SetFreshConstraints(v *InsertionOrderedSet[Term]) {
 b.requireOrdinaryRecorderHandler()
	b.freshConstraints = v
}
func (b *FunctionRecorderHandlerBase) FreshSnapshots() *InsertionOrderedSet[Function] {
 b.requireOrdinaryRecorderHandler()
	return b.freshSnapshots
}
func (b *FunctionRecorderHandlerBase) SetFreshSnapshots(v *InsertionOrderedSet[Function]) {
 b.requireOrdinaryRecorderHandler()
	b.freshSnapshots = v
}
func (b *FunctionRecorderHandlerBase) FreshPathSymbols() *InsertionOrderedSet[Function] {
 b.requireOrdinaryRecorderHandler()
	return b.freshPathSymbols
}
func (b *FunctionRecorderHandlerBase) SetFreshPathSymbols(v *InsertionOrderedSet[Function]) {
 b.requireOrdinaryRecorderHandler()
	b.freshPathSymbols = v
}
func (b *FunctionRecorderHandlerBase) FreshMacros() *InsertionOrderedSet[*MacroDecl] {
 b.requireOrdinaryRecorderHandler()
	return b.freshMacros
}
func (b *FunctionRecorderHandlerBase) SetFreshMacros(v *InsertionOrderedSet[*MacroDecl]) {
 b.requireOrdinaryRecorderHandler()
	b.freshMacros = v
}
func (b *FunctionRecorderHandlerBase) FreshSymbolsAcrossAllPhases() *InsertionOrderedSet[Decl] {
 b.requireOrdinaryRecorderHandler()
	return b.freshSymbolsAcrossAllPhases
}
func (b *FunctionRecorderHandlerBase) SetFreshSymbolsAcrossAllPhases(v *InsertionOrderedSet[Decl]) {
 b.requireOrdinaryRecorderHandler()
	b.freshSymbolsAcrossAllPhases = v
}

// getFreshFieldInvs is the private[functions] accessor (lower-case Go name).
func (b *FunctionRecorderHandlerBase) getFreshFieldInvs() *InsertionOrderedSet[*InverseFunctions] {
 b.requireOrdinaryRecorderHandler()
	return b.freshFieldInvs
}

func (b *FunctionRecorderHandlerBase) GetFreshFieldInvs() *InsertionOrderedSet[*InverseFunctions] {
 b.requireOrdinaryRecorderHandler()
	return b.freshFieldInvs
}

// getFreshConstrainedVars is freshConstrainedVars.map(_._1).
func (b *FunctionRecorderHandlerBase) getFreshConstrainedVars() *InsertionOrderedSet[*Var] {
 b.requireOrdinaryRecorderHandler()
	out := InsertionOrderedSetObj_Empty[*Var]()
	for _, p := range b.freshConstrainedVars.Iterator() {
		out = out.Incl(p.F1)
	}
	return out
}

func (b *FunctionRecorderHandlerBase) GetFreshConstrainedVars() *InsertionOrderedSet[*Var] {
 b.requireOrdinaryRecorderHandler()
	return b.getFreshConstrainedVars()
}

func (b *FunctionRecorderHandlerBase) GetFreshSymbolsAcrossAllPhases() *InsertionOrderedSet[Decl] {
 b.requireOrdinaryRecorderHandler()
	return b.freshSymbolsAcrossAllPhases
}

func (b *FunctionRecorderHandlerBase) AddRecorders(recorders []FunctionRecorder, additionalFunctionDecls []Decl) {
 b.requireOrdinaryRecorderHandler()
	var mergedFunctionRecorder FunctionRecorder
	if len(recorders) == 0 {
		mergedFunctionRecorder = NoopFunctionRecorder
	} else {
		mergedFunctionRecorder = recorders[0]
		for _, nextRec := range recorders[1:] {
			mergedFunctionRecorder = mergedFunctionRecorder.Merge(nextRec)
		}
	}

	b.locToSnap = mergedFunctionRecorder.LocToSnap()
	b.fappToSnap = mergedFunctionRecorder.FappToSnap()
	b.freshFvfsAndDomains = mergedFunctionRecorder.FreshFvfsAndDomains()
	b.freshPermMaps = mergedFunctionRecorder.FreshPermMaps()
	b.freshFieldInvs = mergedFunctionRecorder.FreshFieldInvs()
	b.freshConstrainedVars = mergedFunctionRecorder.FreshConstrainedVars()
	b.freshConstraints = mergedFunctionRecorder.FreshConstraints()
	b.freshSnapshots = mergedFunctionRecorder.FreshSnapshots()
	b.freshPathSymbols = mergedFunctionRecorder.FreshPathSymbols()
	b.freshMacros = mergedFunctionRecorder.FreshMacros()

	add := func(decls ...Decl) {
		for _, d := range decls {
			b.freshSymbolsAcrossAllPhases = b.freshSymbolsAcrossAllPhases.Incl(d)
		}
	}

	for _, s := range b.freshPathSymbols.Iterator() {
		add(FunctionDeclObj.Apply(s))
	}
	for _, p := range b.freshConstrainedVars.Iterator() {
		add(FunctionDeclObj.Apply(p.F1))
	}
	for _, s := range b.freshSnapshots.Iterator() {
		add(FunctionDeclObj.Apply(s))
	}
	for _, i := range b.freshFieldInvs.Iterator() {
		for _, f := range rt.Concat(i.Inverses(), i.Images()) {
			add(FunctionDeclObj.Apply(f))
		}
	}
	for _, m := range b.freshMacros.Iterator() {
		add(m)
	}
	for _, fvfDef := range b.freshFvfsAndDomains.Iterator() {
		add(functionRecorderHandlerMapDecl(fvfDef.Sm(), "Unexpected SM"))
	}
	for _, pmDef := range b.freshPermMaps.Iterator() {
		add(functionRecorderHandlerMapDecl(pmDef.Pm(), "Unexpected permission map"))
	}
	add(additionalFunctionDecls...)
}

// functionRecorderHandlerMapDecl is the match on the map term of a snapshot or permission map definition.
func functionRecorderHandlerMapDecl(m Term, unexpected string) Decl {
	if x, ok := m.(*Var); ok {
		return ConstDecl.Apply(x)
	}
	if app, ok := m.(*App); ok {
		if f, ok := app.Applicable().(Function); ok {
			return FunctionDeclObj.Apply(f)
		}
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("%s %s of type %s", unexpected, rt.Str(m), reflect.TypeOf(m).Elem().Name())))
}

/* Note: Holding references to fixed symbol converter, identifier factory, ...
 *       (instead of going through a verifier) is only safe if these are
 *       either effectively independent of verifiers or if they are not used
 *       with/in the context of different verifiers.
 */

// FunctionData is class FunctionData(programFunction, height, quantifiedFields, program)(...).
type FunctionData struct {
	FunctionRecorderHandlerBase
 sourceFunctionPrefix *sourceFunctionDataPrefix
	programFunction           *silver.Function
	height                    int
	quantifiedFields          *InsertionOrderedSet[*silver.Field]
	program                   *silver.Program
	symbolConverter           SymbolConverter
	expressionTranslatorField *HeapAccessReplacingExpressionTranslator
	identifierFactory         IdentifierFactory
	predicateData             func(*silver.Predicate) *PredicateData
	functionEncoding          FunctionEncoding
	config                    *Config
	reporter                  silver.Reporter

	function                               *HeapDepFun
	stateArgs                              []*Var
	limitedFunction                        *HeapDepFun
	statelessFunction                      *Fun
	preconditionFunction                   *HeapDepFun
	formalArgs                             rt.Map[silver.AbstractLocalVar, *Var]
	formalResult                           *Var
	valFormalResultExp                     rt.Option[*silver.LocalVarWithVersion]
	arguments                              []*Var
	argumentsDuringFunctionVerification    []*Var
	argumentExpsDuringFunctionVerification []rt.Option[silver.AbstractLocalVar]
	argumentExps                           []rt.Option[silver.AbstractLocalVar]
	isAnalysisEnabled                      bool
	defaultAnalysisInfo                    AnalysisInfos
	functionApplication                    *App
	limitedFunctionApplication             *App
	triggerFunctionApplication             *App
	preconditionFunctionApplication        *App
	bodyAnalysisInfo                       *DependencyAnalysisAxiomInfo
	auxiliaryAxiomInfo                     *DependencyAnalysisAxiomInfo
	limitedAxiomWithInfo                   rt.Tuple2[*Quantification, *DependencyAnalysisAxiomInfo]
	limitedAxiom                           *Quantification
	triggerAxiomWithInfo                   rt.Tuple2[*Quantification, *DependencyAnalysisAxiomInfo]
	triggerAxiom                           *Quantification
	verificationFailures                   []FatalResult
	phase                                  int

	translatedPres                           rt.Lazy[[]Term]
	translatedPosts                          rt.Lazy[[]Term]
	translatedPostsWithInfo                  rt.Lazy[[]rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]
	postAxiomWithInfo                        rt.Lazy[[]rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]
	postAxiom                                rt.Lazy[[]Term]
	predicateTriggers                        rt.Lazy[rt.Map[string, *App]]
	optBody                                  rt.Lazy[rt.Option[Term]]
	definitionalAxiomWithInfo                rt.Lazy[rt.Option[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]]
	definitionalAxiom                        rt.Lazy[rt.Option[Term]]
	bodyPreconditionPropagationAxiomWithInfo rt.Lazy[[]rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]
	bodyPreconditionPropagationAxiom         rt.Lazy[[]Term]
	postPreconditionPropagationAxiomWithInfo rt.Lazy[[]rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]
	postPreconditionPropagationAxiom         rt.Lazy[[]Term]
}

func NewFunctionData(programFunction *silver.Function,
	height int,
	quantifiedFields *InsertionOrderedSet[*silver.Field],
	program *silver.Program,
	symbolConverter SymbolConverter,
	expressionTranslatorField *HeapAccessReplacingExpressionTranslator,
	identifierFactory IdentifierFactory,
	predicateData func(*silver.Predicate) *PredicateData,
	functionEncoding FunctionEncoding,
	config *Config,
	reporter silver.Reporter) *FunctionData {

	x := &FunctionData{
		programFunction:           programFunction,
		height:                    height,
		quantifiedFields:          quantifiedFields,
		program:                   program,
		symbolConverter:           symbolConverter,
		expressionTranslatorField: expressionTranslatorField,
		identifierFactory:         identifierFactory,
		predicateData:             predicateData,
		functionEncoding:          functionEncoding,
		config:                    config,
		reporter:                  reporter,
	}
	x.initDerived()
	return x
}

// initDerived runs the class body (all eager vals of FunctionData).
func (x *FunctionData) initDerived() { x.requireOrdinaryFunctionData();
	x.InitFunctionRecorderHandler(x)

	/*
	 * Properties computed from the constructor arguments
	 */

	x.function = x.symbolConverter.ToFunction3(x.programFunction, x.program)
	x.stateArgs = x.functionEncoding.StateArgs(x.programFunction, x.program, x.identifierFactory)
	x.limitedFunction = FunctionSupporter.LimitedVersion(x.function)
	x.statelessFunction = FunctionSupporter.StatelessVersion(x.function, len(x.stateArgs))
	x.preconditionFunction = FunctionSupporter.PreconditionVersion(x.function)

	formalArgs := rt.EmptyMap[silver.AbstractLocalVar, *Var]()
	for _, arg := range x.programFunction.FormalArgs() {
		v := rt.As[*silver.LocalVarDecl](arg).LocalVar()
		formalArgs = formalArgs.Updated(v, VarObj.Apply(rt.T3[Identifier, Sort, bool](x.identifierFactory.Fresh(v.Name()), x.symbolConverter.ToSort(v.Typ()), false)))
	}
	x.formalArgs = formalArgs

	result := x.programFunction.Result()
	x.formalResult = VarObj.Apply(rt.T3[Identifier, Sort, bool](x.identifierFactory.Fresh(result.Name()), x.symbolConverter.ToSort(result.Typ()), false))

	if VerifierObj.Config().EnableDebugging().Apply() {
		x.valFormalResultExp = rt.Some(silver.NewLocalVarWithVersion(Ast.SimplifyVariableName(x.formalResult.Id().Name()), x.programFunction.Result().Typ(), silver.NoPosition, silver.NoInfo, silver.NoTrafos))
	} else {
		x.valFormalResultExp = rt.None[*silver.LocalVarWithVersion]()
	}

	x.arguments = rt.Concat(x.stateArgs, x.formalArgs.Values())
	x.argumentsDuringFunctionVerification = rt.Prepend(Predef.Qs(), x.formalArgs.Values())
	if VerifierObj.Config().EnableDebugging().Apply() {
		argExps := []rt.Option[silver.AbstractLocalVar]{rt.Some[silver.AbstractLocalVar](silver.NewLocalVar(Predef.Qs().Id().Name(), silver.InternalTypeObj, silver.NoPosition, silver.NoInfo, silver.NoTrafos))}
		for _, k := range x.formalArgs.Keys() {
			argExps = append(argExps, rt.Some[silver.AbstractLocalVar](k))
		}
		x.argumentExpsDuringFunctionVerification = argExps
		x.argumentExps = argExps
	} else {
		n := x.formalArgs.Len()
		argExps := make([]rt.Option[silver.AbstractLocalVar], 1+n)
		for i := range argExps {
			argExps[i] = rt.None[silver.AbstractLocalVar]()
		}
		x.argumentExpsDuringFunctionVerification = argExps
		n2 := len(x.stateArgs) + x.formalArgs.Len()
		argExps2 := make([]rt.Option[silver.AbstractLocalVar], n2)
		for i := range argExps2 {
			argExps2[i] = rt.None[silver.AbstractLocalVar]()
		}
		x.argumentExps = argExps2
	}

	x.isAnalysisEnabled = VerifierObj.Config().IsDependencyAnalysisEnabled() &&
		DependencyAnalyzerObj.ExtractEnableAnalysisFromInfo(x.programFunction.Info()).GetOrElse(func() bool { return true })
	x.defaultAnalysisInfo = AnalysisInfosObj.Default(x.isAnalysisEnabled)

	valArgs := x.formalArgs.Values()
	x.functionApplication = AppObj.Apply2(x.function, rt.Up[Term](rt.Concat(x.stateArgs, valArgs)))
	x.limitedFunctionApplication = AppObj.Apply2(x.limitedFunction, rt.Up[Term](rt.Concat(x.stateArgs, valArgs)))
	x.triggerFunctionApplication = AppObj.Apply2(x.statelessFunction, rt.Up[Term](valArgs))
	x.preconditionFunctionApplication = AppObj.Apply2(x.preconditionFunction, rt.Up[Term](rt.Concat(x.stateArgs, valArgs)))

	var bodyAnalysisInfos AnalysisInfos
	if body, ok := x.programFunction.Body().Unpack(); ok {
		bodyAnalysisInfos = x.defaultAnalysisInfo.AddInfo(body.Info(), body).
			WithJoinInfo(silver.NewSimpleDependencyAnalysisJoin(silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(body), silver.JoinType.Sink(), silver.EdgeType.Down(), false))
	} else {
		bodyAnalysisInfos = x.defaultAnalysisInfo.WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("unverified function body", silver.NoPosition), silver.InternalObj)
	}
	x.bodyAnalysisInfo = NewDependencyAnalysisAxiomInfo(bodyAnalysisInfos, x.programFunction.Name())

	x.auxiliaryAxiomInfo = NewDependencyAnalysisAxiomInfo(
		x.defaultAnalysisInfo.WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("Auxiliary Axiom", silver.NoPosition), silver.InternalObj), x.programFunction.Name())

	limitedQuant := Forall.Apply7(x.arguments,
		BuiltinEqualsObj.Apply(rt.T2[Term, Term](x.limitedFunctionApplication, x.functionApplication)),
		TriggerObj.Apply2(x.functionApplication))
	x.limitedAxiomWithInfo = rt.T2[*Quantification, *DependencyAnalysisAxiomInfo](limitedQuant,
		NewDependencyAnalysisAxiomInfo(x.defaultAnalysisInfo.WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("Limited Axiom", silver.NoPosition), silver.InternalObj), x.programFunction.Name()))
	x.limitedAxiom = limitedQuant

	triggerQuant := Forall.Apply7(x.arguments, x.triggerFunctionApplication, TriggerObj.Apply2(x.limitedFunctionApplication))
	x.triggerAxiomWithInfo = rt.T2[*Quantification, *DependencyAnalysisAxiomInfo](triggerQuant,
		NewDependencyAnalysisAxiomInfo(x.defaultAnalysisInfo.WithInfo2(silver.NewStringDependencyAnalysisSourceInfo("Trigger Axiom", silver.NoPosition), silver.TriggerObj), x.programFunction.Name()))
	x.triggerAxiom = triggerQuant

	/*
	 * Data collected during phases 1 (well-definedness checking) and 2 (verification)
	 */

	/* TODO: Analogous to fresh FVFs, Nadja records PSFs in the FunctionRecorder,
	 *       but they are never used. My guess is, that QP assertions over predicates
	 *       are currently not really supported (incomplete? unsound?)
	 */

	x.verificationFailures = []FatalResult{}
	x.phase = 0
}

func (x *FunctionData) ProgramFunction() *silver.Function { x.requireOrdinaryFunctionData(); return x.programFunction }
func (x *FunctionData) Height() int                       { x.requireOrdinaryFunctionData(); return x.height }
func (x *FunctionData) QuantifiedFields() *InsertionOrderedSet[*silver.Field] { x.requireOrdinaryFunctionData();
	return x.quantifiedFields
}
func (x *FunctionData) Program() *silver.Program { x.requireOrdinaryFunctionData(); return x.program }
func (x *FunctionData) ExpressionTranslator() *HeapAccessReplacingExpressionTranslator { x.requireOrdinaryFunctionData();
	return x.expressionTranslatorField
}

// expressionTranslator is the Scala member `private[functions] val expressionTranslator`.
func (x *FunctionData) expressionTranslator() *HeapAccessReplacingExpressionTranslator { x.requireOrdinaryFunctionData();
	return x.expressionTranslatorField
}

func (x *FunctionData) FunctionEncoding() FunctionEncoding                { x.requireOrdinaryFunctionData(); return x.functionEncoding }
func (x *FunctionData) Function() *HeapDepFun                             { x.requireOrdinaryFunctionData(); return x.function }
func (x *FunctionData) StateArgs() []*Var                                 { x.requireOrdinaryFunctionData(); return x.stateArgs }
func (x *FunctionData) LimitedFunction() *HeapDepFun                      { x.requireOrdinaryFunctionData(); return x.limitedFunction }
func (x *FunctionData) StatelessFunction() *Fun                           { x.requireOrdinaryFunctionData(); return x.statelessFunction }
func (x *FunctionData) PreconditionFunction() *HeapDepFun                 { x.requireOrdinaryFunctionData(); return x.preconditionFunction }
func (x *FunctionData) FormalArgs() rt.Map[silver.AbstractLocalVar, *Var] { x.requireOrdinaryFunctionData(); return x.formalArgs }
func (x *FunctionData) FormalResult() *Var                                { x.requireOrdinaryFunctionData(); return x.formalResult }
func (x *FunctionData) ValFormalResultExp() rt.Option[*silver.LocalVarWithVersion] { x.requireOrdinaryFunctionData();
	return x.valFormalResultExp
}
func (x *FunctionData) Arguments() []*Var { x.requireOrdinaryFunctionData(); return x.arguments }
func (x *FunctionData) ArgumentsDuringFunctionVerification() []*Var { x.requireOrdinaryFunctionData();
	return x.argumentsDuringFunctionVerification
}
func (x *FunctionData) ArgumentExpsDuringFunctionVerification() []rt.Option[silver.AbstractLocalVar] { x.requireOrdinaryFunctionData();
	return x.argumentExpsDuringFunctionVerification
}
func (x *FunctionData) ArgumentExps() []rt.Option[silver.AbstractLocalVar] { x.requireOrdinaryFunctionData(); return x.argumentExps }
func (x *FunctionData) IsAnalysisEnabled() bool                            { x.requireOrdinaryFunctionData(); return x.isAnalysisEnabled }
func (x *FunctionData) DefaultAnalysisInfo() AnalysisInfos                 { x.requireOrdinaryFunctionData(); return x.defaultAnalysisInfo }
func (x *FunctionData) FunctionApplication() *App                          { x.requireOrdinaryFunctionData(); return x.functionApplication }
func (x *FunctionData) LimitedFunctionApplication() *App                   { x.requireOrdinaryFunctionData(); return x.limitedFunctionApplication }
func (x *FunctionData) TriggerFunctionApplication() *App                   { x.requireOrdinaryFunctionData(); return x.triggerFunctionApplication }
func (x *FunctionData) PreconditionFunctionApplication() *App { x.requireOrdinaryFunctionData();
	return x.preconditionFunctionApplication
}
func (x *FunctionData) BodyAnalysisInfo() *DependencyAnalysisAxiomInfo   { x.requireOrdinaryFunctionData(); return x.bodyAnalysisInfo }
func (x *FunctionData) AuxiliaryAxiomInfo() *DependencyAnalysisAxiomInfo { x.requireOrdinaryFunctionData(); return x.auxiliaryAxiomInfo }
func (x *FunctionData) LimitedAxiomWithInfo() rt.Tuple2[*Quantification, *DependencyAnalysisAxiomInfo] { x.requireOrdinaryFunctionData();
	return x.limitedAxiomWithInfo
}
func (x *FunctionData) LimitedAxiom() *Quantification { x.requireOrdinaryFunctionData(); return x.limitedAxiom }
func (x *FunctionData) TriggerAxiomWithInfo() rt.Tuple2[*Quantification, *DependencyAnalysisAxiomInfo] { x.requireOrdinaryFunctionData();
	return x.triggerAxiomWithInfo
}
func (x *FunctionData) TriggerAxiom() *Quantification { x.requireOrdinaryFunctionData(); return x.triggerAxiom }
func (x *FunctionData) VerificationFailures() []FatalResult { x.requireOrdinaryFunctionData();
	return x.verificationFailures
}
func (x *FunctionData) SetVerificationFailures(v []FatalResult) { x.requireOrdinaryFunctionData(); x.verificationFailures = v }
func (x *FunctionData) Phase() int                              { x.requireOrdinaryFunctionData(); return x.phase }

// advancePhase is `private[functions] def advancePhase(recorders: Seq[FunctionRecorder])`.
func (x *FunctionData) advancePhase(recorders []FunctionRecorder) { x.requireOrdinaryFunctionData();
	rt.Assert(0 <= x.phase && x.phase <= 1, func() string { return fmt.Sprintf("Cannot advance from phase %d", x.phase) })

	var additionalDecls []Decl
	if x.phase == 0 {
		additionalDecls = x.functionEncoding.DeclsAfterWellDefinedness(x)
	} else {
		additionalDecls = []Decl{}
	}
	x.AddRecorders(recorders, additionalDecls)
	x.phase += 1
}

func (x *FunctionData) AdvancePhase(recorders []FunctionRecorder) { x.requireOrdinaryFunctionData(); x.advancePhase(recorders) }

func (x *FunctionData) generateNestedDefinitionalAxioms() *InsertionOrderedSet[Term] { x.requireOrdinaryFunctionData();
	freshSymbols := rt.EmptySet[Identifier]()
	for _, d := range x.freshSymbolsAcrossAllPhases.Iterator() {
		freshSymbols = freshSymbols.Plus(d.Id())
	}

	nestedTmp := InsertionOrderedSetObj_Empty[Term]()
	addAll := func(terms []Term) {
		for _, t := range terms {
			nestedTmp = nestedTmp.Incl(t)
		}
	}
	for _, inv := range x.freshFieldInvs.Iterator() {
		addAll(rt.Up[Term](inv.DefinitionalAxioms()))
	}
	for _, fvfDef := range x.freshFvfsAndDomains.Iterator() {
		addAll(rt.Concat(fvfDef.DomainDefinitions(), fvfDef.ValueDefinitions()))
	}
	for _, pmDef := range x.freshPermMaps.Iterator() {
		addAll(pmDef.ValueDefinitions())
	}
	for _, p := range x.freshConstrainedVars.Iterator() {
		nestedTmp = nestedTmp.Incl(p.F2)
	}
	addAll(x.freshConstraints.Iterator())

	nested := nestedTmp
	if VerifierObj.Config().IsDependencyAnalysisEnabled() {
		nested = InsertionOrderedSetObj_Apply4[Term](rt.Map1(nestedTmp.Iterator(), functionDataReplaceAnalysisLabels))
	}

	// Filter out nested definitions that contain free variables.
	// This should not happen, but currently can, due to bugs in the function axiomatisation code.
	// Fixing these bugs with the current way functions are axiomatised will be very difficult,
	// but they should be resolved with Mauro's current work on heap snapshots.
	// Once his changes are merged in, the warnings below should be turned into errors.
	argSet := rt.SetOf(x.arguments...)
	return InsertionOrderedSetObj_Apply4[Term](rt.Filter(nested.Iterator(), func(term Term) bool {
		freeVars := rt.FilterNot(term.FreeVariables().Iterator(), argSet.Contains)
		unknownVars := InsertionOrderedSetObj_Apply4[*Var](rt.FilterNot(freeVars, func(v *Var) bool { return freshSymbols.Contains(v.Id()) }))

		if unknownVars.NonEmpty() {
			messageText := fmt.Sprintf("Found unexpected free variables %s in term %s during axiomatisation of function %s",
				rt.Str(unknownVars), rt.Str(term), x.programFunction.Name())

			x.reporter.Report(silver.NewInternalWarningMessage(messageText))
			functionDataLogger.Warn(messageText)
		}

		return unknownVars.IsEmpty()
	}))
}

// functionDataLogger is the logger of LazyLogging.
var functionDataLogger = logging.GetLogger("viper.silicon.supporters.functions.FunctionData")

// functionDataReplaceAnalysisLabels replaces dependency analysis labels by True to avoid errors.
func functionDataReplaceAnalysisLabels(t Term) Term {
	pre := func(term Term) (Term, bool) {
		if v, ok := term.(*Var); ok && DependencyAnalyzerObj.IsAnalysisLabel(v) {
			return TrueObj, true
		}
		return nil, false
	}
	// default argument: recursive = !pre.isDefinedAt(_)
	return t.Transform(pre, func(term Term) bool { _, ok := pre(term); return !ok }, rt.EmptyPF[Term, Term]())
}

/*
 * Properties resulting from phase 1 (well-definedness checking)
 */

func (x *FunctionData) TranslatedPres() []Term { x.requireOrdinaryFunctionData();
	return x.translatedPres.Get(func() []Term {
		rt.Assert(1 <= x.phase && x.phase <= 2, func() string { return fmt.Sprintf("Cannot translate precondition in phase %d", x.phase) })

		return x.expressionTranslatorField.TranslatePrecondition(x.program, x.programFunction.Pres(), x)
	})
}

func (x *FunctionData) PostConditionInfo(post silver.Exp) *DependencyAnalysisAxiomInfo { x.requireOrdinaryFunctionData();
	return NewDependencyAnalysisAxiomInfo(x.defaultAnalysisInfo.AddInfo(post.Info(), post).
		WithJoinInfo(silver.NewSimpleDependencyAnalysisJoin(silver.DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(post), silver.JoinType.Sink(), silver.EdgeType.Down(), false)), x.programFunction.Name())
}

func (x *FunctionData) TranslatedPosts() []Term { x.requireOrdinaryFunctionData();
	return x.translatedPosts.Get(func() []Term {
		return rt.Map1(x.TranslatedPostsWithInfo(), func(t rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) Term { return t.F1 })
	})
}

func (x *FunctionData) TranslatedPostsWithInfo() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] { x.requireOrdinaryFunctionData();
	return x.translatedPostsWithInfo.Get(func() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] {
		rt.Assert(x.phase == 1, func() string {
			return fmt.Sprintf("Postcondition axiom must be generated in phase 1, current phase is %d", x.phase)
		})
		if len(x.programFunction.Posts()) != 0 {
			var out []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]
			for _, post := range x.programFunction.Posts() {
				for _, p := range post.TopLevelConjuncts() {
					out = append(out, rt.T2(x.expressionTranslatorField.TranslatePostcondition(x.program, []silver.Exp{p}, x)[0], x.PostConditionInfo(p)))
				}
			}
			return out
		}
		return []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]{}
	})
}

func (x *FunctionData) PostAxiomWithInfo() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] { x.requireOrdinaryFunctionData();
	return x.postAxiomWithInfo.Get(func() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] {
		rt.Assert(x.phase == 1, func() string {
			return fmt.Sprintf("Postcondition axiom must be generated in phase 1, current phase is %d", x.phase)
		})

		if len(x.programFunction.Posts()) != 0 {
			pre := x.preconditionFunctionApplication
			bodyBindings := rt.MapOf(rt.T2[*Var, Term](x.formalResult, x.limitedFunctionApplication))

			wrapBody := func(body Term) Term { return LetObj.Apply(rt.T2[rt.Map[*Var, Term], Term](bodyBindings, body)) }

			if x.isAnalysisEnabled {
				nested := x.generateNestedDefinitionalAxioms().Iterator()
				axiom := Forall.Apply7(x.arguments, wrapBody(AndObj.Apply(nested...)), TriggerObj.Apply2(x.limitedFunctionApplication))
				out := []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]{rt.T2(x.functionEncoding.AdaptAxiom(axiom, x), x.bodyAnalysisInfo)}
				for _, p := range x.TranslatedPostsWithInfo() {
					q := Forall.Apply7(x.arguments, wrapBody(ImpliesObj.Apply(rt.T2[Term, Term](pre, p.F1))), TriggerObj.Apply2(x.limitedFunctionApplication))
					out = append(out, rt.T2(x.functionEncoding.AdaptAxiom(AndObj.Apply(q, TrueObj), x), p.F2))
				}
				return out
			}
			innermostBody := AndObj.Apply(rt.Concat(x.generateNestedDefinitionalAxioms().Iterator(), []Term{ImpliesObj.Apply(rt.T2[Term, Term](pre, AndObj.Apply(x.TranslatedPosts()...)))})...)
			axiom := Forall.Apply7(x.arguments, wrapBody(innermostBody), TriggerObj.Apply2(x.limitedFunctionApplication))
			return []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]{rt.T2(x.functionEncoding.AdaptAxiom(axiom, x), NewDependencyAnalysisAxiomInfo(x.defaultAnalysisInfo, x.programFunction.Name()))}
		}
		return []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]{}
	})
}

func (x *FunctionData) PostAxiom() []Term { x.requireOrdinaryFunctionData();
	return x.postAxiom.Get(func() []Term {
		return rt.Map1(x.PostAxiomWithInfo(), func(t rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) Term { return t.F1 })
	})
}

/*
 * Properties resulting from phase 2 (verification)
 */

func (x *FunctionData) PredicateTriggers() rt.Map[string, *App] { x.requireOrdinaryFunctionData();
	return x.predicateTriggers.Get(func() rt.Map[string, *App] {
		recursiveCallsAndUnfoldings := silver.Functions.RecursiveCallsAndSurroundingUnfoldings(x.programFunction)

		var outerUnfoldings []*silver.Unfolding
		for _, t := range recursiveCallsAndUnfoldings {
			if head, ok := rt.HeadOption(t.F2).Unpack(); ok {
				outerUnfoldings = append(outerUnfoldings, head)
			}
		}

		// predicateAccesses initially contains all predicate instances unfolded by the function
		var predicateAccesses []*silver.PredicateAccess
		if len(recursiveCallsAndUnfoldings) == 0 {
			predicateAccesses = []*silver.PredicateAccess{}
		} else {
			for _, u := range outerUnfoldings {
				predicateAccesses = append(predicateAccesses, rt.As[*silver.PredicateAccess](u.Acc().Loc()))
			}
		}

		// // Could add predicate instances from precondition as well, but currently not done (also not in Carbon)
		// predicateAccesses ++=
		//   programFunction.pres.flatMap(_.shallowCollect { case predAcc: ast.PredicateAccess => predAcc })

		// Only keep predicate instances whose arguments do not contain free variables
		functionArguments := rt.Map1(x.programFunction.FormalArgs(), func(a silver.AnyLocalVarDecl) silver.AbstractLocalVar {
			return rt.As[*silver.LocalVarDecl](a).LocalVar()
		})
		kept := []*silver.PredicateAccess{}
		for _, predAcc := range predicateAccesses {
			if rt.Forall(predAcc.Args(), func(arg silver.Exp) bool {
				return silver.Expressions.FreeVariablesExcluding(arg, functionArguments).IsEmpty()
			}) {
				kept = append(kept, predAcc)
			}
		}
		predicateAccesses = kept

		out := rt.EmptyMap[string, *App]()
		for _, predAcc := range predicateAccesses {
			predicate := x.program.FindPredicate(predAcc.PredicateName())
			triggerFunction := x.predicateData(predicate).TriggerFunction()

			/* TODO: Don't use translatePrecondition - refactor expressionTranslator */
			args := rt.Prepend(x.functionEncoding.PredicateTriggerStateArg(x, predAcc, x.expressionTranslatorField),
				x.expressionTranslatorField.TranslatePrecondition(x.program, predAcc.Args(), x))

			fapp := AppObj.Apply2(triggerFunction, args)

			out = out.Updated(predicate.Name(), fapp)
		}
		return out
	})
}

func (x *FunctionData) OptBody() rt.Option[Term] { x.requireOrdinaryFunctionData();
	return x.optBody.Get(func() rt.Option[Term] {
		rt.Assert(x.phase == 2, func() string {
			return fmt.Sprintf("Definitional axiom must be generated in phase 2, current phase is %d", x.phase)
		})

		return x.expressionTranslatorField.Translate2(x.program, x.programFunction, x)
	})
}

func (x *FunctionData) DefinitionalAxiomWithInfo() rt.Option[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]] { x.requireOrdinaryFunctionData();
	return x.definitionalAxiomWithInfo.Get(func() rt.Option[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]] {
		rt.Assert(x.phase == 2, func() string {
			return fmt.Sprintf("Definitional axiom must be generated in phase 2, current phase is %d", x.phase)
		})

		optBody, ok := x.OptBody().Unpack()
		if !ok {
			return rt.None[rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]]()
		}
		translatedBody := optBody
		pre := x.preconditionFunctionApplication
		nestedDefinitionalAxioms := x.generateNestedDefinitionalAxioms()
		body := AndObj.Apply(rt.Concat(nestedDefinitionalAxioms.Iterator(),
			[]Term{ImpliesObj.Apply(rt.T2[Term, Term](pre, AndObj.Apply(BuiltinEqualsObj.Apply(rt.T2[Term, Term](x.functionApplication, translatedBody)))))})...)

		actualPredicateTriggers := []*App{}
		if a, ok := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](x.programFunction.Info()).Unpack(); !ok || !silver.AnnotationInfo_Contains(a, "opaque") {
			actualPredicateTriggers = x.PredicateTriggers().Values()
		}

		return rt.Some(rt.T2(x.functionEncoding.AdaptAxiom(x.functionEncoding.DefinitionalAxiom(x, body, actualPredicateTriggers), x), x.bodyAnalysisInfo))
	})
}

func (x *FunctionData) DefinitionalAxiom() rt.Option[Term] { x.requireOrdinaryFunctionData();
	return x.definitionalAxiom.Get(func() rt.Option[Term] {
		if t, ok := x.DefinitionalAxiomWithInfo().Unpack(); ok {
			return rt.Some(t.F1)
		}
		return rt.None[Term]()
	})
}

func (x *FunctionData) BodyPreconditionPropagationAxiomWithInfo() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] { x.requireOrdinaryFunctionData();
	return x.bodyPreconditionPropagationAxiomWithInfo.Get(func() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] {
		pre := x.preconditionFunctionApplication
		var bodyPreconditions []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]
		if _, ok := x.programFunction.Body().Unpack(); ok {
			if translatedBody, ok := x.OptBody().Unpack(); ok {
				body := ImpliesObj.Apply(rt.T2[Term, Term](pre, FunctionPreconditionTransformer.Transform(translatedBody, x.program)))
				axiom := Forall.Apply7(x.arguments, body, TriggerObj.Apply2(x.functionApplication))
				bodyPreconditions = append(bodyPreconditions, rt.T2(x.functionEncoding.AdaptAxiom(axiom, x), x.bodyAnalysisInfo))
			}
		}
		return bodyPreconditions
	})
}

func (x *FunctionData) BodyPreconditionPropagationAxiom() []Term { x.requireOrdinaryFunctionData();
	return x.bodyPreconditionPropagationAxiom.Get(func() []Term {
		return rt.Map1(x.BodyPreconditionPropagationAxiomWithInfo(), func(t rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) Term { return t.F1 })
	})
}

func (x *FunctionData) PostPreconditionPropagationAxiomWithInfo() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] { x.requireOrdinaryFunctionData();
	return x.postPreconditionPropagationAxiomWithInfo.Get(func() []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] {
		pre := x.preconditionFunctionApplication
		if len(x.programFunction.Posts()) != 0 {
			bodyBindings := rt.MapOf(rt.T2[*Var, Term](x.formalResult, x.limitedFunctionApplication))
			bodies := rt.Map1(x.TranslatedPostsWithInfo(), func(tPost rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) rt.Tuple2[Term, *DependencyAnalysisAxiomInfo] {
				return rt.T2(LetObj.Apply(rt.T2[rt.Map[*Var, Term], Term](bodyBindings,
					ImpliesObj.Apply(rt.T2[Term, Term](pre, FunctionPreconditionTransformer.Transform(tPost.F1, x.program))))), tPost.F2)
			})
			var out []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]
			for _, b := range bodies {
				axiom := Forall.Apply7(x.arguments, b.F1, TriggerObj.Apply2(x.limitedFunctionApplication))
				out = append(out, rt.T2(x.functionEncoding.AdaptAxiom(axiom, x), b.F2))
			}
			return out
		}
		return []rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]{}
	})
}

func (x *FunctionData) PostPreconditionPropagationAxiom() []Term { x.requireOrdinaryFunctionData();
	return x.postPreconditionPropagationAxiom.Get(func() []Term {
		return rt.Map1(x.PostPreconditionPropagationAxiomWithInfo(), func(t rt.Tuple2[Term, *DependencyAnalysisAxiomInfo]) Term { return t.F1 })
	})
}
