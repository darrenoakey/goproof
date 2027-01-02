// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/interfaces/Verification.scala

package silicon

import (
	"strconv"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

/*
 * Results
 */

/* TODO: Extract appropriate interfaces and then move the implementations
 *       outside of the interfaces package.
 */

/* TODO: Make VerificationResult immutable */
type VerificationResult interface {
	Is_VerificationResult()
	IsFatal() bool
	AndAnd(other func() VerificationResult) VerificationResult
	Combine(other func() VerificationResult, alwaysWaitForOther bool) VerificationResult
	ContinueVerification() bool
	Previous() []VerificationResult
	SetPrevious(v []VerificationResult)
	IsReported() bool
	SetIsReported(v bool)
	IntraproceduralGraphResult() rt.Option[*IntraproceduralGraphResult]
	SetIntraproceduralGraphResult(v rt.Option[*IntraproceduralGraphResult])
}

// VerificationResultBase holds the state and the concrete members of the sealed abstract class VerificationResult.
type VerificationResultBase struct {
	rt.SelfHolder
 sourceVerification *sourceSiliconVerificationOwner
	previous                   []VerificationResult //Sets had problems with equality
	continueVerification       bool
	isReported                 bool
	intraproceduralGraphResult rt.Option[*IntraproceduralGraphResult]
}

func (*VerificationResultBase) Is_VerificationResult() {}

// VerificationResultInit sets the initial values of the vals and vars of VerificationResult.
func (b *VerificationResultBase) VerificationResultInit() {
 if b.sourceVerification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon result reinit held"})}
	b.previous = []VerificationResult{}
	b.continueVerification = true
	b.isReported = false
	b.intraproceduralGraphResult = rt.None[*IntraproceduralGraphResult]()
}

func (b *VerificationResultBase) ContinueVerification() bool { return b.continueVerification }

func (b *VerificationResultBase) Previous() []VerificationResult { if b.sourceVerification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon previous projection held"})};return b.previous }

func (b *VerificationResultBase) SetPrevious(v []VerificationResult) { if b.sourceVerification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon previous assignment held"})};b.previous = v }

func (b *VerificationResultBase) IsReported() bool { return b.isReported }

func (b *VerificationResultBase) SetIsReported(v bool) { b.isReported = v }

func (b *VerificationResultBase) IntraproceduralGraphResult() rt.Option[*IntraproceduralGraphResult] {
 if b.sourceVerification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon graph Option projection held"})}
	return b.intraproceduralGraphResult
}

func (b *VerificationResultBase) SetIntraproceduralGraphResult(v rt.Option[*IntraproceduralGraphResult]) {
 if b.sourceVerification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon graph Option assignment held"})}
	b.intraproceduralGraphResult = v
}

/* Attention: Parameter 'other' of 'combine' is a function! That is, the following
 * statements
 *   println(other)
 *   println(other)
 * will invoke the function twice, which might not be what you really want!
 */
func (b *VerificationResultBase) Combine(other func() VerificationResult, alwaysWaitForOther bool) VerificationResult {
	self := b.Self().(VerificationResult)
 if b.sourceVerification!=nil{v,k:=sourceSiliconResultCombine(self,func()(VerificationResult,bool){return other(),true},alwaysWaitForOther);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon combine"})};return v}
	if self.ContinueVerification() {
		r := other()
		/* Result of combining a failure with a non failure should be a failure.
		 *  When combining two failures, the failure with 'continueVerification'
		 *  set to false (if any) should be the 'head' result */
		_, thisFatal := self.(FatalResult)
		_, rFatal := r.(FatalResult)
		_, rNonFatal := r.(NonFatalResult)
		if (thisFatal && (rFatal || rNonFatal)) && r.ContinueVerification() {
			self.SetPrevious(rt.Concat(rt.Append(self.Previous(), r), r.Previous()))
			return self
		}
		r.SetPrevious(rt.Concat(rt.Append(r.Previous(), self), self.Previous()))
		return r
	} else {
		if alwaysWaitForOther {
			// force evaluation
			other()
		}
		return self
	}
}

type FatalResult interface {
	VerificationResult
	Is_FatalResult()
}

// FatalResultBase holds the concrete members of the sealed abstract class FatalResult.
type FatalResultBase struct {
	VerificationResultBase
}

func (*FatalResultBase) Is_FatalResult() {}

func (*FatalResultBase) IsFatal() bool { return true }

func (b *FatalResultBase) AndAnd(other func() VerificationResult) VerificationResult {
	return b.Self().(VerificationResult)
}

type NonFatalResult interface {
	VerificationResult
	Is_NonFatalResult()
}

// NonFatalResultBase holds the concrete members of the sealed abstract class NonFatalResult.
type NonFatalResultBase struct {
	VerificationResultBase
}

func (*NonFatalResultBase) Is_NonFatalResult() {}

func (*NonFatalResultBase) IsFatal() bool { return false }

/* Attention: Parameter 'other' of '&&' is a function! That is, the following
 * statements
 *   println(other)
 *   println(other)
 * will invoke the function twice, which might not be what you really want!
 */
func (b *NonFatalResultBase) AndAnd(other func() VerificationResult) VerificationResult {
	self := b.Self().(VerificationResult)
 if b.sourceVerification!=nil{v,k:=sourceSiliconResultAnd(self,func()(VerificationResult,bool){return other(),true});if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon nonfatal and"})};return v}
	r := other()
	r.SetPrevious(rt.Concat(rt.Append(r.Previous(), self), self.Previous()))
	return r
}

type Success struct {
	NonFatalResultBase
}

func NewSuccess() *Success {
	x := &Success{}
	x.InitSelf(x)
	x.VerificationResultInit()
	return x
}

func (*Success) ProductPrefix() string  { return "Success" }
func (x *Success) ProductElements() []any { if x.sourceVerification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon Success product held"})};return nil }
func (*Success) String() string         { return "Success" }

type Unreachable struct {
	NonFatalResultBase
}

func NewUnreachable() *Unreachable {
	x := &Unreachable{}
	x.InitSelf(x)
	x.VerificationResultInit()
	return x
}

func (*Unreachable) ProductPrefix() string  { return "Unreachable" }
func (x *Unreachable) ProductElements() []any { if x.sourceVerification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon Unreachable product held"})};return nil }
func (*Unreachable) String() string         { return "Unreachable" }

type Failure struct {
	FatalResultBase
	message  silver.VerificationError
	toString rt.Lazy[string]
}

func NewFailure(message silver.VerificationError, continueVerification bool) *Failure {
	x := &Failure{}
	x.InitSelf(x)
	x.VerificationResultInit()
	x.message = message
	x.continueVerification = continueVerification
	return x
}

func (x *Failure) Message() silver.VerificationError { return x.message }

func (x *Failure) String() string {
 if x.sourceVerification!=nil{v,k:=sourceSiliconFailureString(x);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon Failure string"})};return v}
	return x.toString.Get(func() string { return x.message.ReadableMessage() })
}

func (*Failure) ProductPrefix() string { return "Failure" }

func (x *Failure) ProductElements() []any {
 if x.sourceVerification!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source Silicon Failure product held"})}
	return []any{x.message, x.ContinueVerification()}
}

type SiliconFailureContext struct {
 sourceContext *sourceSiliconFailureContextOwner
	branchConditions   []silver.Exp
	counterExample     rt.Option[silver.Counterexample]
	reasonUnknown      rt.Option[string]
	branchConditionStr rt.Lazy[string]
	counterExampleStr  rt.Lazy[string]
	reasonUnknownStr   rt.Lazy[string]
	toString           rt.Lazy[string]
}

func NewSiliconFailureContext(branchConditions []silver.Exp, counterExample rt.Option[silver.Counterexample], reasonUnknown rt.Option[string]) *SiliconFailureContext {
	return &SiliconFailureContext{
		branchConditions: branchConditions,
		counterExample:   counterExample,
		reasonUnknown:    reasonUnknown,
	}
}

func (*SiliconFailureContext) Is_FailureContext() {}

func (x *SiliconFailureContext) BranchConditions() []silver.Exp { x.requireOrdinaryFailureContext(); return x.branchConditions }

func (x *SiliconFailureContext) CounterExample() rt.Option[silver.Counterexample] { x.requireOrdinaryFailureContext();
	return x.counterExample
}

func (x *SiliconFailureContext) ReasonUnknown() rt.Option[string] { x.requireOrdinaryFailureContext(); return x.reasonUnknown }

func (x *SiliconFailureContext) BranchConditionString() string {
 if x.sourceContext!=nil{v,k:=sourceSiliconFailureContextString(x,1);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SiliconFailureContext String owner held"})};return v}
	return x.branchConditionStr.Get(func() string {
		if len(x.branchConditions) > 0 {
			bcs := []string{}
			for _, bc := range x.branchConditions {
				bcs = append(bcs, rt.Str(bc)+" [ "+rt.Str(bc.Pos())+" ] ")
			}
			branchConditionsString := rt.MkString(bcs, "\t\t", " ~~> ", "")

			return "\n\t\tunder branch conditions:\n" + branchConditionsString
		} else {
			return ""
		}
	})
}

func (x *SiliconFailureContext) CounterExampleString() string {
 if x.sourceContext!=nil{v,k:=sourceSiliconFailureContextString(x,2);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SiliconFailureContext String owner held"})};return v}
	return x.counterExampleStr.Get(func() string {
		return x.counterExample.Fold(func() string { return "" }, func(ce silver.Counterexample) string {
			return "\n\t\tcounterexample:\n" + rt.Str(ce)
		})
	})
}

func (x *SiliconFailureContext) ReasonUnknownString() string {
 if x.sourceContext!=nil{v,k:=sourceSiliconFailureContextString(x,3);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SiliconFailureContext String owner held"})};return v}
	return x.reasonUnknownStr.Get(func() string {
		if x.reasonUnknown.IsDefined() {
			return "\nPotential prover incompleteness: " + x.reasonUnknown.Get()
		} else {
			return ""
		}
	})
}

func (x *SiliconFailureContext) String() string {
 if x.sourceContext!=nil{v,k:=sourceSiliconFailureContextString(x,4);if !k{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected SiliconFailureContext String owner held"})};return v}
	return x.toString.Get(func() string {
		return x.BranchConditionString() + x.CounterExampleString() + x.ReasonUnknownString()
	})
}

func (*SiliconFailureContext) ProductPrefix() string { return "SiliconFailureContext" }

func (x *SiliconFailureContext) ProductElements() []any { x.requireOrdinaryFailureContext();
	return []any{x.branchConditions, x.counterExample, x.reasonUnknown}
}

type SiliconDebuggingFailureContext struct {
	branchConditions    []Term
	branchConditionExps []rt.Tuple2[silver.Exp, silver.Exp]
	counterExample      rt.Option[silver.Counterexample]
	reasonUnknown       rt.Option[string]
	state               rt.Option[*State]
	verifier            rt.Option[Verifier]
	proverDecls         []string
	preambleAssumptions []*DebugAxiom
	macroDecls          []*MacroDecl
	functionDecls       rt.Set[*FunctionDecl]
	assumptions         *InsertionOrderedSet[DebugExp]
	failedAssertion     Term
	failedAssertionExp  DebugExp
}

func NewSiliconDebuggingFailureContext(branchConditions []Term,
	branchConditionExps []rt.Tuple2[silver.Exp, silver.Exp],
	counterExample rt.Option[silver.Counterexample],
	reasonUnknown rt.Option[string],
	state rt.Option[*State],
	verifier rt.Option[Verifier],
	proverDecls []string,
	preambleAssumptions []*DebugAxiom,
	macroDecls []*MacroDecl,
	functionDecls rt.Set[*FunctionDecl],
	assumptions *InsertionOrderedSet[DebugExp],
	failedAssertion Term,
	failedAssertionExp DebugExp) *SiliconDebuggingFailureContext {
	return &SiliconDebuggingFailureContext{
		branchConditions:    branchConditions,
		branchConditionExps: branchConditionExps,
		counterExample:      counterExample,
		reasonUnknown:       reasonUnknown,
		state:               state,
		verifier:            verifier,
		proverDecls:         proverDecls,
		preambleAssumptions: preambleAssumptions,
		macroDecls:          macroDecls,
		functionDecls:       functionDecls,
		assumptions:         assumptions,
		failedAssertion:     failedAssertion,
		failedAssertionExp:  failedAssertionExp,
	}
}

func (*SiliconDebuggingFailureContext) Is_FailureContext() {}

func (x *SiliconDebuggingFailureContext) String() string { return "" }

func (*SiliconDebuggingFailureContext) ProductPrefix() string {
	return "SiliconDebuggingFailureContext"
}

func (x *SiliconDebuggingFailureContext) ProductElements() []any {
	return []any{x.branchConditions, x.branchConditionExps, x.counterExample, x.reasonUnknown, x.state,
		x.verifier, x.proverDecls, x.preambleAssumptions, x.macroDecls, x.functionDecls, x.assumptions,
		x.failedAssertion, x.failedAssertionExp}
}

type SiliconCounterexample interface {
	silver.Counterexample
	Is_SiliconCounterexample()
	InternalStore() Store
	Store() rt.Map[string, rt.Tuple2[Term, rt.Option[silver.Exp]]]
	WithStore(s Store) SiliconCounterexample
}

// SiliconCounterexampleBase holds the lazy val store of the trait SiliconCounterexample.
type SiliconCounterexampleBase struct {
	rt.SelfHolder
	store rt.Lazy[rt.Map[string, rt.Tuple2[Term, rt.Option[silver.Exp]]]]
}

func (*SiliconCounterexampleBase) Is_Counterexample() {}

func (*SiliconCounterexampleBase) Is_SiliconCounterexample() {}

func (b *SiliconCounterexampleBase) Store() rt.Map[string, rt.Tuple2[Term, rt.Option[silver.Exp]]] {
	return b.store.Get(func() rt.Map[string, rt.Tuple2[Term, rt.Option[silver.Exp]]] {
		self := b.Self().(SiliconCounterexample)
		es := []rt.Tuple2[string, rt.Tuple2[Term, rt.Option[silver.Exp]]]{}
		for _, e := range self.InternalStore().Values().Entries() {
			es = append(es, rt.T2(e.F1.Name(), e.F2))
		}
		return rt.MapOf(es...)
	})
}

type SiliconNativeCounterexample struct {
	SiliconCounterexampleBase
	internalStore Store
	heap          []Chunk
	oldHeaps      rt.Map[string, []Chunk]
	model         *silver.Model
}

func NewSiliconNativeCounterexample(internalStore Store, heap []Chunk, oldHeaps rt.Map[string, []Chunk], model *silver.Model) *SiliconNativeCounterexample {
	x := &SiliconNativeCounterexample{internalStore: internalStore, heap: heap, oldHeaps: oldHeaps, model: model}
	x.InitSelf(x)
	return x
}

func (x *SiliconNativeCounterexample) InternalStore() Store { return x.internalStore }

func (x *SiliconNativeCounterexample) Model() *silver.Model { return x.model }

func (x *SiliconNativeCounterexample) WithStore(s Store) SiliconCounterexample {
	return NewSiliconNativeCounterexample(s, x.heap, x.oldHeaps, x.model)
}

// String is the compiler-generated toString of the case class.
func (x *SiliconNativeCounterexample) String() string {
	return rt.MkString(x.ProductElements(), x.ProductPrefix()+"(", ",", ")")
}

func (*SiliconNativeCounterexample) ProductPrefix() string { return "SiliconNativeCounterexample" }

func (x *SiliconNativeCounterexample) ProductElements() []any {
	return []any{x.internalStore, x.heap, x.oldHeaps, x.model}
}

type SiliconVariableCounterexample struct {
	SiliconCounterexampleBase
	internalStore Store
	nativeModel   *silver.Model
	model         *silver.Model
}

func NewSiliconVariableCounterexample(internalStore Store, nativeModel *silver.Model) *SiliconVariableCounterexample {
	x := &SiliconVariableCounterexample{internalStore: internalStore, nativeModel: nativeModel}
	x.InitSelf(x)
	// override val model: Model = { ... } is computed in the constructor.
	x.model = siliconVariableCounterexampleModel(internalStore, nativeModel)
	return x
}

func siliconVariableCounterexampleModel(internalStore Store, nativeModel *silver.Model) *silver.Model {
	variableValues := rt.EmptyMap[string, silver.ModelEntry]()
	for _, e := range internalStore.Values().Entries() {
		k, v := e.F1, e.F2
		if vv, ok := v.F1.(*Var); ok && nativeModel.Entries().Contains(vv.String()) {
			variableValues = variableValues.Updated(k.Name(), nativeModel.Entries().Apply(vv.String()))
		}
	}
	constantValues := rt.EmptyMap[string, silver.ModelEntry]()
	for _, e := range internalStore.Values().Entries() {
		k, v := e.F1, e.F2
		switch t := v.F1.(type) {
		case *IntLiteral:
			constantValues = constantValues.Updated(k.Name(), silver.NewConstantEntry(t.String()))
		case BooleanLiteral:
			constantValues = constantValues.Updated(k.Name(), silver.NewConstantEntry(t.String()))
		}
	}

	return silver.NewModel(variableValues.PlusPlus(constantValues))
}

func (x *SiliconVariableCounterexample) InternalStore() Store { return x.internalStore }

func (x *SiliconVariableCounterexample) Model() *silver.Model { return x.model }

func (x *SiliconVariableCounterexample) WithStore(s Store) SiliconCounterexample {
	return NewSiliconVariableCounterexample(s, x.nativeModel)
}

// String is the compiler-generated toString of the case class.
func (x *SiliconVariableCounterexample) String() string {
	return rt.MkString(x.ProductElements(), x.ProductPrefix()+"(", ",", ")")
}

func (*SiliconVariableCounterexample) ProductPrefix() string {
	return "SiliconVariableCounterexample"
}

func (x *SiliconVariableCounterexample) ProductElements() []any {
	return []any{x.internalStore, x.nativeModel}
}

type SiliconMappedCounterexample struct {
	SiliconCounterexampleBase
	internalStore Store
	heap          []Chunk
	oldHeaps      rt.Map[string, Heap]
	nativeModel   *silver.Model
	program       *silver.Program
	converter     *Converter
	model         *silver.Model
	interpreter   ModelInterpreter[ExtractedModelEntry, []ExtractedModelEntry]
	heapNames     rt.Map[silver.ValueEntry, string]
	toString      rt.Lazy[string]
}

func NewSiliconMappedCounterexample(internalStore Store, heap []Chunk, oldHeaps rt.Map[string, Heap], nativeModel *silver.Model, program *silver.Program) *SiliconMappedCounterexample {
	x := &SiliconMappedCounterexample{internalStore: internalStore, heap: heap, oldHeaps: oldHeaps, nativeModel: nativeModel, program: program}
	x.InitSelf(x)
	x.converter = NewConverter(nativeModel, internalStore, heap, oldHeaps, program)
	x.model = nativeModel
	x.interpreter = NewGenericDomainInterpreter(x.converter)
	x.heapNames = rt.EmptyMap[silver.ValueEntry, string]()
	return x
}

func (x *SiliconMappedCounterexample) InternalStore() Store { return x.internalStore }

func (x *SiliconMappedCounterexample) Model() *silver.Model { return x.model }

func (x *SiliconMappedCounterexample) String() string {
	return x.toString.Get(func() string {
		extractedModel := x.converter.ExtractedModel()
		bufModels := []string{}
		for _, e := range x.converter.ModelAtLabel().Entries() {
			bufModels = append(bufModels, "model at label "+e.F1+":\n"+rt.Str(x.interpret(e.F2)))
		}
		bufModelsStr := rt.MkString(bufModels, "", "\n", "")
		bufDomains, bufNonDomainFunctions := x.functionsToString()
		return bufModelsStr + "\non return: \n" + rt.Str(x.interpret(extractedModel)) + " " + bufDomains + " " + bufNonDomainFunctions
	})
}

func (x *SiliconMappedCounterexample) interpret(t *ExtractedModel) *ExtractedModel {
	es := rt.EmptyMap[string, ExtractedModelEntry]()
	for _, e := range t.Entries().Entries() {
		es = es.Updated(e.F1, x.interpret2(e.F2))
	}
	return NewExtractedModel(es)
}

func (x *SiliconMappedCounterexample) interpret2(t ExtractedModelEntry) ExtractedModelEntry {
	return x.interpreter.Interpret(t, []ExtractedModelEntry{})
}

func (x *SiliconMappedCounterexample) functionsToString() (string, string) {
	//extractedModel.entries should be a bijection so we can invert the map
	//Since we only care about ref entries we can remove everything else
	invEntries := rt.EmptyMap[string, string]()
	for _, e := range x.converter.ExtractedModel().Entries().Entries() {
		name, entry := e.F1, e.F2
		switch en := entry.(type) {
		case *RefEntry:
			invEntries = invEntries.Updated(en.Name(), name)
		case *NullRefEntry:
			invEntries = invEntries.Updated(en.Name(), name)
		}
	}

	replaceDomainFunction := []*DomainEntry{}
	for _, d := range x.converter.Domains() {
		replaceDomainFunction = append(replaceDomainFunction, NewDomainEntry(d.Name(), d.Types(), x.renameFunctions(d.Functions(), invEntries)))
	}
	bufDomains := ""
	if len(replaceDomainFunction) > 0 {
		strs := []string{}
		for _, domain := range replaceDomainFunction {
			strs = append(strs, rt.Str(domain))
		}
		bufDomains = "\nDomain: \n" + rt.MkString(strs, "", "\n", "")
	}

	replaceNonDomainFunctions := x.renameFunctions(x.converter.NonDomainFunctions(), invEntries)
	bufNonDomainFunctions := ""
	if len(replaceNonDomainFunctions) > 0 {
		strs := []string{}
		for _, fn := range replaceNonDomainFunctions {
			strs = append(strs, rt.Str(fn))
		}
		bufNonDomainFunctions = "\nFunctions: \n" + rt.MkString(strs, "", "\n", "")
	}
	return bufDomains, bufNonDomainFunctions
}

func (x *SiliconMappedCounterexample) renameFunctions(fn []*ExtractedFunction, invEntries rt.Map[string, string]) []*ExtractedFunction {
	out := []*ExtractedFunction{}
	for _, f := range fn {
		optionsNew := rt.EmptyMap[[]ExtractedModelEntry, ExtractedModelEntry]()
		for _, x0 := range f.Options().Entries() {
			renamed := []ExtractedModelEntry{}
			for _, y := range x0.F1 {
				renamed = append(renamed, x.renameFunction(y, invEntries))
			}
			optionsNew = optionsNew.Updated(renamed, x.renameFunction(x0.F2, invEntries))
		}
		defaultNew := x.renameFunction(f.Default(), invEntries)
		out = append(out, NewExtractedFunction(f.Fname(), f.Argtypes(), f.ReturnType(), optionsNew, defaultNew))
	}
	return out
}

func (x *SiliconMappedCounterexample) renameFunction(entry ExtractedModelEntry, invEntries rt.Map[string, string]) ExtractedModelEntry {
	switch en := entry.(type) {
	case *VarEntry:
		return NewVarEntry(invEntries.GetOrElse(en.Name(), func() string { return en.Name() }), en.Sort())
	case *UnprocessedModelEntry:
		switch un := en.Entry().(type) {
		case *silver.ApplicationEntry:
			if un.Name() == "$Snap.combine" && len(un.Arguments()) == 2 {
				return x.renameSnap(un)
			}
		case *silver.ConstantEntry:
			if un.Value() == "$Snap.unit" {
				return x.renameSnap(un)
			}
		}
		return entry
	default:
		return entry
	}
}

func (x *SiliconMappedCounterexample) renameSnap(entry silver.ValueEntry) ExtractedModelEntry {
	if !x.heapNames.Contains(entry) {
		x.heapNames = x.heapNames.Updated(entry, "hp_"+strconv.Itoa(x.heapNames.Len()))
	}
	return NewUnprocessedModelEntry(silver.NewConstantEntry(x.heapNames.Get(entry).Get()))
}

func (x *SiliconMappedCounterexample) WithStore(s Store) SiliconCounterexample {
	return NewSiliconMappedCounterexample(s, x.heap, x.oldHeaps, x.nativeModel, x.program)
}

func (*SiliconMappedCounterexample) ProductPrefix() string { return "SiliconMappedCounterexample" }

func (x *SiliconMappedCounterexample) ProductElements() []any {
	return []any{x.internalStore, x.heap, x.oldHeaps, x.nativeModel, x.program}
}

func (x *SiliconDebuggingFailureContext) BranchConditions() []Term { return x.branchConditions }

func (x *SiliconDebuggingFailureContext) BranchConditionExps() []rt.Tuple2[silver.Exp, silver.Exp] {
	return x.branchConditionExps
}

func (x *SiliconDebuggingFailureContext) CounterExample() rt.Option[silver.Counterexample] {
	return x.counterExample
}

func (x *SiliconDebuggingFailureContext) ReasonUnknown() rt.Option[string] { return x.reasonUnknown }

func (x *SiliconDebuggingFailureContext) State() rt.Option[*State] { return x.state }

func (x *SiliconDebuggingFailureContext) Verifier() rt.Option[Verifier] { return x.verifier }

func (x *SiliconDebuggingFailureContext) ProverDecls() []string { return x.proverDecls }

func (x *SiliconDebuggingFailureContext) PreambleAssumptions() []*DebugAxiom {
	return x.preambleAssumptions
}

func (x *SiliconDebuggingFailureContext) MacroDecls() []*MacroDecl { return x.macroDecls }

func (x *SiliconDebuggingFailureContext) FunctionDecls() rt.Set[*FunctionDecl] {
	return x.functionDecls
}

func (x *SiliconDebuggingFailureContext) Assumptions() *InsertionOrderedSet[DebugExp] {
	return x.assumptions
}

func (x *SiliconDebuggingFailureContext) FailedAssertion() Term { return x.failedAssertion }

func (x *SiliconDebuggingFailureContext) FailedAssertionExp() DebugExp { return x.failedAssertionExp }

func (x *SiliconNativeCounterexample) Heap() []Chunk { return x.heap }

func (x *SiliconNativeCounterexample) OldHeaps() rt.Map[string, []Chunk] { return x.oldHeaps }

func (x *SiliconVariableCounterexample) NativeModel() *silver.Model { return x.nativeModel }

func (x *SiliconMappedCounterexample) Heap() []Chunk { return x.heap }

func (x *SiliconMappedCounterexample) OldHeaps() rt.Map[string, Heap] { return x.oldHeaps }

func (x *SiliconMappedCounterexample) NativeModel() *silver.Model { return x.nativeModel }

func (x *SiliconMappedCounterexample) Program() *silver.Program { return x.program }

func (x *SiliconMappedCounterexample) Converter() *Converter { return x.converter }

func (x *SiliconMappedCounterexample) Interpreter() ModelInterpreter[ExtractedModelEntry, []ExtractedModelEntry] {
	return x.interpreter
}
