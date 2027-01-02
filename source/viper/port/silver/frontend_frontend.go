// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/frontend/Frontend.scala

package silver

import (
	"gobra-direct/viper/deps/logging"
    "gobra-direct/viper/deps/sourcewriterlist"
	"gobra-direct/viper/rt"
)

// Frontend is a translator for some programming language that produces a Viper program (which then in turn can be
// verified using a Viper verifier).
type Frontend interface {
	Is_Frontend()
	// Init initializes this translator with a given verifier. Only meant to be called once.
	Init(verifier Verifier)
	// Reset resets the translator, and sets the input program. Can be called many times to verify multiple programs
	// using the same verifier.
	Reset(input []*rt.Path)
	// ResetMessages resets any messages recorded internally (errors from previous program translations, etc.)
	ResetMessages()
	// Reporter is the message interface which enables (potentially dynamic) feedback from the backend.
	//
	// The reporter object can be passed as an argument of the Frontend implementation's constructor.
	//
	// The default implementation StdIOReporter will print the reported messages to STDOUT.
	Reporter() Reporter
	// Phases are the phases of the frontend which execute sequentially.
	Phases() []*Phase
	// RunAllPhases executes all phases of the frontend sequentially.
	RunAllPhases()
	// RunOnly executes only the specified phase of the frontend. The specified phase must be a phase of the frontend.
	// Prerequisites must be met, like running previous phases successfully.
	RunOnly(phase *Phase)
	// RunFrom executes each phase of the frontend, from the specified phase up to the last one. The specified phase
	// must be a phase of the frontend. Prerequisites must be met, like running phases prior to the specified one successfully.
	RunFrom(phase *Phase)
	// RunTo executes each phase of the frontend, from the first phase up to the specified one. The specified phase
	// must be a phase of the frontend.
	RunTo(phase *Phase)
	// RunRange executes each phase in the range specified by a pair of phases. Both phases must be phases of the
	// frontend. Prerequisites must be met, like running phases prior to 'from' phase successfully.
	RunRange(from *Phase, to *Phase)
	// Result is the result of the verification attempt (only available after parse, typecheck, translate and verify
	// have been called).
	Result() VerificationResult
	// Logger is the logger of the frontend.
	Logger() *logging.Logger
}

// FrontendBase holds the state and default members of the trait Frontend.
type FrontendBase struct {
	rt.SelfHolder
	reporter Reporter
	logger   *logging.Logger
}

// Reporter is the val reporter: Reporter = StdIOReporter().
func (b *FrontendBase) Reporter() Reporter { return b.reporter }

// Logger is the val logger = LoggerFactory.getLogger(getClass.getName).
func (b *FrontendBase) Logger() *logging.Logger { return b.logger }

// RunAllPhases executes all phases of the frontend sequentially.
func (b *FrontendBase) RunAllPhases() {
    self:=b.Self().(Frontend)
    if o,ok:=self.(interface{sourceFrontendPhases()(sourcewriterlist.List[*Phase],bool,bool)});ok{
        phases,marked,known:=o.sourceFrontendPhases()
        if marked{
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend phases"})}
            phases.Each(func(ph *Phase){self.Logger().Trace("Frontend: running phase "+ph.Name());ph.F()()})
            return
        }
    }
	for _, ph := range self.Phases() {
		self.Logger().Trace("Frontend: running phase " + ph.Name())
		ph.F()()
	}
}

// RunOnly executes only the specified phase of the frontend.
func (b *FrontendBase) RunOnly(phase *Phase) {
	self := b.Self().(Frontend)
	frontendAssertPhase(self, phase)
	phase.F()()
}

// RunFrom executes each phase of the frontend, from the specified phase up to the last one.
func (b *FrontendBase) RunFrom(phase *Phase) {
	self := b.Self().(Frontend)
	phases := self.Phases()
	b.Self().(Frontend).RunRange(phase, phases[len(phases)-1])
}

// RunTo executes each phase of the frontend, from the first phase up to the specified one.
func (b *FrontendBase) RunTo(phase *Phase) {
	self := b.Self().(Frontend)
	b.Self().(Frontend).RunRange(self.Phases()[0], phase)
}

// RunRange executes each phase in the range specified by a pair of phases.
func (b *FrontendBase) RunRange(from *Phase, to *Phase) {
	self := b.Self().(Frontend)
	frontendAssertPhase(self, from)
	frontendAssertPhase(self, to)
	phases := self.Phases()
	fromIdx, toIdx := -1, -1
	for i, p := range phases {
		if rt.Same(p, from) {
			fromIdx = i
		}
		if rt.Same(p, to) {
			toIdx = i
		}
	}
	for _, p := range rt.Drop(rt.Take(phases, toIdx+1), fromIdx) { // phases.slice(from, to + 1)
		p.F()()
	}
}

// frontendAssertPhase is the private def assertPhase(phase: Phase).
func frontendAssertPhase(self Frontend, phase *Phase) {
	present := false
	for _, p := range self.Phases() {
		if rt.Same(p, phase) {
			present = true
			break
		}
	}
	rt.Assert(present, func() string {
		return "The phase " + phase.Name() + " is not one of the phases of the frontend"
	})
}

// Phase is the case class Phase(name: String, f: () => Unit).
type Phase struct {
	name string
	f    func()
}

func NewPhase(name string, f func()) *Phase {
	return &Phase{name: name, f: f}
}

func (x *Phase) Name() string           { return x.name }
func (x *Phase) F() func()              { return x.f }
func (*Phase) ProductPrefix() string    { return "Phase" }
func (x *Phase) ProductElements() []any { return []any{x.name, x.f} }

// DefaultPhases is the trait DefaultPhases extends Frontend.
type DefaultPhases interface {
	Frontend
	Is_DefaultPhases()
	Parsing() *Phase
	SemanticAnalysis() *Phase
	Translation() *Phase
	ConsistencyCheck() *Phase
	Verification() *Phase
	// Parsing2 is def parsing(): Unit.
	Parsing2()
	// SemanticAnalysis2 is def semanticAnalysis(): Unit.
	SemanticAnalysis2()
	// Translation2 is def translation(): Unit.
	Translation2()
	// ConsistencyCheck2 is def consistencyCheck(): Unit.
	ConsistencyCheck2()
	// Verification2 is def verification(): Unit.
	Verification2()
}

// DefaultPhasesBase holds the phase values of the trait DefaultPhases.
// In Scala DefaultPhases extends Frontend, so the Go base linearises over FrontendBase.
type DefaultPhasesBase struct {
	FrontendBase
	parsingPhase          *Phase
	semanticAnalysisPhase *Phase
	translationPhase      *Phase
	consistencyCheckPhase *Phase
	verificationPhase     *Phase
    sourceDefaultPhases sourcewriterlist.List[*Phase]
    sourceDefaultPhaseSelf DefaultPhases
    sourceAPIPhaseOverride sourcewriterlist.List[*Phase]
    sourceAPIPhaseSelf DefaultPhases
    sourceAPIDummyInputFilename string
}

func (*DefaultPhasesBase) Is_DefaultPhases() {}
func (*DefaultPhasesBase) Is_Frontend()      {}

// InitDefaultPhases creates the phase values, in source order, once the outer object is self-bound.
func (b *DefaultPhasesBase) InitDefaultPhases() {
    b.sourceDefaultPhases=sourcewriterlist.List[*Phase]{};b.sourceDefaultPhaseSelf=nil
    b.sourceAPIPhaseOverride=sourcewriterlist.List[*Phase]{};b.sourceAPIPhaseSelf=nil;b.sourceAPIDummyInputFilename=""
	// The methods are looked up on every run, so that a subclass that re-initialises
	// Self() after this base constructor still gets its overrides called.
	self := func() DefaultPhases { return b.Self().(DefaultPhases) }
	b.parsingPhase = NewPhase("Parsing", func() { self().Parsing2() })
	b.semanticAnalysisPhase = NewPhase("Semantic Analysis", func() { self().SemanticAnalysis2() })
	b.translationPhase = NewPhase("Translation", func() { self().Translation2() })
	b.consistencyCheckPhase = NewPhase("Consistency Check", func() { self().ConsistencyCheck2() })
	b.verificationPhase = NewPhase("Verification", func() { self().Verification2() })
}

func (b *DefaultPhasesBase) Parsing() *Phase          { return b.parsingPhase }
func (b *DefaultPhasesBase) SemanticAnalysis() *Phase { return b.semanticAnalysisPhase }
func (b *DefaultPhasesBase) Translation() *Phase      { return b.translationPhase }
func (b *DefaultPhasesBase) ConsistencyCheck() *Phase { return b.consistencyCheckPhase }
func (b *DefaultPhasesBase) Verification() *Phase     { return b.verificationPhase }

// Phases is val phases = Seq(Parsing, SemanticAnalysis, Translation, ConsistencyCheck, Verification).
func (b *DefaultPhasesBase) Phases() []*Phase {
	return []*Phase{b.parsingPhase, b.semanticAnalysisPhase, b.translationPhase, b.consistencyCheckPhase, b.verificationPhase}
}

// SingleFileFrontend is the trait SingleFileFrontend. Its reset(files) implements Frontend.reset, so it
// keeps that Go name (Reset); reset(file) is Reset3, the name DefaultFrontend uses for its override.
type SingleFileFrontend interface {
	Is_SingleFileFrontend()
	Reset3(file *rt.Path)
	Reset(files []*rt.Path)
}

type SingleFileFrontendBase struct{}

func (*SingleFileFrontendBase) Is_SingleFileFrontend() {}

// SingleFileFrontend_Reset is the concrete reset(files: Seq[Path]).
func SingleFileFrontend_Reset(self SingleFileFrontend, files []*rt.Path) {
	if len(files) == 1 {
		self.Reset3(files[0])
		return
	}
	panic(rt.NewRuntimeException("This frontend can only handle single files."))
}

// DefaultFrontend_Result is the sealed trait Result[+A] of DefaultFrontend.
type DefaultFrontend_Result interface {
	Is_DefaultFrontend_Result()
}

// Succ is the case class Succ[+A](a: A) extends Result[A].
type Succ struct {
	a any
    sourceSucc *sourceFrontendSuccOwner
}

func NewSucc(a any) *Succ { return &Succ{a: a} }

func (*Succ) Is_DefaultFrontend_Result() {}
func (x *Succ) A() any                   { return x.a }
func (*Succ) ProductPrefix() string      { return "Succ" }
func (x *Succ) ProductElements() []any   { return []any{x.a} }

// Fail is the case class Fail(errors: Seq[AbstractError]) extends Result[Nothing].
type Fail struct {
    sourceFail *sourceFrontendFailOwner
	errors []AbstractError
}

func NewFail(errors []AbstractError) *Fail { return &Fail{errors: errors} }

func (*Fail) Is_DefaultFrontend_Result() {}
func (x *Fail) Errors() []AbstractError { if x.sourceFail!=nil{if _,known:=sourceFrontendFailFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend Fail errors"})}};return x.errors }
func (*Fail) ProductPrefix() string      { return "Fail" }
func (x *Fail) ProductElements() []any   { return []any{x.errors} }

// DefaultFrontend is a default implementation of a frontend that keeps track of the state of the verification.
type DefaultFrontend interface {
	Frontend
	DefaultPhases
	SingleFileFrontend
	Is_DefaultFrontend()
	SetVerifier_(v rt.Option[Verifier])
	SetProgram_(p *Program)
	// SetState is def setState(new_state: DefaultStates.Value): Unit.
	SetState(new_state *rt.EnumValue)
	// SetVerificationResult is def setVerificationResult(ver_result: VerificationResult): Unit.
	SetVerificationResult(ver_result VerificationResult)
	ParsingResult() any
	SemanticAnalysisResult() any
	ParsingResult_() rt.Option[any]
	SemanticAnalysisResult_() rt.Option[any]
	VerificationResult_() rt.Option[VerificationResult]
	State_() *rt.EnumValue
	Verifier_() rt.Option[Verifier]
	Loader_() FileLoader
	Input_() rt.Option[string]
	InputFile_() rt.Option[*rt.Path]
	Errors_() []AbstractError
	Program_() rt.Option[*Program]
	// TranslationResult is def translationResult: Program.
	TranslationResult() *Program
	State() *rt.EnumValue
	Errors() []AbstractError
	PProgram() rt.Option[any]
	SaProgram() rt.Option[any]
	Program() rt.Option[*Program]
	GetVerificationResult() rt.Option[VerificationResult]
	// DoParsing is the protected def doParsing(input), overriding in subclasses.
	DoParsing(input string) DefaultFrontend_Result
	// DoSemanticAnalysis is the protected def doSemanticAnalysis(input).
	DoSemanticAnalysis(input any) DefaultFrontend_Result
	// DoTranslation is the protected def doTranslation(input).
	DoTranslation(input any) DefaultFrontend_Result
	// DoConsistencyCheck is the protected def doConsistencyCheck(input).
	DoConsistencyCheck(input *Program) DefaultFrontend_Result
}

// DefaultFrontendBase holds the state and behaviour of the trait DefaultFrontend.
type DefaultFrontendBase struct {
	DefaultPhasesBase
	SingleFileFrontendBase

	state_                  *rt.EnumValue
	verifier_               rt.Option[Verifier]
	loader_                 FileLoader
	input_                  rt.Option[string]
	inputFile_              rt.Option[*rt.Path]
	errors_                 []AbstractError
	parsingResult_          rt.Option[any]
	semanticAnalysisResult_ rt.Option[any]
	verificationResult_     rt.Option[VerificationResult]
	program_                rt.Option[*Program]
    sourceState *sourceDefaultFrontendState
}

// InitDefaultFrontend initialises the bases of the frontend; it must be called after InitSelf.
func (b *DefaultFrontendBase) InitDefaultFrontend(self DefaultFrontend, loader FileLoader) {b.initDefaultFrontend(self,loader,false)}
func (b *DefaultFrontendBase) initDefaultFrontend(self DefaultFrontend, loader FileLoader,sourceMode bool) {
    b.sourceState=nil
	b.InitSelf(self)
    if sourceMode{b.sourceInitDefaultPhases()}else{b.InitDefaultPhases()}
	// val reporter = StdIOReporter() and val logger, unless a subclass has set its override.
	if b.reporter == nil {
		b.reporter = NewStdIOReporter("stdout_reporter", true)
	}
	if b.logger == nil {
		b.logger = logging.GetLogger(rt.ScalaClassName(self))
	}
    if sourceMode{b.sourceInitDefaultState(self,loader);return}
	b.state_ = DefaultStates.Initial()
	b.verifier_ = rt.None[Verifier]()
	if loader == nil {
		loader = DiskLoaderObj
	}
	b.loader_ = loader
	b.input_ = rt.None[string]()
	b.inputFile_ = rt.None[*rt.Path]()
	b.errors_ = nil
	b.parsingResult_ = rt.None[any]()
	b.semanticAnalysisResult_ = rt.None[any]()
	b.verificationResult_ = rt.None[VerificationResult]()
	b.program_ = rt.None[*Program]()
}

// State_ is the protected var _state: DefaultStates.Value.
func (b *DefaultFrontendBase) State_() *rt.EnumValue { return b.state_ }

// Verifier_ is the protected var _verifier: Option[Verifier].
func (b *DefaultFrontendBase) Verifier_() rt.Option[Verifier] { return b.verifier_ }

// Loader_ is the protected var _loader: FileLoader.
func (b *DefaultFrontendBase) Loader_() FileLoader { return b.loader_ }

// Input_ is the protected var _input: Option[String].
func (b *DefaultFrontendBase) Input_() rt.Option[string] { return b.input_ }

// InputFile_ is the protected var _inputFile: Option[Path].
func (b *DefaultFrontendBase) InputFile_() rt.Option[*rt.Path] { return b.inputFile_ }

// Errors_ is the protected var _errors: Seq[AbstractError].
func (b *DefaultFrontendBase) Errors_() []AbstractError { return b.errors_ }

// ParsingResult_ is the protected var _parsingResult: Option[ParsingResult].
func (b *DefaultFrontendBase) ParsingResult_() rt.Option[any] { return b.parsingResult_ }

// SemanticAnalysisResult_ is the protected var _semanticAnalysisResult.
func (b *DefaultFrontendBase) SemanticAnalysisResult_() rt.Option[any] {
	return b.semanticAnalysisResult_
}

// VerificationResult_ is the protected var _verificationResult: Option[VerificationResult].
func (b *DefaultFrontendBase) VerificationResult_() rt.Option[VerificationResult] {
	return b.verificationResult_
}

// Program_ is the protected var _program: Option[Program].
func (b *DefaultFrontendBase) Program_() rt.Option[*Program] { return b.program_ }

// Is_DefaultFrontend is the marker of the trait DefaultFrontend.
func (*DefaultFrontendBase) Is_DefaultFrontend() {}

// Is_Frontend is the marker of the trait Frontend.
func (*DefaultFrontendBase) Is_Frontend() {}

// SetVerifier_ sets the protected var _verifier.
func (b *DefaultFrontendBase) SetVerifier_(v rt.Option[Verifier]) { b.verifier_ = v }

// SetState is def setState(new_state: DefaultStates.Value): Unit.
func (b *DefaultFrontendBase) SetState(new_state *rt.EnumValue) { b.state_ = new_state }

// SetVerificationResult is def setVerificationResult(ver_result: VerificationResult): Unit.
func (b *DefaultFrontendBase) SetVerificationResult(ver_result VerificationResult) {
	b.verificationResult_ = rt.Some(ver_result)
}

// ParsingResult is def parsingResult: ParsingResult = _parsingResult.get.
func (b *DefaultFrontendBase) ParsingResult() any { return b.parsingResult_.Get() }

// SemanticAnalysisResult is def semanticAnalysisResult = _semanticAnalysisResult.get.
func (b *DefaultFrontendBase) SemanticAnalysisResult() any { return b.semanticAnalysisResult_.Get() }

// TranslationResult is def translationResult: Program.
func (b *DefaultFrontendBase) TranslationResult() *Program {
	if p, ok := b.program_.Unpack(); ok {
		return p
	}
	msg := "cannot extract translationResult: program is undefined"
	b.Self().(Frontend).Logger().Error(msg)
	panic(rt.NewNoSuchElementException(msg))
}

// State is def state = _state.
func (b *DefaultFrontendBase) State() *rt.EnumValue { return b.state_ }

// Errors is def errors = _errors.
func (b *DefaultFrontendBase) Errors() []AbstractError { return b.errors_ }

// PProgram is def pProgram = _parsingResult.
func (b *DefaultFrontendBase) PProgram() rt.Option[any] { return b.parsingResult_ }

// SaProgram is def saProgram = _semanticAnalysisResult.
func (b *DefaultFrontendBase) SaProgram() rt.Option[any] { return b.semanticAnalysisResult_ }

// Program is def program = _program.
func (b *DefaultFrontendBase) Program() rt.Option[*Program] { return b.program_ }

// GetVerificationResult is def getVerificationResult: Option[VerificationResult] = _verificationResult.
func (b *DefaultFrontendBase) GetVerificationResult() rt.Option[VerificationResult] {
	return b.verificationResult_
}

// Reset is def reset(files: Seq[Path]): Unit (SingleFileFrontend mixin).
func (b *DefaultFrontendBase) Reset(files []*rt.Path) {
	SingleFileFrontend_Reset(b.Self().(DefaultFrontend), files)
}

// Init is override def init(verifier: Verifier): Unit.
func (b *DefaultFrontendBase) Init(verifier Verifier) {
    if b.sourceState!=nil{b.sourceInitVerifier(verifier);return}
	b.state_ = DefaultStates.Initialized()
	b.verifier_ = rt.Some(verifier)
}

// Reset3 is override def reset(input: Path): Unit.
func (b *DefaultFrontendBase) Reset3(input *rt.Path) {
	self := b.Self().(DefaultFrontend)
	if frontendStateLt(self.State(), DefaultStates.Initialized()) {
		panic(rt.NewRuntimeException("The translator has not been initialized."))
	}
	b.state_ = DefaultStates.InputSet()
	b.inputFile_ = rt.Some(input)
	content, err := b.loader_.LoadContent(input)
	if err != nil {
		b.input_ = rt.None[string]()
	} else {
		b.input_ = rt.Some(content)
	}
	b.errors_ = nil
	b.parsingResult_ = rt.None[any]()
	b.semanticAnalysisResult_ = rt.None[any]()
	b.verificationResult_ = rt.None[VerificationResult]()
	b.program_ = rt.None[*Program]()
	self.ResetMessages()
}

// Reset3FromSourceText is the direct source body of Gobra's
// TerminationDomainTransformer.StringViperAstProvider.reset, which
// extends ViperAstProvider and assigns the inherited fields directly.
// Unlike DefaultFrontend.Reset3, its _input is Some(program) and it
// does not ask the current FileLoader for the main input or replace
// that loader. Keep its actual state guard, field order and virtual
// resetMessages call. Ordinary Reset3 remains unchanged.
func (b *DefaultFrontendBase) Reset3FromSourceText(input *rt.Path,program string) {
    if b.sourceState!=nil{b.sourceResetText(input,program);return}
    self:=b.Self().(DefaultFrontend)
    if frontendStateLt(self.State(),DefaultStates.Initialized()){
        panic(rt.NewRuntimeException("The translator has not been initialized."))
    }
    b.state_=DefaultStates.InputSet()
    b.inputFile_=rt.Some(input)
    b.input_=rt.Some(program)
    b.errors_=nil
    b.parsingResult_=rt.None[any]()
    b.semanticAnalysisResult_=rt.None[any]()
    b.verificationResult_=rt.None[VerificationResult]()
    b.program_=rt.None[*Program]()
    self.ResetMessages()
}

func frontendStateLt(a, b *rt.EnumValue) bool { return a.Id() < b.Id() }

// Parsing2 is override def parsing().
func (b *DefaultFrontendBase) Parsing2() {
    if b.sourceState!=nil{b.sourceParsing2();return}
	self := b.Self().(DefaultFrontend)
	if frontendStateLt(self.State(), DefaultStates.InputSet()) {
		panic(rt.NewRuntimeException("The translator has not been initialized, or there is no input set."))
	}
	if rt.Equal(self.State(), DefaultStates.InputSet()) {
		switch r := self.DoParsing(b.input_.Get()).(type) {
		case *Succ:
			b.parsingResult_ = rt.Some[any](r.A())
		case *Fail:
			b.errors_ = rt.Append(b.errors_, r.Errors()...)
		}
		b.state_ = DefaultStates.Parsing()
	}
}

// SemanticAnalysis2 is override def semanticAnalysis().
func (b *DefaultFrontendBase) SemanticAnalysis2() {
    if b.sourceState!=nil{b.sourceSemanticAnalysis2();return}
	self := b.Self().(DefaultFrontend)
	if rt.Equal(self.State(), DefaultStates.Parsing()) && len(b.errors_) == 0 {
		switch r := self.DoSemanticAnalysis(b.parsingResult_.Get()).(type) {
		case *Succ:
			b.semanticAnalysisResult_ = rt.Some[any](r.A())
		case *Fail:
			b.errors_ = rt.Append(b.errors_, r.Errors()...)
		}
		b.state_ = DefaultStates.SemanticAnalysis()
	}
}

// Translation2 is override def translation().
func (b *DefaultFrontendBase) Translation2() {
    if b.sourceState!=nil{b.sourceTranslation2();return}
	self := b.Self().(DefaultFrontend)
	if rt.Equal(self.State(), DefaultStates.SemanticAnalysis()) && len(b.errors_) == 0 {
		switch r := self.DoTranslation(b.semanticAnalysisResult_.Get()).(type) {
		case *Succ:
			b.program_ = rt.Some(rt.As[*Program](r.A()))
		case *Fail:
			b.errors_ = rt.Append(b.errors_, r.Errors()...)
		}
		b.state_ = DefaultStates.Translation()
	}
}

// ConsistencyCheck2 is override def consistencyCheck(): Unit.
func (b *DefaultFrontendBase) ConsistencyCheck2() {
    if b.sourceState!=nil{b.sourceConsistencyCheck2();return}
	self := b.Self().(DefaultFrontend)
	if rt.Equal(self.State(), DefaultStates.Translation()) && len(b.errors_) == 0 {
		switch r := self.DoConsistencyCheck(b.program_.Get()).(type) {
		case *Succ:
			b.program_ = rt.Some(rt.As[*Program](r.A()))
		case *Fail:
			b.errors_ = rt.Append(b.errors_, r.Errors()...)
		}
		b.state_ = DefaultStates.ConsistencyCheck()
	}
}

// Verification2 is override def verification().
func (b *DefaultFrontendBase) Verification2() {
 if b.sourceState!=nil{if !b.sourceVerification2(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Frontend verification"})};return}
	self := b.Self().(DefaultFrontend)
	if rt.Equal(self.State(), DefaultStates.ConsistencyCheck()) && len(b.errors_) == 0 {
		b.verificationResult_ = rt.Some(b.verifier_.Get().Verify(b.program_.Get()))
		rt.Assert(b.verificationResult_.IsDefined(), nil)
		b.state_ = DefaultStates.Verification()
	}
}

// Result is override def result: VerificationResult.
func (b *DefaultFrontendBase) Result() VerificationResult {
 if b.sourceState!=nil{return b.sourceDefaultResult()}
	self := b.Self().(DefaultFrontend)
	if len(b.errors_) == 0 {
		if !(self.State().Id() >= DefaultStates.Verification().Id()) {
			panic(rt.NewIllegalArgumentException("requirement failed"))
		}
		return b.verificationResult_.Get()
	}
	return NewFailure(b.errors_)
}

// DefaultStatesT is the object DefaultStates extends Enumeration.
type DefaultStatesT struct {
	rt.Enumeration
	initial          *rt.EnumValue
	initialized      *rt.EnumValue
	inputSet         *rt.EnumValue
	parsing          *rt.EnumValue
	semanticAnalysis *rt.EnumValue
	translation      *rt.EnumValue
	consistencyCheck *rt.EnumValue
	verification     *rt.EnumValue
}

// DefaultStates is the enumeration of frontend states.
var DefaultStates = newDefaultStatesT()

func newDefaultStatesT() *DefaultStatesT {
	x := &DefaultStatesT{}
	x.initial = x.NewValue("Initial")
	x.initialized = x.NewValue("Initialized")
	x.inputSet = x.NewValue("InputSet")
	x.parsing = x.NewValue("Parsing")
	x.semanticAnalysis = x.NewValue("SemanticAnalysis")
	x.translation = x.NewValue("Translation")
	x.consistencyCheck = x.NewValue("ConsistencyCheck")
	x.verification = x.NewValue("Verification")
	return x
}

func (x *DefaultStatesT) Initial() *rt.EnumValue          { return x.initial }
func (x *DefaultStatesT) Initialized() *rt.EnumValue      { return x.initialized }
func (x *DefaultStatesT) InputSet() *rt.EnumValue         { return x.inputSet }
func (x *DefaultStatesT) Parsing() *rt.EnumValue          { return x.parsing }
func (x *DefaultStatesT) SemanticAnalysis() *rt.EnumValue { return x.semanticAnalysis }
func (x *DefaultStatesT) Translation() *rt.EnumValue      { return x.translation }
func (x *DefaultStatesT) ConsistencyCheck() *rt.EnumValue { return x.consistencyCheck }
func (x *DefaultStatesT) Verification() *rt.EnumValue     { return x.verification }
