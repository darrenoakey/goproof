// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/reporter/Message.scala

package silver

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
)

// The only possible messages for the reporter are defined in this file.
//
// TODO: in case this file is modified, please remember to add/edit the Json
// TODO:               converter(s) in `viper/server/ViperIDEProtocol.scala`.

// Message is the sealed trait of all reporter messages.
type Message interface {
	Is_Message()
	// Name is the val name.
	Name() string
	String() string
}

// AstConstructionResultMessage is the sealed sub-trait for AST generation messages.
//
// Since AST construction is conceptually independent from verification,
// e.g. in ViperCoreServer, it might be convenient to use a separate sub-hierarcy of messages
// for purposes related to AST generation. Currently, messages such as WarningsDuringParsing
// are used.
//
// These messages already have their JSON marshallers defined in
// viper/server/frontends/http/jsonWriters/ViperIDEProtocol.scala
//
// ATG 2020
type AstConstructionResultMessage interface {
	Message
	Is_AstConstructionResultMessage()
	AstConstructionTime() Time
}

// VerificationResultMessage is the sealed trait for verification result messages.
type VerificationResultMessage interface {
	Message
	Is_VerificationResultMessage()
	Result() VerificationResult
	Verifier() string
}

// CachedEntityMessage is the trait for cached entity messages.
type CachedEntityMessage interface {
	VerificationResultMessage
	Is_CachedEntityMessage()
}

// VerificationResultMessageObjT is the companion object of VerificationResultMessage.
type VerificationResultMessageObjT struct{ _ byte }

var VerificationResultMessageObj = &VerificationResultMessageObjT{}

// Apply creates a VerificationResultMessage concerning verification of a full program, depending on the type of the
// provided `result`:
// if `result` is Success then an OverallSuccessMessage is created, otherwise (if `result` is
// a Failure) an OverallFailureMessage is created.
func (*VerificationResultMessageObjT) Apply(verifier string, verificationTime Time, result VerificationResult) VerificationResultMessage {
	switch r := result.(type) {
	case *SuccessT:
		return NewOverallSuccessMessage(verifier, verificationTime)
	case *Failure:
		return NewOverallFailureMessage(verifier, verificationTime, r)
	}
	panic(rt.NewMatchError(result))
}

// Apply2 creates a VerificationResultMessage concerning a particular program Entity, depending on the type of the
// provided `result`:
// if `result` is Success then an EntitySuccessMessage is created, otherwise (if `result`
// is a Failure) an EntityFailureMessage is created.
func (*VerificationResultMessageObjT) Apply2(verifier string, entity Entity, verificationTime Time,
	result VerificationResult) VerificationResultMessage {
	switch r := result.(type) {
	case *SuccessT:
		return NewEntitySuccessMessage(verifier, entity, verificationTime, false)
	case *Failure:
		return NewEntityFailureMessage(verifier, entity, verificationTime, r, false)
	}
	panic(rt.NewMatchError(result))
}

// Apply3 is the overload with the cached flag.
func (*VerificationResultMessageObjT) Apply3(verifier string, entity Entity, verificationTime Time,
	result VerificationResult, cached bool) VerificationResultMessage {
	switch r := result.(type) {
	case *SuccessT:
		return NewEntitySuccessMessage(verifier, entity, verificationTime, cached)
	case *Failure:
		return NewEntityFailureMessage(verifier, entity, verificationTime, r, cached)
	}
	panic(rt.NewMatchError(result))
}

// CachedEntityMessageObjT is the companion object of CachedEntityMessage.
type CachedEntityMessageObjT struct{ _ byte }

var CachedEntityMessageObj = &CachedEntityMessageObjT{}

// Apply creates a cached entity message.
func (*CachedEntityMessageObjT) Apply(verifier string, entity Entity, result VerificationResult) VerificationResultMessage {
	switch r := result.(type) {
	case *SuccessT:
		return NewEntitySuccessMessage(verifier, entity, Time(0), true)
	case *Failure:
		return NewEntityFailureMessage(verifier, entity, Time(0), r, true)
	}
	panic(rt.NewMatchError(result))
}

// ---------------------------------------------------------------------------
// AstConstructionSuccessMessage / AstConstructionFailureMessage

// AstConstructionSuccessMessage is the case class AstConstructionSuccessMessage(astConstructionTime).
type AstConstructionSuccessMessage struct {
	astConstructionTime Time
}

func NewAstConstructionSuccessMessage(astConstructionTime Time) *AstConstructionSuccessMessage {
	return &AstConstructionSuccessMessage{astConstructionTime}
}

func (*AstConstructionSuccessMessage) Is_Message()                      {}
func (*AstConstructionSuccessMessage) Is_AstConstructionResultMessage() {}
func (*AstConstructionSuccessMessage) Name() string                     { return "ast_construction_result" }
func (m *AstConstructionSuccessMessage) AstConstructionTime() Time      { return m.astConstructionTime }
func (m *AstConstructionSuccessMessage) String() string {
	return fmt.Sprintf("ast_construction_success(time=%d)", m.astConstructionTime)
}
func (*AstConstructionSuccessMessage) ProductPrefix() string { return "AstConstructionSuccessMessage" }
func (m *AstConstructionSuccessMessage) ProductElements() []any {
	return []any{m.astConstructionTime}
}

// AstConstructionFailureMessage is the case class AstConstructionFailureMessage(astConstructionTime, result).
type AstConstructionFailureMessage struct {
	astConstructionTime Time
	result              *Failure
}

func NewAstConstructionFailureMessage(astConstructionTime Time, result *Failure) *AstConstructionFailureMessage {
	return &AstConstructionFailureMessage{astConstructionTime, result}
}

func (*AstConstructionFailureMessage) Is_Message()                      {}
func (*AstConstructionFailureMessage) Is_AstConstructionResultMessage() {}
func (*AstConstructionFailureMessage) Name() string                     { return "ast_construction_result" }
func (m *AstConstructionFailureMessage) AstConstructionTime() Time      { return m.astConstructionTime }
func (m *AstConstructionFailureMessage) Result() *Failure               { return m.result }
func (m *AstConstructionFailureMessage) String() string {
	return fmt.Sprintf("ast_construction_failure(time=%d, result=%s)", m.astConstructionTime, m.result.String())
}
func (*AstConstructionFailureMessage) ProductPrefix() string { return "AstConstructionFailureMessage" }
func (m *AstConstructionFailureMessage) ProductElements() []any {
	return []any{m.astConstructionTime, m.result}
}

// ---------------------------------------------------------------------------
// Overall results: concern results for the entire program (e.g. those presently produced by the Carbon backend).

// OverallSuccessMessage is the case class OverallSuccessMessage(verifier, verificationTime).
type OverallSuccessMessage struct {
	verifier         string
	verificationTime Time
	result           VerificationResult
}

func NewOverallSuccessMessage(verifier string, verificationTime Time) *OverallSuccessMessage {
	return &OverallSuccessMessage{verifier, verificationTime, Success}
}

func (*OverallSuccessMessage) Is_Message()                   {}
func (*OverallSuccessMessage) Is_VerificationResultMessage() {}
func (*OverallSuccessMessage) Name() string                  { return "verification_result" }
func (m *OverallSuccessMessage) Verifier() string            { return m.verifier }
func (m *OverallSuccessMessage) VerificationTime() Time      { return m.verificationTime }
func (m *OverallSuccessMessage) Result() VerificationResult  { return m.result }
func (m *OverallSuccessMessage) String() string {
	return fmt.Sprintf("overall_success_message(verifier=%s, time=%d)", m.verifier, m.verificationTime)
}
func (*OverallSuccessMessage) ProductPrefix() string { return "OverallSuccessMessage" }
func (m *OverallSuccessMessage) ProductElements() []any {
	return []any{m.verifier, m.verificationTime}
}

// OverallFailureMessage is the case class OverallFailureMessage(verifier, verificationTime, result).
type OverallFailureMessage struct {
	verifier         string
	verificationTime Time
	result           *Failure
}

func NewOverallFailureMessage(verifier string, verificationTime Time, result *Failure) *OverallFailureMessage {
	return &OverallFailureMessage{verifier, verificationTime, result}
}

func (*OverallFailureMessage) Is_Message()                   {}
func (*OverallFailureMessage) Is_VerificationResultMessage() {}
func (*OverallFailureMessage) Name() string                  { return "verification_result" }
func (m *OverallFailureMessage) Verifier() string            { return m.verifier }
func (m *OverallFailureMessage) VerificationTime() Time      { return m.verificationTime }
func (m *OverallFailureMessage) Result() VerificationResult  { return m.result }
func (m *OverallFailureMessage) String() string {
	return fmt.Sprintf("overall_failure_message(verifier=%s, time=%d, result=%s)", m.verifier, m.verificationTime, m.result.String())
}
func (*OverallFailureMessage) ProductPrefix() string { return "OverallFailureMessage" }
func (m *OverallFailureMessage) ProductElements() []any {
	return []any{m.verifier, m.verificationTime, m.result}
}

// ---------------------------------------------------------------------------
// Entity results: concern results for specific program entities (produced by the Silicon backend).

// EntitySuccessMessage is the case class EntitySuccessMessage(verifier, concerning, verificationTime, cached = false).
type EntitySuccessMessage struct {
 sourceEntityResult *sourceEntityResultOwner
	verifier         string
	concerning       Entity
	verificationTime Time
	cached           bool
	result           VerificationResult
}

func NewEntitySuccessMessage(verifier string, concerning Entity, verificationTime Time, cached bool) *EntitySuccessMessage {
 sourceEntityResultNativeGuard(concerning,nil)
	return &EntitySuccessMessage{verifier:verifier, concerning:concerning, verificationTime:verificationTime, cached:cached, result:Success}
}

func (*EntitySuccessMessage) Is_Message()                   {}
func (*EntitySuccessMessage) Is_VerificationResultMessage() {}
func (*EntitySuccessMessage) Name() string                  { return "verification_result" }
func (m *EntitySuccessMessage) Verifier() string            { m.requireSourceEntityResult(); return m.verifier }
func (m *EntitySuccessMessage) Concerning() Entity          { m.requireSourceEntityResult(); return m.concerning }
func (m *EntitySuccessMessage) VerificationTime() Time      { m.requireSourceEntityResult(); return m.verificationTime }
func (m *EntitySuccessMessage) Cached() bool                { m.requireSourceEntityResult(); return m.cached }
func (m *EntitySuccessMessage) Result() VerificationResult  { m.requireSourceEntityResult(); return m.result }
func (m *EntitySuccessMessage) String() string { m.requireOrdinaryEntityResult();
	return fmt.Sprintf("entity_success_message(verifier=%s, concerning=%s, time=%d, cached=%t)",
		m.verifier, ReporterPkg.Print(m.concerning), m.verificationTime, m.cached)
}
func (*EntitySuccessMessage) ProductPrefix() string { return "EntitySuccessMessage" }
func (m *EntitySuccessMessage) ProductElements() []any { m.requireOrdinaryEntityResult();
	return []any{m.verifier, m.concerning, m.verificationTime, m.cached}
}

// EntityFailureMessage is the case class EntityFailureMessage(verifier, concerning, verificationTime, result, cached = false).
type EntityFailureMessage struct {
 sourceEntityResult *sourceEntityResultOwner
	verifier         string
	concerning       Entity
	verificationTime Time
	result           *Failure
	cached           bool
}

func NewEntityFailureMessage(verifier string, concerning Entity, verificationTime Time, result *Failure, cached bool) *EntityFailureMessage {
 sourceEntityResultNativeGuard(concerning,result)
	return &EntityFailureMessage{verifier:verifier, concerning:concerning, verificationTime:verificationTime, result:result, cached:cached}
}

func (*EntityFailureMessage) Is_Message()                   {}
func (*EntityFailureMessage) Is_VerificationResultMessage() {}
func (*EntityFailureMessage) Name() string                  { return "verification_result" }
func (m *EntityFailureMessage) Verifier() string            { m.requireSourceEntityResult(); return m.verifier }
func (m *EntityFailureMessage) Concerning() Entity          { m.requireSourceEntityResult(); return m.concerning }
func (m *EntityFailureMessage) VerificationTime() Time      { m.requireSourceEntityResult(); return m.verificationTime }
func (m *EntityFailureMessage) Result() VerificationResult  { m.requireSourceEntityResult(); return m.result }
func (m *EntityFailureMessage) Cached() bool                { m.requireSourceEntityResult(); return m.cached }
func (m *EntityFailureMessage) String() string { m.requireOrdinaryEntityResult();
	return fmt.Sprintf("entity_failure_message(verifier=%s, concerning=%s, time=%d, result=%s, cached=%t)",
		m.verifier, ReporterPkg.Print(m.concerning), m.verificationTime, m.result.String(), m.cached)
}
func (*EntityFailureMessage) ProductPrefix() string { return "EntityFailureMessage" }
func (m *EntityFailureMessage) ProductElements() []any { m.requireOrdinaryEntityResult();
	return []any{m.verifier, m.concerning, m.verificationTime, m.result, m.cached}
}

// BranchFailureMessage is the case class BranchFailureMessage(verifier, concerning, result, cached = false).
type BranchFailureMessage struct {
	verifier   string
	concerning Entity
	result     *Failure
	cached     bool
}

func NewBranchFailureMessage(verifier string, concerning Entity, result *Failure, cached bool) *BranchFailureMessage {
	return &BranchFailureMessage{verifier, concerning, result, cached}
}

func (*BranchFailureMessage) Is_Message()                   {}
func (*BranchFailureMessage) Is_VerificationResultMessage() {}
func (*BranchFailureMessage) Name() string                  { return "verification_result" }
func (m *BranchFailureMessage) Verifier() string            { return m.verifier }
func (m *BranchFailureMessage) Concerning() Entity          { return m.concerning }
func (m *BranchFailureMessage) Result() VerificationResult  { return m.result }
func (m *BranchFailureMessage) Cached() bool                { return m.cached }
func (m *BranchFailureMessage) String() string {
	return fmt.Sprintf("branch_failure_message(verifier=%s, concerning=%s, result=%s, cached=%t)",
		m.verifier, ReporterPkg.Print(m.concerning), m.result.String(), m.cached)
}
func (*BranchFailureMessage) ProductPrefix() string { return "BranchFailureMessage" }
func (m *BranchFailureMessage) ProductElements() []any {
	return []any{m.verifier, m.concerning, m.result, m.cached}
}

// ---------------------------------------------------------------------------

// StatisticsReport is the case class StatisticsReport(nOfMethods, nOfFunctions, nOfPredicates, nOfDomains, nOfFields).
type StatisticsReport struct {
	nOfMethods    int
	nOfFunctions  int
	nOfPredicates int
	nOfDomains    int
	nOfFields     int
}

func NewStatisticsReport(nOfMethods, nOfFunctions, nOfPredicates, nOfDomains, nOfFields int) *StatisticsReport {
	return &StatisticsReport{nOfMethods, nOfFunctions, nOfPredicates, nOfDomains, nOfFields}
}

func (*StatisticsReport) Is_Message()          {}
func (*StatisticsReport) Name() string         { return "statistics" }
func (m *StatisticsReport) NOfMethods() int    { return m.nOfMethods }
func (m *StatisticsReport) NOfFunctions() int  { return m.nOfFunctions }
func (m *StatisticsReport) NOfPredicates() int { return m.nOfPredicates }
func (m *StatisticsReport) NOfDomains() int    { return m.nOfDomains }
func (m *StatisticsReport) NOfFields() int     { return m.nOfFields }
func (m *StatisticsReport) String() string {
	return fmt.Sprintf("statistics_report(nom=%d, nofu=%d, nop=%d, nod=%d, nofi=%d)",
		m.nOfMethods, m.nOfFunctions, m.nOfPredicates, m.nOfDomains, m.nOfFields)
}
func (*StatisticsReport) ProductPrefix() string { return "StatisticsReport" }
func (m *StatisticsReport) ProductElements() []any {
	return []any{m.nOfMethods, m.nOfFunctions, m.nOfPredicates, m.nOfDomains, m.nOfFields}
}

// ProgramOutlineReport is the case class ProgramOutlineReport(members: List[Entity]).
type ProgramOutlineReport struct {
	members []Entity
}

func NewProgramOutlineReport(members []Entity) *ProgramOutlineReport {
	return &ProgramOutlineReport{members}
}

func (*ProgramOutlineReport) Is_Message()         {}
func (*ProgramOutlineReport) Name() string        { return "program_outline" }
func (m *ProgramOutlineReport) Members() []Entity { return m.members }
func (m *ProgramOutlineReport) String() string {
	parts := make([]string, 0, len(m.members))
	for _, e := range m.members {
		parts = append(parts, ReporterPkg.Print(e))
	}
	return "program_outline_report(members=" + rt.Str(parts) + ")"
}
func (*ProgramOutlineReport) ProductPrefix() string    { return "ProgramOutlineReport" }
func (m *ProgramOutlineReport) ProductElements() []any { return []any{m.members} }

// ProgramDefinitionsReport is the case class ProgramDefinitionsReport(definitions: List[Definition]).
type ProgramDefinitionsReport struct {
	definitions []*Definition
}

func NewProgramDefinitionsReport(definitions []*Definition) *ProgramDefinitionsReport {
	return &ProgramDefinitionsReport{definitions}
}

func (*ProgramDefinitionsReport) Is_Message()                  {}
func (*ProgramDefinitionsReport) Name() string                 { return "program_definitions" }
func (m *ProgramDefinitionsReport) Definitions() []*Definition { return m.definitions }
func (m *ProgramDefinitionsReport) String() string {
	// Scala: s"program_definitions_report(definitions=${definitions.toString}" (the closing parenthesis is absent upstream).
	return "program_definitions_report(definitions=" + rt.Str(m.definitions)
}
func (*ProgramDefinitionsReport) ProductPrefix() string    { return "ProgramDefinitionsReport" }
func (m *ProgramDefinitionsReport) ProductElements() []any { return []any{m.definitions} }

// PProgramReport is the case class PProgramReport(semanticAnalysisSuccess, pProgram).
// The PProgram result of parsing or typechecking; semanticAnalysisSuccess is true if the program came from after typechecking.
type PProgramReport struct {
	semanticAnalysisSuccess bool
	pProgram                *PProgram
}

func NewPProgramReport(semanticAnalysisSuccess bool, pProgram *PProgram) *PProgramReport {
	return &PProgramReport{semanticAnalysisSuccess, pProgram}
}

func (*PProgramReport) Is_Message()                     {}
func (*PProgramReport) Name() string                    { return "pprogram" }
func (m *PProgramReport) SemanticAnalysisSuccess() bool { return m.semanticAnalysisSuccess }
func (m *PProgramReport) PProgram() *PProgram           { return m.pProgram }
func (m *PProgramReport) String() string {
	return fmt.Sprintf("pprogram_report(semanticAnalysisSuccess=%t, pProgram=%s)", m.semanticAnalysisSuccess, rt.Str(m.pProgram))
}
func (*PProgramReport) ProductPrefix() string { return "PProgramReport" }
func (m *PProgramReport) ProductElements() []any {
	return []any{m.semanticAnalysisSuccess, m.pProgram}
}

// ExecutionTraceReport is the case class ExecutionTraceReport(memberTraces, axioms, functionPostAxioms).
// TODO: Variable level of detail?
type ExecutionTraceReport struct {
 sourceTrace *sourceExecutionTraceReportOwner
	memberTraces       []any
	axioms             []any
	functionPostAxioms []any
}

func NewExecutionTraceReport(memberTraces []any, axioms []any, functionPostAxioms []any) *ExecutionTraceReport {
	return &ExecutionTraceReport{memberTraces:memberTraces,axioms:axioms,functionPostAxioms:functionPostAxioms}
}

func (*ExecutionTraceReport) Is_Message()                 {}
func (*ExecutionTraceReport) Name() string                { return "symbolic_execution_logger_report" }
func (m *ExecutionTraceReport) MemberTraces() []any       { if m.sourceTrace!=nil&&!sourceExecutionTraceReportKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source execution trace report projection"})};return m.memberTraces }
func (m *ExecutionTraceReport) Axioms() []any             { if m.sourceTrace!=nil&&!sourceExecutionTraceReportKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source execution trace report projection"})};return m.axioms }
func (m *ExecutionTraceReport) FunctionPostAxioms() []any { if m.sourceTrace!=nil&&!sourceExecutionTraceReportKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source execution trace report projection"})};return m.functionPostAxioms }
func (m *ExecutionTraceReport) String() string {
 if m.sourceTrace!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source execution trace formatter held"})}
	members := make([]string, 0, len(m.memberTraces))
	for _, t := range m.memberTraces {
		members = append(members, rt.Str(t))
	}
	return reporterMessageStripMargin(
		"symbolic_execution_logger_report(\n" +
			"|  members=[" + strings.Join(members, ",") + "],\n" +
			"|  axioms=" + rt.Str(m.axioms) + "\n" +
			"|  functionPostAxioms=" + rt.Str(m.functionPostAxioms) + "\n" +
			")")
}
func (*ExecutionTraceReport) ProductPrefix() string { return "ExecutionTraceReport" }
func (m *ExecutionTraceReport) ProductElements() []any {
 if m.sourceTrace!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source execution trace native product held"})}
	return []any{m.memberTraces, m.axioms, m.functionPostAxioms}
}

// ExceptionReport is the case class ExceptionReport(e: java.lang.Throwable).
type ExceptionReport struct {
 sourceException *sourceExceptionReportOwner
	e error
}

func NewExceptionReport(e error) *ExceptionReport { return &ExceptionReport{e:e} }

func (*ExceptionReport) Is_Message()  {}
func (*ExceptionReport) Name() string { return "exception_report" }
func (m *ExceptionReport) E() error   { if m.sourceException!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExceptionReport native Throwable projection held"})};return m.e }
func (m *ExceptionReport) String() string {
 if m.sourceException!=nil{v,k:=sourceExceptionReportString(m);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ExceptionReport string"})};return v}
	return fmt.Sprintf("exception_report(e=%s)", m.e.Error())
}
func (*ExceptionReport) ProductPrefix() string    { return "ExceptionReport" }
func (m *ExceptionReport) ProductElements() []any { if m.sourceException!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExceptionReport native product held"})};return []any{m.e} }

// InvalidArgumentsReport is the case class InvalidArgumentsReport(tool_signature, errors).
type InvalidArgumentsReport struct {
	toolSignature string
	errors        []AbstractError
    sourceInvalid *sourceFrontendInvalidArgumentsOwner
}

func NewInvalidArgumentsReport(toolSignature string, errors []AbstractError) *InvalidArgumentsReport {
	return &InvalidArgumentsReport{toolSignature:toolSignature,errors:errors}
}

func (*InvalidArgumentsReport) Is_Message()               {}
func (*InvalidArgumentsReport) Name() string              { return "invalid_args_report" }
func (m *InvalidArgumentsReport) Tool_signature() string  { return m.toolSignature }
func (m *InvalidArgumentsReport) Errors() []AbstractError { if m.sourceInvalid!=nil{v,known:=sourceFrontendInvalidArgumentsFields(m);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual InvalidArgumentsReport errors"})};return v.Values()};return m.errors }
func (m *InvalidArgumentsReport) String() string {
	parts := make([]string, 0, len(m.errors))
	for _, e := range m.errors {
		parts = append(parts, e.String())
	}
	return fmt.Sprintf("invalid_args_report(tool_signature=%s, errors=[%s])", m.toolSignature, strings.Join(parts, ","))
}
func (*InvalidArgumentsReport) ProductPrefix() string { return "InvalidArgumentsReport" }
func (m *InvalidArgumentsReport) ProductElements() []any {
	return []any{m.toolSignature, m.errors}
}

// BackendSubProcessStagesT is the object BackendSubProcessStages extends Enumeration.
type BackendSubProcessStagesT struct {
	rt.Enumeration
	beforeInputSent   *rt.EnumValue
	afterInputSent    *rt.EnumValue
	onOutput          *rt.EnumValue
	onError           *rt.EnumValue
	beforeTermination *rt.EnumValue
	onExit            *rt.EnumValue
	afterTermination  *rt.EnumValue
}

func newBackendSubProcessStagesT() *BackendSubProcessStagesT {
	o := &BackendSubProcessStagesT{}
	o.beforeInputSent = o.NewValueId(1, "before_input_sent")
	o.afterInputSent = o.NewValueId(2, "after_input_sent")
	o.onOutput = o.NewValueId(3, "on_output")
	o.onError = o.NewValueId(4, "on_error")
	o.beforeTermination = o.NewValueId(5, "before_termination")
	o.onExit = o.NewValueId(6, "on_exit")
	o.afterTermination = o.NewValueId(7, "after_termination")
	return o
}

var BackendSubProcessStages = newBackendSubProcessStagesT()

// BackendSubProcessStage is the type alias BackendSubProcessStage = Value.
type BackendSubProcessStage = *rt.EnumValue

func (o *BackendSubProcessStagesT) BeforeInputSent() BackendSubProcessStage { return o.beforeInputSent }
func (o *BackendSubProcessStagesT) AfterInputSent() BackendSubProcessStage  { return o.afterInputSent }
func (o *BackendSubProcessStagesT) OnOutput() BackendSubProcessStage        { return o.onOutput }
func (o *BackendSubProcessStagesT) OnError() BackendSubProcessStage         { return o.onError }
func (o *BackendSubProcessStagesT) BeforeTermination() BackendSubProcessStage {
	return o.beforeTermination
}
func (o *BackendSubProcessStagesT) OnExit() BackendSubProcessStage { return o.onExit }
func (o *BackendSubProcessStagesT) AfterTermination() BackendSubProcessStage {
	return o.afterTermination
}

// BackendSubProcessReport is the case class BackendSubProcessReport(tool_signature, process_exe, phase, pid_maybe = None).
type BackendSubProcessReport struct {
	toolSignature string
	processExe    string
	phase         BackendSubProcessStage
	pidMaybe      rt.Option[int64]
}

func NewBackendSubProcessReport(toolSignature string, processExe string, phase BackendSubProcessStage, pidMaybe rt.Option[int64]) *BackendSubProcessReport {
	return &BackendSubProcessReport{toolSignature, processExe, phase, pidMaybe}
}

func (*BackendSubProcessReport) Is_Message()                     {}
func (*BackendSubProcessReport) Name() string                    { return "backend_sub_process_report" }
func (m *BackendSubProcessReport) Tool_signature() string        { return m.toolSignature }
func (m *BackendSubProcessReport) Process_exe() string           { return m.processExe }
func (m *BackendSubProcessReport) Phase() BackendSubProcessStage { return m.phase }
func (m *BackendSubProcessReport) PidMaybe() rt.Option[int64]    { return m.pidMaybe }
func (m *BackendSubProcessReport) String() string {
	pid := "<not provided>"
	if p, ok := m.pidMaybe.Unpack(); ok {
		pid = fmt.Sprint(p)
	}
	return fmt.Sprintf("backend_sub_process_report(tool_signature=%s, process_exe=%s, phase=%s, pid=%s)",
		m.toolSignature, m.processExe, m.phase.String(), pid)
}
func (*BackendSubProcessReport) ProductPrefix() string { return "BackendSubProcessReport" }
func (m *BackendSubProcessReport) ProductElements() []any {
	return []any{m.toolSignature, m.processExe, m.phase, m.pidMaybe}
}

// ExternalDependenciesReport is the case class ExternalDependenciesReport(deps: Seq[Dependency]).
type ExternalDependenciesReport struct {
	deps []Dependency
    sourceDeps *sourceFrontendExternalDepsOwner
}

func NewExternalDependenciesReport(deps []Dependency) *ExternalDependenciesReport {
	return &ExternalDependenciesReport{deps:deps}
}

func (*ExternalDependenciesReport) Is_Message()          {}
func (*ExternalDependenciesReport) Name() string         { return "external_dependencies_report" }
func (m *ExternalDependenciesReport) Deps() []Dependency { if m.sourceDeps!=nil{v,known:=sourceFrontendExternalDepsFields(m);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual ExternalDependenciesReport deps"})};return v.Values()};return m.deps }
func (m *ExternalDependenciesReport) String() string {
	parts := make([]string, 0, len(m.deps))
	for _, d := range m.deps {
		parts = append(parts, rt.Str(d))
	}
	return "external_dependencies_report(deps=[" + strings.Join(parts, ",") + "])"
}
func (*ExternalDependenciesReport) ProductPrefix() string    { return "ExternalDependenciesReport" }
func (m *ExternalDependenciesReport) ProductElements() []any { return []any{m.deps} }

// WarningsDuringParsing is the case class WarningsDuringParsing(warnings: Seq[ParseReport]).
type WarningsDuringParsing struct {
    sourceWarnings *sourceFrontendParsingWarningsOwner
	warnings []ParseReport
}

func NewWarningsDuringParsing(warnings []ParseReport) *WarningsDuringParsing {
	return &WarningsDuringParsing{warnings:warnings}
}

func (*WarningsDuringParsing) Is_Message()               {}
func (*WarningsDuringParsing) Name() string              { return "warnings_during_parsing" }
func (m *WarningsDuringParsing) Warnings() []ParseReport { if m.sourceWarnings!=nil{if _,known:=sourceFrontendParsingWarningFields(m);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source WarningsDuringParsing owner"})}};return m.warnings }
func (m *WarningsDuringParsing) String() string {
	return "warnings_during_parsing(warnings=" + rt.Str(m.warnings) + ")"
}
func (*WarningsDuringParsing) ProductPrefix() string    { return "WarningsDuringParsing" }
func (m *WarningsDuringParsing) ProductElements() []any { return []any{m.warnings} }

// WarningsDuringTypechecking is the case class WarningsDuringTypechecking(warnings: Seq[TypecheckerWarning]).
type WarningsDuringTypechecking struct {
    sourceWarnings *sourceFrontendTypeWarningsOwner
	warnings []*TypecheckerWarning
}

func NewWarningsDuringTypechecking(warnings []*TypecheckerWarning) *WarningsDuringTypechecking {
	return &WarningsDuringTypechecking{warnings:warnings}
}

func (*WarningsDuringTypechecking) Is_Message()                       {}
func (*WarningsDuringTypechecking) Name() string                      { return "warnings_during_typechecking" }
func (m *WarningsDuringTypechecking) Warnings() []*TypecheckerWarning { if m.sourceWarnings!=nil{if _,known:=sourceFrontendTypeWarningFields(m);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source WarningsDuringTypechecking owner"})}};return m.warnings }
func (m *WarningsDuringTypechecking) String() string {
	return "warnings_during_typechecking(warnings=" + rt.Str(m.warnings) + ")"
}
func (*WarningsDuringTypechecking) ProductPrefix() string    { return "WarningsDuringTypechecking" }
func (m *WarningsDuringTypechecking) ProductElements() []any { return []any{m.warnings} }

// WarningsDuringVerification is the case class WarningsDuringVerification(warnings: Seq[VerifierWarning]).
type WarningsDuringVerification struct {
	warnings []*VerifierWarning
}

func NewWarningsDuringVerification(warnings []*VerifierWarning) *WarningsDuringVerification {
	return &WarningsDuringVerification{warnings}
}

func (*WarningsDuringVerification) Is_Message()                    {}
func (*WarningsDuringVerification) Name() string                   { return "warnings_during_verification" }
func (m *WarningsDuringVerification) Warnings() []*VerifierWarning { return m.warnings }
func (m *WarningsDuringVerification) String() string {
	return "warnings_during_verification(warnings=" + rt.Str(m.warnings) + ")"
}
func (*WarningsDuringVerification) ProductPrefix() string    { return "WarningsDuringVerification" }
func (m *WarningsDuringVerification) ProductElements() []any { return []any{m.warnings} }

// ---------------------------------------------------------------------------
// SimpleMessage: abstract class SimpleMessage(val text: String) extends Message.
// Concrete subclasses each supply their own name; the toString is shared.

// simpleMessageString is the lazy toString of SimpleMessage: s"$name(text=$text)".
func simpleMessageString(name string, text string) string {
	return fmt.Sprintf("%s(text=%s)", name, text)
}

// SimpleMessage is the sealed common shape of the simple messages (an interface here).
type SimpleMessage interface {
	Message
	Is_SimpleMessage()
	Text() string
}

// ConfigurationConfirmation is the case class ConfigurationConfirmation(text).
type ConfigurationConfirmation struct{ text string;sourceConfirmation *sourceConfigurationConfirmationOwner }

func NewConfigurationConfirmation(text string) *ConfigurationConfirmation {
	return &ConfigurationConfirmation{text:text}
}
func (*ConfigurationConfirmation) Is_Message()              {}
func (*ConfigurationConfirmation) Is_SimpleMessage()        {}
func (m *ConfigurationConfirmation) Name() string             { if m.sourceConfirmation!=nil{m.requireSourceConfirmation();return m.sourceConfirmation.name};return "configuration_confirmation" }
func (m *ConfigurationConfirmation) Text() string           { if m.sourceConfirmation!=nil{m.requireSourceConfirmation()};return m.text }
func (m *ConfigurationConfirmation) String() string         { if m.sourceConfirmation!=nil{v,k:=sourceConfigurationConfirmationString(m);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source ConfigurationConfirmation String"})};return v};return simpleMessageString(m.Name(), m.text) }
func (*ConfigurationConfirmation) ProductPrefix() string    { return "ConfigurationConfirmation" }
func (m *ConfigurationConfirmation) ProductElements() []any { if m.sourceConfirmation!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ConfigurationConfirmation product held"})};return []any{m.text} }

// ConfigurationWarning is the case class ConfigurationWarning(text).
type ConfigurationWarning struct{ text string }

func NewConfigurationWarning(text string) *ConfigurationWarning { return &ConfigurationWarning{text} }
func (*ConfigurationWarning) Is_Message()                       {}
func (*ConfigurationWarning) Is_SimpleMessage()                 {}
func (*ConfigurationWarning) Name() string                      { return "configuration_warning" }
func (m *ConfigurationWarning) Text() string                    { return m.text }
func (m *ConfigurationWarning) String() string                  { return simpleMessageString(m.Name(), m.text) }
func (*ConfigurationWarning) ProductPrefix() string             { return "ConfigurationWarning" }
func (m *ConfigurationWarning) ProductElements() []any          { return []any{m.text} }

// AnnotationWarning is the case class AnnotationWarning(text).
type AnnotationWarning struct{ text string }

func NewAnnotationWarning(text string) *AnnotationWarning { return &AnnotationWarning{text} }
func (*AnnotationWarning) Is_Message()                    {}
func (*AnnotationWarning) Is_SimpleMessage()              {}
func (*AnnotationWarning) Name() string                   { return "annotation_warning" }
func (m *AnnotationWarning) Text() string                 { return m.text }
func (m *AnnotationWarning) String() string               { return simpleMessageString(m.Name(), m.text) }
func (*AnnotationWarning) ProductPrefix() string          { return "AnnotationWarning" }
func (m *AnnotationWarning) ProductElements() []any       { return []any{m.text} }

// InternalWarningMessage is the case class InternalWarningMessage(text).
type InternalWarningMessage struct{ text string }

func NewInternalWarningMessage(text string) *InternalWarningMessage {
	return &InternalWarningMessage{text}
}
func (*InternalWarningMessage) Is_Message()              {}
func (*InternalWarningMessage) Is_SimpleMessage()        {}
func (*InternalWarningMessage) Name() string             { return "internal_warning_message" }
func (m *InternalWarningMessage) Text() string           { return m.text }
func (m *InternalWarningMessage) String() string         { return simpleMessageString(m.Name(), m.text) }
func (*InternalWarningMessage) ProductPrefix() string    { return "InternalWarningMessage" }
func (m *InternalWarningMessage) ProductElements() []any { return []any{m.text} }

// CopyrightReport is the case class CopyrightReport(text).
type CopyrightReport struct{ text string }

func NewCopyrightReport(text string) *CopyrightReport { return &CopyrightReport{text} }
func (*CopyrightReport) Is_Message()                  {}
func (*CopyrightReport) Is_SimpleMessage()            {}
func (*CopyrightReport) Name() string                 { return "copyright_report" }
func (m *CopyrightReport) Text() string               { return m.text }
func (m *CopyrightReport) String() string             { return simpleMessageString(m.Name(), m.text) }
func (*CopyrightReport) ProductPrefix() string        { return "CopyrightReport" }
func (m *CopyrightReport) ProductElements() []any     { return []any{m.text} }

// MissingDependencyReport is the case class MissingDependencyReport(text).
type MissingDependencyReport struct{ text string }

func NewMissingDependencyReport(text string) *MissingDependencyReport {
	return &MissingDependencyReport{text}
}
func (*MissingDependencyReport) Is_Message()              {}
func (*MissingDependencyReport) Is_SimpleMessage()        {}
func (*MissingDependencyReport) Name() string             { return "missing_dependency_report" }
func (m *MissingDependencyReport) Text() string           { return m.text }
func (m *MissingDependencyReport) String() string         { return simpleMessageString(m.Name(), m.text) }
func (*MissingDependencyReport) ProductPrefix() string    { return "MissingDependencyReport" }
func (m *MissingDependencyReport) ProductElements() []any { return []any{m.text} }

// PongMessage is the case class PongMessage(text).
// FIXME: for debug purposes only: a pong message can be reported to indicate
// that the verification backend is alive.
type PongMessage struct{ text string }

func NewPongMessage(text string) *PongMessage { return &PongMessage{text} }
func (*PongMessage) Is_Message()              {}
func (*PongMessage) Is_SimpleMessage()        {}
func (*PongMessage) Name() string             { return "dbg__pong" }
func (m *PongMessage) Text() string           { return m.text }
func (m *PongMessage) String() string         { return simpleMessageString(m.Name(), m.text) }
func (*PongMessage) ProductPrefix() string    { return "PongMessage" }
func (m *PongMessage) ProductElements() []any { return []any{m.text} }

// ---------------------------------------------------------------------------

// QuantifierInstantiationsMessage is the case class QuantifierInstantiationsMessage(quantifier, instantiations, max_gen, max_cost).
// quantifier refers to the name/qid of a smt quantifier.
type QuantifierInstantiationsMessage struct {
	quantifier     string
	instantiations int
	maxGen         int
	maxCost        int
}

func NewQuantifierInstantiationsMessage(quantifier string, instantiations int, maxGen int, maxCost int) *QuantifierInstantiationsMessage {
	return &QuantifierInstantiationsMessage{quantifier, instantiations, maxGen, maxCost}
}

func (*QuantifierInstantiationsMessage) Is_Message()           {}
func (*QuantifierInstantiationsMessage) Name() string          { return "quantifier_instantiations_message" }
func (m *QuantifierInstantiationsMessage) Quantifier() string  { return m.quantifier }
func (m *QuantifierInstantiationsMessage) Instantiations() int { return m.instantiations }
func (m *QuantifierInstantiationsMessage) MaxGen() int         { return m.maxGen }
func (m *QuantifierInstantiationsMessage) MaxCost() int        { return m.maxCost }
func (m *QuantifierInstantiationsMessage) String() string {
	return fmt.Sprintf("quantifier_instantiations_message(quantifier=%s, instantiations=%d, max_gen=%d, max_cost=%d)",
		m.quantifier, m.instantiations, m.maxGen, m.maxCost)
}
func (*QuantifierInstantiationsMessage) ProductPrefix() string {
	return "QuantifierInstantiationsMessage"
}
func (m *QuantifierInstantiationsMessage) ProductElements() []any {
	return []any{m.quantifier, m.instantiations, m.maxGen, m.maxCost}
}

// QuantifierChosenTriggersMessage is the case class QuantifierChosenTriggersMessage(quantifier, triggers, oldTriggers).
type QuantifierChosenTriggersMessage struct {
 sourceChosen *sourceChosenTriggersOwner
	quantifier  QuantifiedExp
	triggers    []*Trigger
	oldTriggers []*Trigger
	// quant_type is the val quant_type: quantifier.getClass.getSimpleName.
	quantType string
}

func NewQuantifierChosenTriggersMessage(quantifier QuantifiedExp, triggers []*Trigger, oldTriggers []*Trigger) *QuantifierChosenTriggersMessage {
	m := &QuantifierChosenTriggersMessage{quantifier: quantifier, triggers: triggers, oldTriggers: oldTriggers}
	m.quantType = quantifierSimpleClassName(quantifier)
	return m
}

// quantifierSimpleClassName is the Java getSimpleName of the concrete quantifier class (the Go type name).
func quantifierSimpleClassName(q QuantifiedExp) string {
	full := fmt.Sprintf("%T", q)
	return full[strings.LastIndex(full, ".")+1:]
}

// triggersString is the lazy val triggers_string: triggers.map(_.exps.mkString("{", ", ", "}")).mkString("[", ", ", "]").
func (m *QuantifierChosenTriggersMessage) triggersString() string {
 if m.sourceChosen!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source chosen triggers format held"})}
	return triggerListString(m.triggers)
}

// oldTriggersString is the lazy val oldTriggers_string.
func (m *QuantifierChosenTriggersMessage) oldTriggersString() string {
 if m.sourceChosen!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source chosen triggers format held"})}
	return triggerListString(m.oldTriggers)
}

func triggerListString(ts []*Trigger) string {
	parts := make([]string, 0, len(ts))
	for _, t := range ts {
		parts = append(parts, expsString(t.Exps()))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func expsString(es []Exp) string {
	parts := make([]string, 0, len(es))
	for _, e := range es {
		parts = append(parts, e.String())
	}
	return "{" + strings.Join(parts, ", ") + "}"
}

func (*QuantifierChosenTriggersMessage) Is_Message()                  {}
func (*QuantifierChosenTriggersMessage) Name() string                 { return "quantifier_chosen_triggers_message" }
func (m *QuantifierChosenTriggersMessage) Quantifier() QuantifiedExp { if m.sourceChosen!=nil&&!sourceChosenTriggersKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source chosen triggers report projection"})};return m.quantifier }
func (m *QuantifierChosenTriggersMessage) Triggers() []*Trigger       { if m.sourceChosen!=nil&&!sourceChosenTriggersKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source chosen triggers report projection"})};return m.triggers }
func (m *QuantifierChosenTriggersMessage) OldTriggers() []*Trigger    { if m.sourceChosen!=nil&&!sourceChosenTriggersKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source chosen triggers report projection"})};return m.oldTriggers }
func (m *QuantifierChosenTriggersMessage) Quant_type() string         { if m.sourceChosen!=nil&&!sourceChosenTriggersKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source chosen triggers report projection"})};return m.quantType }
func (m *QuantifierChosenTriggersMessage) String() string {
 if m.sourceChosen!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source chosen triggers format held"})}
	return fmt.Sprintf("quantifier_chosen_triggers_message(type=%s, quantifier=%s, triggers=%s), oldTriggers=%s)",
		m.quantType, m.quantifier.String(), m.triggersString(), m.oldTriggersString())
}
func (*QuantifierChosenTriggersMessage) ProductPrefix() string {
	return "QuantifierChosenTriggersMessage"
}
func (m *QuantifierChosenTriggersMessage) ProductElements() []any {
 if m.sourceChosen!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source chosen triggers native product held"})}
	return []any{m.quantifier, m.triggers, m.oldTriggers}
}

// VerificationTerminationMessage is the case class VerificationTerminationMessage().
type VerificationTerminationMessage struct{sourceTermination *sourceVerificationTerminationOwner}

func NewVerificationTerminationMessage() *VerificationTerminationMessage {
	return &VerificationTerminationMessage{}
}

func (*VerificationTerminationMessage) Is_Message()  {}
func (m *VerificationTerminationMessage) Name() string { if m.sourceTermination!=nil{if !ScopedSourceVerificationTerminationKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"source termination message name"})};return m.sourceTermination.name};return "verification_termination_message" }
func (m *VerificationTerminationMessage) String() string {
 if m.sourceTermination!=nil{if !ScopedSourceVerificationTerminationKnown(m){panic(SourceAnnotationInfoUnavailable{Stage:"source termination message string"})};return m.sourceTermination.text}
	return "verification_termination_message"
}
func (*VerificationTerminationMessage) ProductPrefix() string {
	return "VerificationTerminationMessage"
}
func (m *VerificationTerminationMessage) ProductElements() []any { if m.sourceTermination!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source termination message raw product held"})};return nil }

// BenchmarkingMessage is the case class BenchmarkingMessage(category, payload).
type BenchmarkingMessage struct {
	category string
	payload  string
}

func NewBenchmarkingMessage(category string, payload string) *BenchmarkingMessage {
	return &BenchmarkingMessage{category, payload}
}

func (*BenchmarkingMessage) Is_Message()        {}
func (*BenchmarkingMessage) Name() string       { return "benchmarking_message" }
func (m *BenchmarkingMessage) Category() string { return m.category }
func (m *BenchmarkingMessage) Payload() string  { return m.payload }
func (m *BenchmarkingMessage) String() string {
	return fmt.Sprintf("Benchmarking message of type %s with payload %s", m.category, m.payload)
}
func (*BenchmarkingMessage) ProductPrefix() string    { return "BenchmarkingMessage" }
func (m *BenchmarkingMessage) ProductElements() []any { return []any{m.category, m.payload} }

// BlockReachedMessage is the case class BlockReachedMessage(methodName, label, pathId).
// Reported when the block of a method CFG is reached.
type BlockReachedMessage struct {
	methodName string
	label      string
	pathID     int
}

func NewBlockReachedMessage(methodName string, label string, pathID int) *BlockReachedMessage {
	return &BlockReachedMessage{methodName, label, pathID}
}

func (*BlockReachedMessage) Is_Message()          {}
func (*BlockReachedMessage) Name() string         { return "block_reached_message" }
func (m *BlockReachedMessage) MethodName() string { return m.methodName }
func (m *BlockReachedMessage) Label() string      { return m.label }
func (m *BlockReachedMessage) PathId() int        { return m.pathID }
func (m *BlockReachedMessage) String() string {
	return fmt.Sprintf("block_reached_message(methodName=%s, label=%s, pathId=%d)", m.methodName, m.label, m.pathID)
}
func (*BlockReachedMessage) ProductPrefix() string { return "BlockReachedMessage" }
func (m *BlockReachedMessage) ProductElements() []any {
	return []any{m.methodName, m.label, m.pathID}
}

// BlockFailureMessage is the case class BlockFailureMessage(methodName, label, pathId).
// Reported when the block of a method CFG failed to verify.
type BlockFailureMessage struct {
	methodName string
	label      string
	pathID     int
}

func NewBlockFailureMessage(methodName string, label string, pathID int) *BlockFailureMessage {
	return &BlockFailureMessage{methodName, label, pathID}
}

func (*BlockFailureMessage) Is_Message()          {}
func (*BlockFailureMessage) Name() string         { return "block_failure_message" }
func (m *BlockFailureMessage) MethodName() string { return m.methodName }
func (m *BlockFailureMessage) Label() string      { return m.label }
func (m *BlockFailureMessage) PathId() int        { return m.pathID }
func (m *BlockFailureMessage) String() string {
	return fmt.Sprintf("block_failure_message(methodName=%s, label=%s, pathId=%d)", m.methodName, m.label, m.pathID)
}
func (*BlockFailureMessage) ProductPrefix() string { return "BlockFailureMessage" }
func (m *BlockFailureMessage) ProductElements() []any {
	return []any{m.methodName, m.label, m.pathID}
}

// VerifierStateMessage is the case class VerifierStateMessage(verifier, concerning, millisSinceProgress, state).
// Reports what a verifier is currently working on while verifying a member.
//
// Backends may emit this message when they have not made any observable progress for a while, e.g., because they
// are waiting for the underlying prover to answer a single hard query (see Silicon's `--reportStateAfter` option).
//
// verifier: The name of the backend.
// concerning: The member currently being verified.
// millisSinceProgress: Time (in milliseconds) since the backend last made observable progress on this member.
// state: The backend's current state; use VerifierState.render to obtain a human-readable description.
type VerifierStateMessage struct {
	verifier            string
	concerning          Entity
	millisSinceProgress Time
	state               *VerifierState
}

func NewVerifierStateMessage(verifier string, concerning Entity, millisSinceProgress Time, state *VerifierState) *VerifierStateMessage {
	return &VerifierStateMessage{verifier, concerning, millisSinceProgress, state}
}

func (*VerifierStateMessage) Is_Message()                 {}
func (*VerifierStateMessage) Name() string                { return "verifier_state_message" }
func (m *VerifierStateMessage) Verifier() string          { return m.verifier }
func (m *VerifierStateMessage) Concerning() Entity        { return m.concerning }
func (m *VerifierStateMessage) MillisSinceProgress() Time { return m.millisSinceProgress }
func (m *VerifierStateMessage) State() *VerifierState     { return m.state }
func (m *VerifierStateMessage) String() string {
	return fmt.Sprintf("verifier_state_message(verifier=%s, concerning=%s, millisSinceProgress=%d, state=%s)",
		m.verifier, m.concerning.Name(), m.millisSinceProgress, m.state.Render())
}
func (*VerifierStateMessage) ProductPrefix() string { return "VerifierStateMessage" }
func (m *VerifierStateMessage) ProductElements() []any {
	return []any{m.verifier, m.concerning, m.millisSinceProgress, m.state}
}

// VerifierState is the case class VerifierState(frames).
// The current state of a verifier, as a stack of frames: the first frame is the member's root frame, each further
// frame was entered by taking a branch (and hence carries a branch condition). Each frame lists the steps the
// verifier is currently in the middle of, e.g., the statement being executed and the assertion being consumed.
type VerifierState struct {
	frames []*VerifierStateFrame
	// render is the lazy val render: human-readable, multi-line rendering, outermost frame first, separated by "\n".
	render rt.Lazy[string]
}

func NewVerifierState(frames []*VerifierStateFrame) *VerifierState {
	return &VerifierState{frames: frames}
}

func (s *VerifierState) Frames() []*VerifierStateFrame { return s.frames }

// Render is the lazy val render of VerifierState.
func (s *VerifierState) Render() string {
	return s.render.Get(func() string {
		var lines []string
		for depth, frame := range s.frames {
			if c, ok := frame.branchCondition.Unpack(); ok {
				indent := 0
				if depth-1 > 0 {
					indent = depth - 1
				}
				lines = append(lines, strings.Repeat("  ", indent)+"branch "+c.Render()+":")
			}
			for _, step := range frame.steps {
				lines = append(lines, strings.Repeat("  ", depth)+step.Render())
			}
		}
		return strings.Join(lines, "\n")
	})
}

func (s *VerifierState) String() string {
	return "VerifierState(" + rt.Str(s.frames) + ")"
}
func (*VerifierState) ProductPrefix() string { return "VerifierState" }
func (s *VerifierState) ProductElements() []any {
	return []any{s.frames}
}

// VerifierStateFrame is the case class VerifierStateFrame(branchCondition, steps).
// branchCondition is the condition under which this frame was entered; None for the root frame.
// steps are the steps currently in progress within this frame, outermost first.
type VerifierStateFrame struct {
	branchCondition rt.Option[BranchCondition]
	steps           []*VerifierStep
}

func NewVerifierStateFrame(branchCondition rt.Option[BranchCondition], steps []*VerifierStep) *VerifierStateFrame {
	return &VerifierStateFrame{branchCondition, steps}
}

func (f *VerifierStateFrame) BranchCondition() rt.Option[BranchCondition] { return f.branchCondition }
func (f *VerifierStateFrame) Steps() []*VerifierStep                      { return f.steps }
func (*VerifierStateFrame) ProductPrefix() string                         { return "VerifierStateFrame" }
func (f *VerifierStateFrame) ProductElements() []any {
	return []any{f.branchCondition, f.steps}
}

// VerifierStep is the case class VerifierStep(kind, node, description).
// A step a verifier is currently in the middle of.
//
// kind: The kind of step, e.g., `execute`, `consume`, `produce`, `evaluate`, or `prover assert`.
// node: The AST node the step concerns (the executed statement, the consumed assertion, ...), if any.
//
//	Frontends can use the node's info, position, etc. to relate the step to their own input.
//
// description: Textual description of the step's subject, e.g., the statement or the prover query.
type VerifierStep struct {
	kind        string
	node        rt.Option[Node]
	description string
	render      rt.Lazy[string]
}

func NewVerifierStep(kind string, node rt.Option[Node], description string) *VerifierStep {
	return &VerifierStep{kind: kind, node: node, description: description}
}

func (s *VerifierStep) Kind() string          { return s.kind }
func (s *VerifierStep) Node() rt.Option[Node] { return s.node }
func (s *VerifierStep) Description() string   { return s.description }

// Render is the lazy val render of VerifierStep.
func (s *VerifierStep) Render() string {
	return s.render.Get(func() string {
		return VerifierStateObj.WithPosition(s.kind+" "+s.description, s.node)
	})
}
func (*VerifierStep) ProductPrefix() string { return "VerifierStep" }
func (s *VerifierStep) ProductElements() []any {
	return []any{s.kind, s.node, s.description}
}

// BranchCondition is the sealed trait of branch conditions.
type BranchCondition interface {
	Is_BranchCondition()
	Render() string
}

// BranchConditionObjT is the companion object of BranchCondition.
type BranchConditionObjT struct{ _ byte }

var BranchConditionObj = &BranchConditionObjT{}

// Condition is the case class BranchCondition.Condition(exp): the verifier branched on exp
// (already negated for else-branches).
type Condition struct {
	exp    Exp
	render rt.Lazy[string]
}

func NewCondition(exp Exp) *Condition { return &Condition{exp: exp} }

func (*Condition) Is_BranchCondition() {}
func (c *Condition) Exp() Exp          { return c.exp }
func (c *Condition) Render() string {
	return c.render.Get(func() string {
		var n Node = c.exp
		return VerifierStateObj.WithPosition(c.exp.String(), rt.Some(n))
	})
}
func (*Condition) ProductPrefix() string    { return "Condition" }
func (c *Condition) ProductElements() []any { return []any{c.exp} }

// OpaqueCondition is the case class BranchCondition.OpaqueCondition(description): a backend-internal
// condition that cannot be expressed as a Viper expression, e.g., a prover term.
type OpaqueCondition struct {
	description string
}

func NewOpaqueCondition(description string) *OpaqueCondition { return &OpaqueCondition{description} }

func (*OpaqueCondition) Is_BranchCondition()      {}
func (c *OpaqueCondition) Description() string    { return c.description }
func (c *OpaqueCondition) Render() string         { return c.description }
func (*OpaqueCondition) ProductPrefix() string    { return "OpaqueCondition" }
func (c *OpaqueCondition) ProductElements() []any { return []any{c.description} }

// Alternative is the case class BranchCondition.Alternative(index, count): the index-th (0-based) of count
// alternatives without an explicit condition, e.g., the successor edges of a CFG block.
type Alternative struct {
	index int
	count int
}

func NewAlternative(index int, count int) *Alternative { return &Alternative{index, count} }

func (*Alternative) Is_BranchCondition() {}
func (a *Alternative) Index() int        { return a.index }
func (a *Alternative) Count() int        { return a.count }
func (a *Alternative) Render() string {
	return fmt.Sprintf("alternative %d of %d", a.index+1, a.count)
}
func (*Alternative) ProductPrefix() string    { return "Alternative" }
func (a *Alternative) ProductElements() []any { return []any{a.index, a.count} }

// VerifierStateObjT is the companion object of VerifierState.
type VerifierStateObjT struct{ _ byte }

var VerifierStateObj = &VerifierStateObjT{}

// Position returns the "line:column" of a positioned node, if its position is a HasLineColumn.
func (*VerifierStateObjT) Position(node Node) rt.Option[string] {
	positioned, ok := node.(Positioned)
	if !ok {
		return rt.None[string]()
	}
	if lc, ok := positioned.Pos().(HasLineColumn); ok {
		return rt.Some(fmt.Sprintf("%d:%d", lc.Line(), lc.Column()))
	}
	return rt.None[string]()
}

// WithPosition appends the position of node to text, if one is available.
func (o *VerifierStateObjT) WithPosition(text string, node rt.Option[Node]) string {
	if n, ok := node.Unpack(); ok {
		if pos, ok := o.Position(n).Unpack(); ok {
			return fmt.Sprintf("%s (%s)", text, pos)
		}
	}
	return text
}

// PathProcessedMessage is the case class PathProcessedMessage(methodName, pathId, result).
// Reported when an execution path through the method has completed.
type PathProcessedMessage struct {
	methodName string
	pathID     int
	result     string
}

func NewPathProcessedMessage(methodName string, pathID int, result string) *PathProcessedMessage {
	return &PathProcessedMessage{methodName, pathID, result}
}

func (*PathProcessedMessage) Is_Message()          {}
func (*PathProcessedMessage) Name() string         { return "path_processed_message" }
func (m *PathProcessedMessage) MethodName() string { return m.methodName }
func (m *PathProcessedMessage) PathId() int        { return m.pathID }
func (m *PathProcessedMessage) Result() string     { return m.result }
func (m *PathProcessedMessage) String() string {
	return fmt.Sprintf("path_processed_message(methodName=%s, pathId=%d, result=%s)", m.methodName, m.pathID, m.result)
}
func (*PathProcessedMessage) ProductPrefix() string { return "PathProcessedMessage" }
func (m *PathProcessedMessage) ProductElements() []any {
	return []any{m.methodName, m.pathID, m.result}
}

// Pid_maybe is the case class field pid_maybe of BackendSubProcessReport.
func (m *BackendSubProcessReport) Pid_maybe() rt.Option[int64] { return m.pidMaybe }

// Max_gen is the case class field max_gen of QuantifierInstantiationsMessage.
func (m *QuantifierInstantiationsMessage) Max_gen() int { return m.maxGen }

// Max_cost is the case class field max_cost of QuantifierInstantiationsMessage.
func (m *QuantifierInstantiationsMessage) Max_cost() int { return m.maxCost }

// Triggers_string is the lazy val triggers_string of QuantifierChosenTriggersMessage.
func (m *QuantifierChosenTriggersMessage) Triggers_string() string { return m.triggersString() }

// OldTriggers_string is the lazy val oldTriggers_string of QuantifierChosenTriggersMessage.
func (m *QuantifierChosenTriggersMessage) OldTriggers_string() string { return m.oldTriggersString() }

// Quant_type is the val quant_type of QuantifierChosenTriggersMessage.
// (Same value as QuantType; the Go name follows members.tsv.)

// reporterMessageStripMargin is Scala's StringOps.stripMargin for the ExecutionTraceReport text.
func reporterMessageStripMargin(s string) string {
	lines := strings.Split(s, "\n")
	for i, l := range lines {
		trimmed := strings.TrimLeftFunc(l, func(r rune) bool { return r <= ' ' })
		if strings.HasPrefix(trimmed, "|") {
			lines[i] = strings.TrimPrefix(trimmed, "|")
		}
	}
	return strings.Join(lines, "\n")
}
