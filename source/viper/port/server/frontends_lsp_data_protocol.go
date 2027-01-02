// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/DataProtocol.scala

package server

import (
	"fmt"

	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Strings that are null upstream are *string; every other String is a Go string.
// A nil slice is a null array.

// dataProtocolNullable boxes a nullable field: nil becomes null and never a typed nil.
func dataProtocolNullable[T any](p *T) any {
	if p == nil {
		return nil
	}
	if s, ok := any(p).(*string); ok {
		return *s
	}
	return p
}

type VerificationSuccessT struct {
	rt.Enumeration
	na_ *rt.EnumValue
	success_ *rt.EnumValue
	parsingFailed_ *rt.EnumValue
	typecheckingFailed_ *rt.EnumValue
	verificationFailed_ *rt.EnumValue // Manually aborted verification
	aborted_ *rt.EnumValue // Caused by internal error
	error_ *rt.EnumValue // Caused by verification taking too long
	timeout_ *rt.EnumValue
}

var VerificationSuccess = newVerificationSuccessT()

func newVerificationSuccessT() *VerificationSuccessT {
	x := &VerificationSuccessT{}
	x.na_ = x.NewValue("NA")
	x.success_ = x.NewValue("Success")
	x.parsingFailed_ = x.NewValue("ParsingFailed")
	x.typecheckingFailed_ = x.NewValue("TypecheckingFailed")
	x.verificationFailed_ = x.NewValue("VerificationFailed")
	x.aborted_ = x.NewValue("Aborted")
	x.error_ = x.NewValue("Error")
	x.timeout_ = x.NewValue("Timeout")
	return x
}

func (x *VerificationSuccessT) NA() *rt.EnumValue { return x.na_ }
func (x *VerificationSuccessT) Success() *rt.EnumValue { return x.success_ }
func (x *VerificationSuccessT) ParsingFailed() *rt.EnumValue { return x.parsingFailed_ }
func (x *VerificationSuccessT) TypecheckingFailed() *rt.EnumValue { return x.typecheckingFailed_ }
func (x *VerificationSuccessT) VerificationFailed() *rt.EnumValue { return x.verificationFailed_ }
func (x *VerificationSuccessT) Aborted() *rt.EnumValue { return x.aborted_ }
func (x *VerificationSuccessT) Error() *rt.EnumValue { return x.error_ }
func (x *VerificationSuccessT) Timeout() *rt.EnumValue { return x.timeout_ }

type VerificationStateT struct {
	rt.Enumeration
	stopped_ *rt.EnumValue
	starting_ *rt.EnumValue
	verificationRunning_ *rt.EnumValue
	verificationPrintingHelp_ *rt.EnumValue
	verificationReporting_ *rt.EnumValue
	postProcessing_ *rt.EnumValue
	ready_ *rt.EnumValue
	stopping_ *rt.EnumValue
	stage_ *rt.EnumValue
	constructingAst_ *rt.EnumValue
}

var VerificationState = newVerificationStateT()

func newVerificationStateT() *VerificationStateT {
	x := &VerificationStateT{}
	x.stopped_ = x.NewValue("Stopped")
	x.starting_ = x.NewValue("Starting")
	x.verificationRunning_ = x.NewValue("VerificationRunning")
	x.verificationPrintingHelp_ = x.NewValue("VerificationPrintingHelp")
	x.verificationReporting_ = x.NewValue("VerificationReporting")
	x.postProcessing_ = x.NewValue("PostProcessing")
	x.ready_ = x.NewValue("Ready")
	x.stopping_ = x.NewValue("Stopping")
	x.stage_ = x.NewValue("Stage")
	x.constructingAst_ = x.NewValue("ConstructingAst")
	return x
}

func (x *VerificationStateT) Stopped() *rt.EnumValue { return x.stopped_ }
func (x *VerificationStateT) Starting() *rt.EnumValue { return x.starting_ }
func (x *VerificationStateT) VerificationRunning() *rt.EnumValue { return x.verificationRunning_ }
func (x *VerificationStateT) VerificationPrintingHelp() *rt.EnumValue { return x.verificationPrintingHelp_ }
func (x *VerificationStateT) VerificationReporting() *rt.EnumValue { return x.verificationReporting_ }
func (x *VerificationStateT) PostProcessing() *rt.EnumValue { return x.postProcessing_ }
func (x *VerificationStateT) Ready() *rt.EnumValue { return x.ready_ }
func (x *VerificationStateT) Stopping() *rt.EnumValue { return x.stopping_ }
func (x *VerificationStateT) Stage() *rt.EnumValue { return x.stage_ }
func (x *VerificationStateT) ConstructingAst() *rt.EnumValue { return x.constructingAst_ }

// Apply is the inherited Enumeration.apply(Int): the value with the given id.
func (x *VerificationStateT) Apply(id int) *rt.EnumValue {
	for _, v := range x.Values() {
		if v.Id() == id {
			return v
		}
	}
	panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: %d", id)))
}

type SettingsErrorTypeT struct {
	rt.Enumeration
	error_ *rt.EnumValue
	warning_ *rt.EnumValue
}

var SettingsErrorType = newSettingsErrorTypeT()

func newSettingsErrorTypeT() *SettingsErrorTypeT {
	x := &SettingsErrorTypeT{}
	x.error_ = x.NewValue("Error")
	x.warning_ = x.NewValue("Warning")
	return x
}

func (x *SettingsErrorTypeT) Error() *rt.EnumValue { return x.error_ }
func (x *SettingsErrorTypeT) Warning() *rt.EnumValue { return x.warning_ }

type LogLevelT struct {
	rt.Enumeration
	none_ *rt.EnumValue // No output
	default_ *rt.EnumValue // Only verification specific output
	info_ *rt.EnumValue // Some info about internal state, critical errors
	verbose_ *rt.EnumValue // More info about internal state
	debug_ *rt.EnumValue // Detailed information about internal state, non critical errors
	lowLevelDebug_ *rt.EnumValue // all output of used tools is written to logFile, some of it also to the console
}

var LogLevel = newLogLevelT()

func newLogLevelT() *LogLevelT {
	x := &LogLevelT{}
	x.none_ = x.NewValue("None")
	x.default_ = x.NewValue("Default")
	x.info_ = x.NewValue("Info")
	x.verbose_ = x.NewValue("Verbose")
	x.debug_ = x.NewValue("Debug")
	x.lowLevelDebug_ = x.NewValue("LowLevelDebug")
	return x
}

func (x *LogLevelT) None() *rt.EnumValue { return x.none_ }
func (x *LogLevelT) Default() *rt.EnumValue { return x.default_ }
func (x *LogLevelT) Info() *rt.EnumValue { return x.info_ }
func (x *LogLevelT) Verbose() *rt.EnumValue { return x.verbose_ }
func (x *LogLevelT) Debug() *rt.EnumValue { return x.debug_ }
func (x *LogLevelT) LowLevelDebug() *rt.EnumValue { return x.lowLevelDebug_ }

type BackendOutputTypeT struct{ _ byte }

var BackendOutputType = &BackendOutputTypeT{}

func (*BackendOutputTypeT) Start() string { return "Start" }
func (*BackendOutputTypeT) End() string { return "End" }
func (*BackendOutputTypeT) VerificationStart() string { return "VerificationStart" }
func (*BackendOutputTypeT) MethodVerified() string { return "MethodVerified" }
func (*BackendOutputTypeT) FunctionVerified() string { return "FunctionVerified" }
func (*BackendOutputTypeT) PredicateVerified() string { return "PredicateVerified" }
func (*BackendOutputTypeT) Error() string { return "Error" }
func (*BackendOutputTypeT) Outline() string { return "Outline" }
func (*BackendOutputTypeT) Definitions() string { return "Definitions" }
func (*BackendOutputTypeT) Success() string { return "Success" }
func (*BackendOutputTypeT) Stopped() string { return "Stopped" }

type ProgressParams struct {
	data *Progress
	logLevel int
}

func NewProgressParams(data *Progress, logLevel int) *ProgressParams {
	return &ProgressParams{data: data, logLevel: logLevel}
}
func (x *ProgressParams) Data() *Progress { return x.data }
func (x *ProgressParams) LogLevel() int { return x.logLevel }
func (*ProgressParams) ProductPrefix() string { return "ProgressParams" }
func (x *ProgressParams) ProductElements() []any {
	return []any{x.data, x.logLevel}
}

type Progress struct {
	domain string
	current float64
	total float64
	progress float64
	postfix float64
}

func NewProgress(domain string, current float64, total float64, progress float64, postfix float64) *Progress {
	return &Progress{domain: domain, current: current, total: total, progress: progress, postfix: postfix}
}
func (x *Progress) Domain() string { return x.domain }
func (x *Progress) Current() float64 { return x.current }
func (x *Progress) Total() float64 { return x.total }
func (x *Progress) Progress() float64 { return x.progress }
func (x *Progress) Postfix() float64 { return x.postfix }
func (*Progress) ProductPrefix() string { return "Progress" }
func (x *Progress) ProductElements() []any {
	return []any{x.domain, x.current, x.total, x.progress, x.postfix}
}

type BackendProperties struct {
	name string
	backend_type string
	paths []string // upstream default: null
	engine string // upstream default: "Viper"
	timeout int // upstream default: 5000
	stages []*Stage // upstream default: null
	stoppingTimeout int // upstream default: 5000
	version *string // upstream default: null
}

func NewBackendProperties(name string, backend_type string, paths []string, engine string, timeout int, stages []*Stage, stoppingTimeout int, version *string) *BackendProperties {
	return &BackendProperties{name: name, backend_type: backend_type, paths: paths, engine: engine, timeout: timeout, stages: stages, stoppingTimeout: stoppingTimeout, version: version}
}
func (x *BackendProperties) Name() string { return x.name }
func (x *BackendProperties) Backend_type() string { return x.backend_type }
func (x *BackendProperties) Paths() []string { return x.paths }
func (x *BackendProperties) Engine() string { return x.engine }
func (x *BackendProperties) Timeout() int { return x.timeout }
func (x *BackendProperties) Stages() []*Stage { return x.stages }
func (x *BackendProperties) StoppingTimeout() int { return x.stoppingTimeout }
func (x *BackendProperties) Version() *string { return x.version }
func (*BackendProperties) ProductPrefix() string { return "BackendProperties" }
func (x *BackendProperties) ProductElements() []any {
	return []any{x.name, x.backend_type, x.paths, x.engine, x.timeout, x.stages, x.stoppingTimeout, dataProtocolNullable(x.version)}
}

type VerifyParams struct {
	uri string // file to verify
	content string // contents of file to verify
	manuallyTriggered bool // was the verification triggered manually
	workspace string // the path to the open workspace folder
	backend string
	customArgs string // contains the path of the file that should be verified
}

func NewVerifyParams(uri string, content string, manuallyTriggered bool, workspace string, backend string, customArgs string) *VerifyParams {
	return &VerifyParams{uri: uri, content: content, manuallyTriggered: manuallyTriggered, workspace: workspace, backend: backend, customArgs: customArgs}
}
func (x *VerifyParams) Uri() string { return x.uri }
func (x *VerifyParams) Content() string { return x.content }
func (x *VerifyParams) ManuallyTriggered() bool { return x.manuallyTriggered }
func (x *VerifyParams) Workspace() string { return x.workspace }
func (x *VerifyParams) Backend() string { return x.backend }
func (x *VerifyParams) CustomArgs() string { return x.customArgs }
func (*VerifyParams) ProductPrefix() string { return "VerifyParams" }
func (x *VerifyParams) ProductElements() []any {
	return []any{x.uri, x.content, x.manuallyTriggered, x.workspace, x.backend, x.customArgs}
}

type ReformatParams struct {
	uri string
}

func NewReformatParams(uri string) *ReformatParams {
	return &ReformatParams{uri: uri}
}
func (x *ReformatParams) Uri() string { return x.uri }
func (*ReformatParams) ProductPrefix() string { return "ReformatParams" }
func (x *ReformatParams) ProductElements() []any {
	return []any{x.uri}
}

type SettingsError struct {
	errorType *rt.EnumValue
	msg string
}

func NewSettingsError(errorType *rt.EnumValue, msg string) *SettingsError {
	return &SettingsError{errorType: errorType, msg: msg}
}
func (x *SettingsError) ErrorType() *rt.EnumValue { return x.errorType }
func (x *SettingsError) Msg() string { return x.msg }
func (*SettingsError) ProductPrefix() string { return "SettingsError" }
func (x *SettingsError) ProductElements() []any {
	return []any{x.errorType, x.msg}
}

type Stage struct {
	name string // The per backend unique name of this stage
	isVerification bool // Enable if this stage is describing a verification
	mainMethod string // The method to invoke when staring the stage
	customArguments string // the commandline arguments for the java engine
	onParsingError string // The name of the stage to start in case of a parsing error
	onTypeCheckingError string // The name of the stage to start in case of a type checking error
	onVerificationError string // The name of the stage to start in case of a verification error
	onSuccess string // The name of the stage to start in case of a success
}

func NewStage(name string, isVerification bool, mainMethod string, customArguments string, onParsingError string, onTypeCheckingError string, onVerificationError string, onSuccess string) *Stage {
	return &Stage{name: name, isVerification: isVerification, mainMethod: mainMethod, customArguments: customArguments, onParsingError: onParsingError, onTypeCheckingError: onTypeCheckingError, onVerificationError: onVerificationError, onSuccess: onSuccess}
}
func (x *Stage) Name() string { return x.name }
func (x *Stage) IsVerification() bool { return x.isVerification }
func (x *Stage) MainMethod() string { return x.mainMethod }
func (x *Stage) CustomArguments() string { return x.customArguments }
func (x *Stage) OnParsingError() string { return x.onParsingError }
func (x *Stage) OnTypeCheckingError() string { return x.onTypeCheckingError }
func (x *Stage) OnVerificationError() string { return x.onVerificationError }
func (x *Stage) OnSuccess() string { return x.onSuccess }
func (*Stage) ProductPrefix() string { return "Stage" }
func (x *Stage) ProductElements() []any {
	return []any{x.name, x.isVerification, x.mainMethod, x.customArguments, x.onParsingError, x.onTypeCheckingError, x.onVerificationError, x.onSuccess}
}

type PlatformDependentPath struct {
	windows rt.Option[string]
	mac rt.Option[string]
	linux rt.Option[string]
}

func NewPlatformDependentPath(windows rt.Option[string], mac rt.Option[string], linux rt.Option[string]) *PlatformDependentPath {
	return &PlatformDependentPath{windows: windows, mac: mac, linux: linux}
}
func (x *PlatformDependentPath) Windows() rt.Option[string] { return x.windows }
func (x *PlatformDependentPath) Mac() rt.Option[string] { return x.mac }
func (x *PlatformDependentPath) Linux() rt.Option[string] { return x.linux }
func (*PlatformDependentPath) ProductPrefix() string { return "PlatformDependentPath" }
func (x *PlatformDependentPath) ProductElements() []any {
	return []any{x.windows, x.mac, x.linux}
}

type PlatformDependentURL struct {
	windows rt.Option[string]
	mac rt.Option[string]
	linux rt.Option[string]
}

func NewPlatformDependentURL(windows rt.Option[string], mac rt.Option[string], linux rt.Option[string]) *PlatformDependentURL {
	return &PlatformDependentURL{windows: windows, mac: mac, linux: linux}
}
func (x *PlatformDependentURL) Windows() rt.Option[string] { return x.windows }
func (x *PlatformDependentURL) Mac() rt.Option[string] { return x.mac }
func (x *PlatformDependentURL) Linux() rt.Option[string] { return x.linux }
func (*PlatformDependentURL) ProductPrefix() string { return "PlatformDependentURL" }
func (x *PlatformDependentURL) ProductElements() []any {
	return []any{x.windows, x.mac, x.linux}
}

// scope == null means global scope
type Definition struct {
	definition_type silver.SymbolKind
	name string
	uri string
	hover string
	code_location *LSPRange
	scope *LSPRange
	signatureHelp rt.Option[*SignatureHelp] // upstream default: None
}

func NewDefinition(definition_type silver.SymbolKind, name string, uri string, hover string, code_location *LSPRange, scope *LSPRange, signatureHelp rt.Option[*SignatureHelp]) *Definition {
	return &Definition{definition_type: definition_type, name: name, uri: uri, hover: hover, code_location: code_location, scope: scope, signatureHelp: signatureHelp}
}
func (x *Definition) Definition_type() silver.SymbolKind { return x.definition_type }
func (x *Definition) Name() string { return x.name }
func (x *Definition) Uri() string { return x.uri }
func (x *Definition) Hover() string { return x.hover }
func (x *Definition) Code_location() *LSPRange { return x.code_location }
func (x *Definition) Scope() *LSPRange { return x.scope }
func (x *Definition) SignatureHelp() rt.Option[*SignatureHelp] { return x.signatureHelp }
func (*Definition) ProductPrefix() string { return "Definition" }
func (x *Definition) ProductElements() []any {
	return []any{x.definition_type, x.name, x.uri, x.hover, dataProtocolNullable(x.code_location), dataProtocolNullable(x.scope), x.signatureHelp}
}

type SignatureHelp struct {
	label string
	args []*lsp4j.ParameterInformation
}

func NewSignatureHelp(label string, args []*lsp4j.ParameterInformation) *SignatureHelp {
	return &SignatureHelp{label: label, args: args}
}
func (x *SignatureHelp) Label() string { return x.label }
func (x *SignatureHelp) Args() []*lsp4j.ParameterInformation { return x.args }
func (*SignatureHelp) ProductPrefix() string { return "SignatureHelp" }
func (x *SignatureHelp) ProductElements() []any {
	return []any{x.label, x.args}
}

type Lsp4jSemanticHighlight struct {
	lineDelta int
	columnDelta int
	length int
	typ int
	modifiers int
}

func NewLsp4jSemanticHighlight(lineDelta int, columnDelta int, length int, typ int, modifiers int) *Lsp4jSemanticHighlight {
	return &Lsp4jSemanticHighlight{lineDelta: lineDelta, columnDelta: columnDelta, length: length, typ: typ, modifiers: modifiers}
}
func (x *Lsp4jSemanticHighlight) LineDelta() int { return x.lineDelta }
func (x *Lsp4jSemanticHighlight) ColumnDelta() int { return x.columnDelta }
func (x *Lsp4jSemanticHighlight) Length() int { return x.length }
func (x *Lsp4jSemanticHighlight) Typ() int { return x.typ }
func (x *Lsp4jSemanticHighlight) Modifiers() int { return x.modifiers }
func (*Lsp4jSemanticHighlight) ProductPrefix() string { return "Lsp4jSemanticHighlight" }
func (x *Lsp4jSemanticHighlight) ProductElements() []any {
	return []any{x.lineDelta, x.columnDelta, x.length, x.typ, x.modifiers}
}
func (x *Lsp4jSemanticHighlight) ToSeq() []int {
	return []int{x.lineDelta, x.columnDelta, x.length, x.typ, x.modifiers}
}

type BackendOutput struct {
	typ string
	name *string // upstream default: null
	backendType *string // upstream default: null
	nofMethods int // upstream default: -1
	nofPredicates int // upstream default: -1
	nofFunctions int // for End; upstream default: -1
	time int64 // for Error; upstream default: -1
	file *string // upstream default: null
	errors []error // for Outline; upstream default: null
	definitions []*Definition // upstream default: null
}

func NewBackendOutput(typ string, name *string, backendType *string, nofMethods int, nofPredicates int, nofFunctions int, time int64, file *string, errors []error, definitions []*Definition) *BackendOutput {
	return &BackendOutput{typ: typ, name: name, backendType: backendType, nofMethods: nofMethods, nofPredicates: nofPredicates, nofFunctions: nofFunctions, time: time, file: file, errors: errors, definitions: definitions}
}
func (x *BackendOutput) Typ() string { return x.typ }
func (x *BackendOutput) Name() *string { return x.name }
func (x *BackendOutput) BackendType() *string { return x.backendType }
func (x *BackendOutput) NofMethods() int { return x.nofMethods }
func (x *BackendOutput) NofPredicates() int { return x.nofPredicates }
func (x *BackendOutput) NofFunctions() int { return x.nofFunctions }
func (x *BackendOutput) Time() int64 { return x.time }
func (x *BackendOutput) File() *string { return x.file }
func (x *BackendOutput) Errors() []error { return x.errors }
func (x *BackendOutput) Definitions() []*Definition { return x.definitions }
func (*BackendOutput) ProductPrefix() string { return "BackendOutput" }
func (x *BackendOutput) ProductElements() []any {
	return []any{x.typ, dataProtocolNullable(x.name), dataProtocolNullable(x.backendType), x.nofMethods, x.nofPredicates, x.nofFunctions, x.time, dataProtocolNullable(x.file), x.errors, x.definitions}
}

////////////////////////////////////////////////////////////////////////////////////////////////////
//////              SETTINGS                                                                 ///////
////////////////////////////////////////////////////////////////////////////////////////////////////

type GetVersionRequest struct {
	clientVersion string
}

func NewGetVersionRequest(clientVersion string) *GetVersionRequest {
	return &GetVersionRequest{clientVersion: clientVersion}
}
func (x *GetVersionRequest) ClientVersion() string { return x.clientVersion }
func (*GetVersionRequest) ProductPrefix() string { return "GetVersionRequest" }
func (x *GetVersionRequest) ProductElements() []any {
	return []any{x.clientVersion}
}

type GetVersionResponse struct {
	serverVersion string
	error *string // error message if client is not supported by server, null otherwise; upstream default: null
}

func NewGetVersionResponse(serverVersion string, error *string) *GetVersionResponse {
	return &GetVersionResponse{serverVersion: serverVersion, error: error}
}
func (x *GetVersionResponse) ServerVersion() string { return x.serverVersion }
func (x *GetVersionResponse) Error() *string { return x.error }
func (*GetVersionResponse) ProductPrefix() string { return "GetVersionResponse" }
func (x *GetVersionResponse) ProductElements() []any {
	return []any{x.serverVersion, dataProtocolNullable(x.error)}
}

type LogParams struct {
	data string
	logLevel int
}

func NewLogParams(data string, logLevel int) *LogParams {
	return &LogParams{data: data, logLevel: logLevel}
}
func (x *LogParams) Data() string { return x.data }
func (x *LogParams) LogLevel() int { return x.logLevel }
func (*LogParams) ProductPrefix() string { return "LogParams" }
func (x *LogParams) ProductElements() []any {
	return []any{x.data, x.logLevel}
}

type HintMessage struct {
	message string
	showSettingsButton bool
	showViperToolsUpdateButton bool
}

func NewHintMessage(message string, showSettingsButton bool, showViperToolsUpdateButton bool) *HintMessage {
	return &HintMessage{message: message, showSettingsButton: showSettingsButton, showViperToolsUpdateButton: showViperToolsUpdateButton}
}
func (x *HintMessage) Message() string { return x.message }
func (x *HintMessage) ShowSettingsButton() bool { return x.showSettingsButton }
func (x *HintMessage) ShowViperToolsUpdateButton() bool { return x.showViperToolsUpdateButton }
func (*HintMessage) ProductPrefix() string { return "HintMessage" }
func (x *HintMessage) ProductElements() []any {
	return []any{x.message, x.showSettingsButton, x.showViperToolsUpdateButton}
}

type BackendReadyParams struct {
	name string // name of the backend ready to use
	restarted bool // should the open file be reverified
	isViperServer bool
}

func NewBackendReadyParams(name string, restarted bool, isViperServer bool) *BackendReadyParams {
	return &BackendReadyParams{name: name, restarted: restarted, isViperServer: isViperServer}
}
func (x *BackendReadyParams) Name() string { return x.name }
func (x *BackendReadyParams) Restarted() bool { return x.restarted }
func (x *BackendReadyParams) IsViperServer() bool { return x.isViperServer }
func (*BackendReadyParams) ProductPrefix() string { return "BackendReadyParams" }
func (x *BackendReadyParams) ProductElements() []any {
	return []any{x.name, x.restarted, x.isViperServer}
}

type BackendStartedParams struct {
	name string
	forceRestart bool // upstream default: false
	isViperServer bool // upstream default: true
}

func NewBackendStartedParams(name string, forceRestart bool, isViperServer bool) *BackendStartedParams {
	return &BackendStartedParams{name: name, forceRestart: forceRestart, isViperServer: isViperServer}
}
func (x *BackendStartedParams) Name() string { return x.name }
func (x *BackendStartedParams) ForceRestart() bool { return x.forceRestart }
func (x *BackendStartedParams) IsViperServer() bool { return x.isViperServer }
func (*BackendStartedParams) ProductPrefix() string { return "BackendStartedParams" }
func (x *BackendStartedParams) ProductElements() []any {
	return []any{x.name, x.forceRestart, x.isViperServer}
}

type StateChangeParams struct {
	newState int
	progress float64 // upstream default: -1
	success int // upstream default: NA.id
	verificationCompleted float64 // upstream default: -1
	manuallyTriggered float64 // upstream default: -1
	filename *string // upstream default: null
	backendName *string // upstream default: null
	time float64 // [sec]; upstream default: -1
	verificationNeeded float64 // upstream default: -1
	uri *string // upstream default: null
	stage *string // upstream default: null
	error *string // upstream default: null
}

func NewStateChangeParams(newState int, progress float64, success int, verificationCompleted float64, manuallyTriggered float64, filename *string, backendName *string, time float64, verificationNeeded float64, uri *string, stage *string, error *string) *StateChangeParams {
	return &StateChangeParams{newState: newState, progress: progress, success: success, verificationCompleted: verificationCompleted, manuallyTriggered: manuallyTriggered, filename: filename, backendName: backendName, time: time, verificationNeeded: verificationNeeded, uri: uri, stage: stage, error: error}
}
func (x *StateChangeParams) NewState() int { return x.newState }
func (x *StateChangeParams) Progress() float64 { return x.progress }
func (x *StateChangeParams) Success() int { return x.success }
func (x *StateChangeParams) VerificationCompleted() float64 { return x.verificationCompleted }
func (x *StateChangeParams) ManuallyTriggered() float64 { return x.manuallyTriggered }
func (x *StateChangeParams) Filename() *string { return x.filename }
func (x *StateChangeParams) BackendName() *string { return x.backendName }
func (x *StateChangeParams) Time() float64 { return x.time }
func (x *StateChangeParams) VerificationNeeded() float64 { return x.verificationNeeded }
func (x *StateChangeParams) Uri() *string { return x.uri }
func (x *StateChangeParams) Stage() *string { return x.stage }
func (x *StateChangeParams) Error() *string { return x.error }
func (*StateChangeParams) ProductPrefix() string { return "StateChangeParams" }
func (x *StateChangeParams) ProductElements() []any {
	return []any{x.newState, x.progress, x.success, x.verificationCompleted, x.manuallyTriggered, dataProtocolNullable(x.filename), dataProtocolNullable(x.backendName), x.time, x.verificationNeeded, dataProtocolNullable(x.uri), dataProtocolNullable(x.stage), dataProtocolNullable(x.error)}
}

type UnhandledViperServerMessageTypeParams struct {
	msgType string
	msg string
	logLevel int
}

func NewUnhandledViperServerMessageTypeParams(msgType string, msg string, logLevel int) *UnhandledViperServerMessageTypeParams {
	return &UnhandledViperServerMessageTypeParams{msgType: msgType, msg: msg, logLevel: logLevel}
}
func (x *UnhandledViperServerMessageTypeParams) MsgType() string { return x.msgType }
func (x *UnhandledViperServerMessageTypeParams) Msg() string { return x.msg }
func (x *UnhandledViperServerMessageTypeParams) LogLevel() int { return x.logLevel }
func (*UnhandledViperServerMessageTypeParams) ProductPrefix() string { return "UnhandledViperServerMessageTypeParams" }
func (x *UnhandledViperServerMessageTypeParams) ProductElements() []any {
	return []any{x.msgType, x.msg, x.logLevel}
}

// @param uri nullable (null indicates that the cache for all files should be flushed)
// @param backend non-null
type FlushCacheParams struct {
	uri *string
	backend *string
}

func NewFlushCacheParams(uri *string, backend *string) *FlushCacheParams {
	return &FlushCacheParams{uri: uri, backend: backend}
}
func (x *FlushCacheParams) Uri() *string { return x.uri }
func (x *FlushCacheParams) Backend() *string { return x.backend }
func (*FlushCacheParams) ProductPrefix() string { return "FlushCacheParams" }
func (x *FlushCacheParams) ProductElements() []any {
	return []any{dataProtocolNullable(x.uri), dataProtocolNullable(x.backend)}
}

type StopVerificationRequest struct {
	uri string
}

func NewStopVerificationRequest(uri string) *StopVerificationRequest {
	return &StopVerificationRequest{uri: uri}
}
func (x *StopVerificationRequest) Uri() string { return x.uri }
func (*StopVerificationRequest) ProductPrefix() string { return "StopVerificationRequest" }
func (x *StopVerificationRequest) ProductElements() []any {
	return []any{x.uri}
}

type StopVerificationResponse struct {
	success bool
}

func NewStopVerificationResponse(success bool) *StopVerificationResponse {
	return &StopVerificationResponse{success: success}
}
func (x *StopVerificationResponse) Success() bool { return x.success }
func (*StopVerificationResponse) ProductPrefix() string { return "StopVerificationResponse" }
func (x *StopVerificationResponse) ProductElements() []any {
	return []any{x.success}
}

type GetLanguageServerUrlResponse struct {
	url string
}

func NewGetLanguageServerUrlResponse(url string) *GetLanguageServerUrlResponse {
	return &GetLanguageServerUrlResponse{url: url}
}
func (x *GetLanguageServerUrlResponse) Url() string { return x.url }
func (*GetLanguageServerUrlResponse) ProductPrefix() string { return "GetLanguageServerUrlResponse" }
func (x *GetLanguageServerUrlResponse) ProductElements() []any {
	return []any{x.url}
}

type RemoveDiagnosticsRequest struct {
	uri *string
}

func NewRemoveDiagnosticsRequest(uri *string) *RemoveDiagnosticsRequest {
	return &RemoveDiagnosticsRequest{uri: uri}
}
func (x *RemoveDiagnosticsRequest) Uri() *string { return x.uri }
func (*RemoveDiagnosticsRequest) ProductPrefix() string { return "RemoveDiagnosticsRequest" }
func (x *RemoveDiagnosticsRequest) ProductElements() []any {
	return []any{dataProtocolNullable(x.uri)}
}

type RemoveDiagnosticsResponse struct {
	success bool
}

func NewRemoveDiagnosticsResponse(success bool) *RemoveDiagnosticsResponse {
	return &RemoveDiagnosticsResponse{success: success}
}
func (x *RemoveDiagnosticsResponse) Success() bool { return x.success }
func (*RemoveDiagnosticsResponse) ProductPrefix() string { return "RemoveDiagnosticsResponse" }
func (x *RemoveDiagnosticsResponse) ProductElements() []any {
	return []any{x.success}
}

type GetViperFileEndingsResponse struct {
	fileEndings []string
}

func NewGetViperFileEndingsResponse(fileEndings []string) *GetViperFileEndingsResponse {
	return &GetViperFileEndingsResponse{fileEndings: fileEndings}
}
func (x *GetViperFileEndingsResponse) FileEndings() []string { return x.fileEndings }
func (*GetViperFileEndingsResponse) ProductPrefix() string { return "GetViperFileEndingsResponse" }
func (x *GetViperFileEndingsResponse) ProductElements() []any {
	return []any{x.fileEndings}
}

type GetIdentifierResponse struct {
	identifier string
}

func NewGetIdentifierResponse(identifier string) *GetIdentifierResponse {
	return &GetIdentifierResponse{identifier: identifier}
}
func (x *GetIdentifierResponse) Identifier() string { return x.identifier }
func (*GetIdentifierResponse) ProductPrefix() string { return "GetIdentifierResponse" }
func (x *GetIdentifierResponse) ProductElements() []any {
	return []any{x.identifier}
}

type GetRangeResponse struct {
	range_ string
}

func NewGetRangeResponse(range_ string) *GetRangeResponse {
	return &GetRangeResponse{range_: range_}
}
func (x *GetRangeResponse) Range() string { return x.range_ }
func (*GetRangeResponse) ProductPrefix() string { return "GetRangeResponse" }
func (x *GetRangeResponse) ProductElements() []any {
	return []any{x.range_}
}

type VerificationNotStartedParams struct {
	uri string
}

func NewVerificationNotStartedParams(uri string) *VerificationNotStartedParams {
	return &VerificationNotStartedParams{uri: uri}
}
func (x *VerificationNotStartedParams) Uri() string { return x.uri }
func (*VerificationNotStartedParams) ProductPrefix() string { return "VerificationNotStartedParams" }
func (x *VerificationNotStartedParams) ProductElements() []any {
	return []any{x.uri}
}

type SetupProjectParams struct {
	projectUri string
	otherUris []string
}

func NewSetupProjectParams(projectUri string, otherUris []string) *SetupProjectParams {
	return &SetupProjectParams{projectUri: projectUri, otherUris: otherUris}
}
func (x *SetupProjectParams) ProjectUri() string { return x.projectUri }
func (x *SetupProjectParams) OtherUris() []string { return x.otherUris }
func (*SetupProjectParams) ProductPrefix() string { return "SetupProjectParams" }
func (x *SetupProjectParams) ProductElements() []any {
	return []any{x.projectUri, x.otherUris}
}

////////////////////////////////////////////////////////////////////////////////////////////////////
//////              SETTINGS                                                                 ///////
////////////////////////////////////////////////////////////////////////////////////////////////////

type ViperServerSettings struct {
	serverJars []string // Locator to the ViperServer jars
	customArguments string // custom commandLine arguments
	backendSpecificCache bool // it set to false, cached errors are reused across backends
	disableCaching bool // disable the caching mechanism
	timeout int // After timeout ms the startup of the viperServer is expected to have failed and thus aborted
	viperServerPolicy string // Specifies whether ViperServer should be started by the IDE or whether the IDE should attach to an existing instance of ViperServer. Possible values: "attach", "create".
	viperServerAddress string // Specifies the address part of the URL that ViperServer is running on.
	viperServerPort int // Specifies the port part of the URL that ViperServer is running on. Only needed if viperServerPolicy is set to 'attach'.
	version string
}

func NewViperServerSettings(serverJars []string, customArguments string, backendSpecificCache bool, disableCaching bool, timeout int, viperServerPolicy string, viperServerAddress string, viperServerPort int, version string) *ViperServerSettings {
	return &ViperServerSettings{serverJars: serverJars, customArguments: customArguments, backendSpecificCache: backendSpecificCache, disableCaching: disableCaching, timeout: timeout, viperServerPolicy: viperServerPolicy, viperServerAddress: viperServerAddress, viperServerPort: viperServerPort, version: version}
}
func (*ViperServerSettings) Is_VersionedSettings() {}
func (x *ViperServerSettings) ServerJars() []string { return x.serverJars }
func (x *ViperServerSettings) CustomArguments() string { return x.customArguments }
func (x *ViperServerSettings) BackendSpecificCache() bool { return x.backendSpecificCache }
func (x *ViperServerSettings) DisableCaching() bool { return x.disableCaching }
func (x *ViperServerSettings) Timeout() int { return x.timeout }
func (x *ViperServerSettings) ViperServerPolicy() string { return x.viperServerPolicy }
func (x *ViperServerSettings) ViperServerAddress() string { return x.viperServerAddress }
func (x *ViperServerSettings) ViperServerPort() int { return x.viperServerPort }
func (x *ViperServerSettings) Version() string { return x.version }
func (*ViperServerSettings) ProductPrefix() string { return "ViperServerSettings" }
func (x *ViperServerSettings) ProductElements() []any {
	return []any{x.serverJars, x.customArguments, x.backendSpecificCache, x.disableCaching, x.timeout, x.viperServerPolicy, x.viperServerAddress, x.viperServerPort, x.version}
}

type Versions struct {
	viperServerSettingsVersion string
	backendSettingsVersion string
	pathSettingsVersion string
	userPreferencesVersion string
	javaSettingsVersion string
	advancedFeaturesVersion string
	defaultSettings any
	extensionVersion string
}

func NewVersions(viperServerSettingsVersion string, backendSettingsVersion string, pathSettingsVersion string, userPreferencesVersion string, javaSettingsVersion string, advancedFeaturesVersion string, defaultSettings any, extensionVersion string) *Versions {
	return &Versions{viperServerSettingsVersion: viperServerSettingsVersion, backendSettingsVersion: backendSettingsVersion, pathSettingsVersion: pathSettingsVersion, userPreferencesVersion: userPreferencesVersion, javaSettingsVersion: javaSettingsVersion, advancedFeaturesVersion: advancedFeaturesVersion, defaultSettings: defaultSettings, extensionVersion: extensionVersion}
}
func (x *Versions) ViperServerSettingsVersion() string { return x.viperServerSettingsVersion }
func (x *Versions) BackendSettingsVersion() string { return x.backendSettingsVersion }
func (x *Versions) PathSettingsVersion() string { return x.pathSettingsVersion }
func (x *Versions) UserPreferencesVersion() string { return x.userPreferencesVersion }
func (x *Versions) JavaSettingsVersion() string { return x.javaSettingsVersion }
func (x *Versions) AdvancedFeaturesVersion() string { return x.advancedFeaturesVersion }
func (x *Versions) DefaultSettings() any { return x.defaultSettings }
func (x *Versions) ExtensionVersion() string { return x.extensionVersion }
func (*Versions) ProductPrefix() string { return "Versions" }
func (x *Versions) ProductElements() []any {
	return []any{x.viperServerSettingsVersion, x.backendSettingsVersion, x.pathSettingsVersion, x.userPreferencesVersion, x.javaSettingsVersion, x.advancedFeaturesVersion, x.defaultSettings, x.extensionVersion}
}

type ViperSettings struct {
	viperServerSettings *ViperServerSettings // All viperServer related settings
	verificationBackends []*BackendProperties // Description of backends
	paths *PathSettings // Used paths
	preferences *UserPreferences // General user preferences
	javaSettings *JavaSettings // Java settings
	advancedFeatures *AdvancedFeatureSettings // Settings for AdvancedFeatures
}

func NewViperSettings(viperServerSettings *ViperServerSettings, verificationBackends []*BackendProperties, paths *PathSettings, preferences *UserPreferences, javaSettings *JavaSettings, advancedFeatures *AdvancedFeatureSettings) *ViperSettings {
	return &ViperSettings{viperServerSettings: viperServerSettings, verificationBackends: verificationBackends, paths: paths, preferences: preferences, javaSettings: javaSettings, advancedFeatures: advancedFeatures}
}
func (x *ViperSettings) ViperServerSettings() *ViperServerSettings { return x.viperServerSettings }
func (x *ViperSettings) VerificationBackends() []*BackendProperties { return x.verificationBackends }
func (x *ViperSettings) Paths() *PathSettings { return x.paths }
func (x *ViperSettings) Preferences() *UserPreferences { return x.preferences }
func (x *ViperSettings) JavaSettings() *JavaSettings { return x.javaSettings }
func (x *ViperSettings) AdvancedFeatures() *AdvancedFeatureSettings { return x.advancedFeatures }
func (*ViperSettings) ProductPrefix() string { return "ViperSettings" }
func (x *ViperSettings) ProductElements() []any {
	return []any{x.viperServerSettings, x.verificationBackends, x.paths, x.preferences, x.javaSettings, x.advancedFeatures}
}

type VersionedSettings interface {
	Is_VersionedSettings()
	Version() string
}

type PathSettings struct {
	viperToolsPath rt.Either[string, *PlatformDependentPath] // Path to the folder containing all the ViperTools
	z3Executable rt.Either[string, *PlatformDependentPath] // The path to the z3 executable
	boogieExecutable rt.Either[string, *PlatformDependentPath] // The path to the boogie executable
	version string
}

func NewPathSettings(viperToolsPath rt.Either[string, *PlatformDependentPath], z3Executable rt.Either[string, *PlatformDependentPath], boogieExecutable rt.Either[string, *PlatformDependentPath], version string) *PathSettings {
	return &PathSettings{viperToolsPath: viperToolsPath, z3Executable: z3Executable, boogieExecutable: boogieExecutable, version: version}
}
func (*PathSettings) Is_VersionedSettings() {}
func (x *PathSettings) ViperToolsPath() rt.Either[string, *PlatformDependentPath] { return x.viperToolsPath }
func (x *PathSettings) Z3Executable() rt.Either[string, *PlatformDependentPath] { return x.z3Executable }
func (x *PathSettings) BoogieExecutable() rt.Either[string, *PlatformDependentPath] { return x.boogieExecutable }
func (x *PathSettings) Version() string { return x.version }
func (*PathSettings) ProductPrefix() string { return "PathSettings" }
func (x *PathSettings) ProductElements() []any {
	return []any{x.viperToolsPath, x.z3Executable, x.boogieExecutable, x.version}
}

type UserPreferences struct {
	autoSave bool // Enable automatically saving modified viper files
	logLevel int // Verbosity of the output, all output is written to the logFile, regardless of the logLevel
	autoVerifyAfterBackendChange bool // Reverify the open viper file upon backend change.
	showProgress bool // Display the verification progress in the status bar. Only useful if the backend supports progress reporting.
	viperToolsProvider rt.Either[string, *PlatformDependentURL] // The URL for downloading the ViperTools from
	version string
}

func NewUserPreferences(autoSave bool, logLevel int, autoVerifyAfterBackendChange bool, showProgress bool, viperToolsProvider rt.Either[string, *PlatformDependentURL], version string) *UserPreferences {
	return &UserPreferences{autoSave: autoSave, logLevel: logLevel, autoVerifyAfterBackendChange: autoVerifyAfterBackendChange, showProgress: showProgress, viperToolsProvider: viperToolsProvider, version: version}
}
func (*UserPreferences) Is_VersionedSettings() {}
func (x *UserPreferences) AutoSave() bool { return x.autoSave }
func (x *UserPreferences) LogLevel() int { return x.logLevel }
func (x *UserPreferences) AutoVerifyAfterBackendChange() bool { return x.autoVerifyAfterBackendChange }
func (x *UserPreferences) ShowProgress() bool { return x.showProgress }
func (x *UserPreferences) ViperToolsProvider() rt.Either[string, *PlatformDependentURL] { return x.viperToolsProvider }
func (x *UserPreferences) Version() string { return x.version }
func (*UserPreferences) ProductPrefix() string { return "UserPreferences" }
func (x *UserPreferences) ProductElements() []any {
	return []any{x.autoSave, x.logLevel, x.autoVerifyAfterBackendChange, x.showProgress, x.viperToolsProvider, x.version}
}

// The arguments used for all java invocations
type JavaSettings struct {
	customArguments string
	version string
}

func NewJavaSettings(customArguments string, version string) *JavaSettings {
	return &JavaSettings{customArguments: customArguments, version: version}
}
func (*JavaSettings) Is_VersionedSettings() {}
func (x *JavaSettings) CustomArguments() string { return x.customArguments }
func (x *JavaSettings) Version() string { return x.version }
func (*JavaSettings) ProductPrefix() string { return "JavaSettings" }
func (x *JavaSettings) ProductElements() []any {
	return []any{x.customArguments, x.version}
}

type AdvancedFeatureSettings struct {
	enabled bool // Enable heap visualization, stepwise debugging and execution path visualization
	showSymbolicState bool // Show the symbolic values in the heap visualization. If disabled, the symbolic values are only shown in the error states.
	darkGraphs bool // To get the best visual heap representation, this setting should match with the active theme.
	simpleMode bool // Useful for verifying programs. Disable when developing the backend
	showOldState bool // Visualize also the oldHeap in the heap preview
	showPartialExecutionTree bool // Show the part of the execution tree around the current state in the state visualization
	verificationBufferSize int // Maximal buffer size for verification in KB
	compareStates bool
	version string
}

func NewAdvancedFeatureSettings(enabled bool, showSymbolicState bool, darkGraphs bool, simpleMode bool, showOldState bool, showPartialExecutionTree bool, verificationBufferSize int, compareStates bool, version string) *AdvancedFeatureSettings {
	return &AdvancedFeatureSettings{enabled: enabled, showSymbolicState: showSymbolicState, darkGraphs: darkGraphs, simpleMode: simpleMode, showOldState: showOldState, showPartialExecutionTree: showPartialExecutionTree, verificationBufferSize: verificationBufferSize, compareStates: compareStates, version: version}
}
func (*AdvancedFeatureSettings) Is_VersionedSettings() {}
func (x *AdvancedFeatureSettings) Enabled() bool { return x.enabled }
func (x *AdvancedFeatureSettings) ShowSymbolicState() bool { return x.showSymbolicState }
func (x *AdvancedFeatureSettings) DarkGraphs() bool { return x.darkGraphs }
func (x *AdvancedFeatureSettings) SimpleMode() bool { return x.simpleMode }
func (x *AdvancedFeatureSettings) ShowOldState() bool { return x.showOldState }
func (x *AdvancedFeatureSettings) ShowPartialExecutionTree() bool { return x.showPartialExecutionTree }
func (x *AdvancedFeatureSettings) VerificationBufferSize() int { return x.verificationBufferSize }
func (x *AdvancedFeatureSettings) CompareStates() bool { return x.compareStates }
func (x *AdvancedFeatureSettings) Version() string { return x.version }
func (*AdvancedFeatureSettings) ProductPrefix() string { return "AdvancedFeatureSettings" }
func (x *AdvancedFeatureSettings) ProductElements() []any {
	return []any{x.enabled, x.showSymbolicState, x.darkGraphs, x.simpleMode, x.showOldState, x.showPartialExecutionTree, x.verificationBufferSize, x.compareStates, x.version}
}
