// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/Verification.scala

package server

import (
	"fmt"
	"sync"
	"time"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
	"gobra-direct/viper/server/core"
)

type VerificationHandler struct {
	server    *ViperServerService
	logger    *logging.Logger
	waitingOn rt.Option[rt.Either[*AstJobId, *VerJobId]]
}

func NewVerificationHandler(server *ViperServerService, logger *logging.Logger) *VerificationHandler {
	return &VerificationHandler{server: server, logger: logger}
}
func (h *VerificationHandler) Server() *ViperServerService { return h.server }
func (h *VerificationHandler) Logger() *logging.Logger     { return h.logger }
func (*VerificationHandler) ProductPrefix() string         { return "VerificationHandler" }
func (h *VerificationHandler) ProductElements() []any      { return []any{h.server, h.logger} }

func (h *VerificationHandler) ClearWaitingOn() {
	h.logger.Info(fmt.Sprintf("Waiting on is: %s", rt.Str(h.waitingOn)))
	if w, ok := h.waitingOn.Unpack(); ok && w.IsLeft() {
		jid := w.LeftGet()
		h.logger.Warn(fmt.Sprintf("Discarding and stopping uncompleted AST job %s.", jid))
		h.server.StopAstConstruction(jid, rt.Some(h.logger))
	}
	h.waitingOn = rt.None[rt.Either[*AstJobId, *VerJobId]]()
}

func (h *VerificationHandler) WaitOn(ast *AstJobId) {
	h.ClearWaitingOn()
	h.waitingOn = rt.Some(rt.Left[*AstJobId, *VerJobId](ast))
}

func (h *VerificationHandler) WaitOn2(ver *VerJobId) {
	// Do not `clearWaitingOn` since it contains the AST job we do not want to cancel
	if w, ok := h.waitingOn.Unpack(); ok && w.IsLeft() {
		jid := w.LeftGet()
		h.logger.Warn(fmt.Sprintf("Discarding uncompleted AST job %s (though it will keep running), only keeping handle to verification job.", jid))
		h.server.DiscardAstJob(jid)
	}
	h.waitingOn = rt.Some(rt.Right[*AstJobId, *VerJobId](ver))
}

func (h *VerificationHandler) IsVerifying() bool {
	return h.waitingOn.Exists(func(w rt.Either[*AstJobId, *VerJobId]) bool { return w.IsRight() })
}

func (h *VerificationHandler) IsAstConstructing() bool {
	return h.waitingOn.Exists(func(w rt.Either[*AstJobId, *VerJobId]) bool { return w.IsLeft() })
}

func (h *VerificationHandler) AstHandle() rt.Option[*AstJobId] {
	if w, ok := h.waitingOn.Unpack(); ok && w.IsLeft() {
		return rt.Some(w.LeftGet())
	}
	return rt.None[*AstJobId]()
}

func (h *VerificationHandler) VerHandle() rt.Option[*VerJobId] {
	if w, ok := h.waitingOn.Unpack(); ok && w.IsRight() {
		return rt.Some(w.RightGet())
	}
	return rt.None[*VerJobId]()
}

// VerificationPhaseObjT is the object VerificationPhase, whose members are declared at package level.
type VerificationPhaseObjT struct{ _ byte }

var VerificationPhaseObj = &VerificationPhaseObjT{}

func (*VerificationPhaseObjT) ParseStart() VerificationPhase { return ParseStart }
func (*VerificationPhaseObjT) ParseEnd() VerificationPhase   { return ParseEnd }
func (*VerificationPhaseObjT) TypeckEnd() VerificationPhase  { return TypeckEnd }
func (*VerificationPhaseObjT) VerifyEnd() VerificationPhase  { return VerifyEnd }

type VerificationPhase interface {
	Is_VerificationPhase()
	Order() int
}

type ParseStartT struct{ _ byte }

var ParseStart = &ParseStartT{}

func (*ParseStartT) Is_VerificationPhase()  {}
func (*ParseStartT) Order() int             { return 0 }
func (*ParseStartT) ProductPrefix() string  { return "ParseStart" }
func (*ParseStartT) ProductElements() []any { return nil }

type ParseEndT struct{ _ byte }

var ParseEnd = &ParseEndT{}

func (*ParseEndT) Is_VerificationPhase()  {}
func (*ParseEndT) Order() int             { return 1 }
func (*ParseEndT) ProductPrefix() string  { return "ParseEnd" }
func (*ParseEndT) ProductElements() []any { return nil }

type TypeckEndT struct{ _ byte }

var TypeckEnd = &TypeckEndT{}

func (*TypeckEndT) Is_VerificationPhase()  {}
func (*TypeckEndT) Order() int             { return 2 }
func (*TypeckEndT) ProductPrefix() string  { return "TypeckEnd" }
func (*TypeckEndT) ProductElements() []any { return nil }

type VerifyEndT struct{ _ byte }

var VerifyEnd = &VerifyEndT{}

func (*VerifyEndT) Is_VerificationPhase()  {}
func (*VerifyEndT) Order() int             { return 3 }
func (*VerifyEndT) ProductPrefix() string  { return "VerifyEnd" }
func (*VerifyEndT) ProductElements() []any { return nil }

// VerificationManager is the trait VerificationManager extends ManagesLeaf. Its state lives in
// VerificationManagerMixin; its concrete members are the functions VerificationManager_<Member>.
type VerificationManager interface {
	ManagesLeaf
	Is_VerificationManager()
	verificationManagerMixin() *VerificationManagerMixin
	// Synchronized is `this.synchronized { f }`. The monitor must not be entered again by f.
	Synchronized(f func())

	StopRunningVerification() JobFuture[bool]
	Ec() VerificationExecutionContext
	LastPhase() rt.Option[VerificationPhase]
	SetLastPhase(v rt.Option[VerificationPhase])
	Handler() *VerificationHandler
	SetHandler(v *VerificationHandler)

	//other
	LastSuccess() *rt.EnumValue
	SetLastSuccess(v *rt.EnumValue)
	InternalErrorMessage() string
	SetInternalErrorMessage(v string)

	//state specific to one verification
	Is_aborting() bool
	SetIs_aborting(v bool)
	Is_verifying() bool
	SetIs_verifying(v bool)
	State() *rt.EnumValue
	SetState(v *rt.EnumValue)
	ManuallyTriggered() bool
	SetManuallyTriggered(v bool)
	NeverParsed() bool
	SetNeverParsed(v bool)

	//verification results
	Jid() int
	SetJid(v int)
	TimeMs() int64
	SetTimeMs(v int64)
	ParsingCompleted() bool
	SetParsingCompleted(v bool)
	TypeCheckingCompleted() bool
	SetTypeCheckingCompleted(v bool)

	// does not correspond to `diagnostics.size` when
	// there are errors in other files
	ErrorCount() int
	SetErrorCount(v int)
	DiagnosticCount() int
	SetDiagnosticCount(v int)

	// verification config cache when parse-only
	LastCustomArgs() rt.Option[string]
	SetLastCustomArgs(v rt.Option[string])
	LastBackendClassName() rt.Option[string]
	SetLastBackendClassName(v rt.Option[string])

	PrepareVerification(mt bool)
	Stop() UnitFuture
	// Run parsing and typechecking but no verification
	RunParseTypecheck(loader *FileContent) bool
	ReformatFile() rt.Option[string]
	// Do full parsing, type checking and verification
	StartVerification(backendClassName string, customArgs string, loader *FileContent, mt bool) JobFuture[bool]
	Props(backendClassName rt.Option[string]) ActorProps
	ProcessErrors(backendClassName rt.Option[string], errors []silver.AbstractError, errorMsgPrefix rt.Option[string])
}

// VerificationManagerMixin is the state of a VerificationManager.
//
// The original additionally owns `private val system = akka.actor.ActorSystem("delayer")`, of which only the
// scheduler is used (by `delay`). The runtime timer is that scheduler here.
type VerificationManagerMixin struct {
	monitor sync.Mutex

	lastPhase    rt.Option[VerificationPhase]
	futureAst    rt.Option[UnitFuture]
	futureCancel rt.Option[UnitFuture]
	futureVer    rt.Option[UnitFuture]
	handler      *VerificationHandler

	lastSuccess          *rt.EnumValue
	internalErrorMessage string

	is_aborting       bool
	is_verifying      bool
	state             *rt.EnumValue
	manuallyTriggered bool
	neverParsed       bool

	jid                   int
	timeMs                int64
	parsingCompleted      bool
	typeCheckingCompleted bool

	errorCount      int
	diagnosticCount int

	lastCustomArgs       rt.Option[string]
	lastBackendClassName rt.Option[string]
}

// InitVerificationManager runs the trait body. self.Coordinator() must already be available.
func (m *VerificationManagerMixin) InitVerificationManager(self VerificationManager) {
	m.handler = NewVerificationHandler(self.Coordinator().Server(), self.Coordinator().Logger())
	m.lastSuccess = VerificationSuccess.NA()
	m.state = VerificationState.Stopped()
	m.neverParsed = true
	m.jid = -1
}
func (*VerificationManagerMixin) Is_VerificationManager()                               {}
func (m *VerificationManagerMixin) verificationManagerMixin() *VerificationManagerMixin { return m }
func (m *VerificationManagerMixin) Synchronized(f func()) {
	m.monitor.Lock()
	defer m.monitor.Unlock()
	f()
}
func (m *VerificationManagerMixin) LastPhase() rt.Option[VerificationPhase]       { return m.lastPhase }
func (m *VerificationManagerMixin) SetLastPhase(v rt.Option[VerificationPhase])   { m.lastPhase = v }
func (m *VerificationManagerMixin) Handler() *VerificationHandler                 { return m.handler }
func (m *VerificationManagerMixin) SetHandler(v *VerificationHandler)             { m.handler = v }
func (m *VerificationManagerMixin) LastSuccess() *rt.EnumValue                    { return m.lastSuccess }
func (m *VerificationManagerMixin) SetLastSuccess(v *rt.EnumValue)                { m.lastSuccess = v }
func (m *VerificationManagerMixin) InternalErrorMessage() string                  { return m.internalErrorMessage }
func (m *VerificationManagerMixin) SetInternalErrorMessage(v string)              { m.internalErrorMessage = v }
func (m *VerificationManagerMixin) Is_aborting() bool                             { return m.is_aborting }
func (m *VerificationManagerMixin) SetIs_aborting(v bool)                         { m.is_aborting = v }
func (m *VerificationManagerMixin) Is_verifying() bool                            { return m.is_verifying }
func (m *VerificationManagerMixin) SetIs_verifying(v bool)                        { m.is_verifying = v }
func (m *VerificationManagerMixin) State() *rt.EnumValue                          { return m.state }
func (m *VerificationManagerMixin) SetState(v *rt.EnumValue)                      { m.state = v }
func (m *VerificationManagerMixin) ManuallyTriggered() bool                       { return m.manuallyTriggered }
func (m *VerificationManagerMixin) SetManuallyTriggered(v bool)                   { m.manuallyTriggered = v }
func (m *VerificationManagerMixin) NeverParsed() bool                             { return m.neverParsed }
func (m *VerificationManagerMixin) SetNeverParsed(v bool)                         { m.neverParsed = v }
func (m *VerificationManagerMixin) Jid() int                                      { return m.jid }
func (m *VerificationManagerMixin) SetJid(v int)                                  { m.jid = v }
func (m *VerificationManagerMixin) TimeMs() int64                                 { return m.timeMs }
func (m *VerificationManagerMixin) SetTimeMs(v int64)                             { m.timeMs = v }
func (m *VerificationManagerMixin) ParsingCompleted() bool                        { return m.parsingCompleted }
func (m *VerificationManagerMixin) SetParsingCompleted(v bool)                    { m.parsingCompleted = v }
func (m *VerificationManagerMixin) TypeCheckingCompleted() bool                   { return m.typeCheckingCompleted }
func (m *VerificationManagerMixin) SetTypeCheckingCompleted(v bool)               { m.typeCheckingCompleted = v }
func (m *VerificationManagerMixin) ErrorCount() int                               { return m.errorCount }
func (m *VerificationManagerMixin) SetErrorCount(v int)                           { m.errorCount = v }
func (m *VerificationManagerMixin) DiagnosticCount() int                          { return m.diagnosticCount }
func (m *VerificationManagerMixin) SetDiagnosticCount(v int)                      { m.diagnosticCount = v }
func (m *VerificationManagerMixin) LastCustomArgs() rt.Option[string]             { return m.lastCustomArgs }
func (m *VerificationManagerMixin) SetLastCustomArgs(v rt.Option[string])         { m.lastCustomArgs = v }
func (m *VerificationManagerMixin) LastBackendClassName() rt.Option[string]       { return m.lastBackendClassName }
func (m *VerificationManagerMixin) SetLastBackendClassName(v rt.Option[string])   { m.lastBackendClassName = v }

func VerificationManager_StopRunningVerification(self VerificationManager) JobFuture[bool] {
	stopped := lspFutureMap(lspUnitValues{self.Stop()}, func(struct{}) bool {
		self.Coordinator().Logger().Trace(fmt.Sprintf("stopVerification has completed for %s", self.File_uri()))
		uri := self.File_uri()
		params := NewStateChangeParams(VerificationState.Ready().Id(), -1, VerificationSuccess.NA().Id(), 0, -1, nil, nil, -1, 0, &uri, nil, nil)
		self.Coordinator().SendStateChangeNotification(params, rt.Some(self))
		return true
	}, self.Ec())
	return lspFutureRecover(stopped, func(error) bool { return false }, self.Ec())
}

func (m *VerificationManagerMixin) anyFutureRunning() bool {
	notCompleted := func(f UnitFuture) bool {
		select {
		case <-f.Done():
			return false
		default:
			return true
		}
	}
	return m.futureAst.Exists(notCompleted) ||
		m.futureCancel.Exists(notCompleted) ||
		m.futureVer.Exists(notCompleted)
}

func VerificationManager_GetInFuture(self VerificationManager, f func() any) JobFuture[any] {
	if self.NeverParsed() {
		self.RunParseTypecheck(self.Content())
	}
	// Delay the future since `futureAst` returns a future from `watchCompletion` which states:
	// "Note that this only means the elements have been passed downstream, not that downstream has successfully processed them."
	var future JobFuture[struct{}]
	if futureAst, ok := self.verificationManagerMixin().futureAst.Unpack(); ok {
		// `andThen` only starts the delay: it completes with the original result and does not await the delayed future.
		p := core.NewPromise[struct{}]()
		core.FutureOnComplete[struct{}](self.Ec().Execute, lspUnitValues{futureAst}, func(v struct{}, err error) {
			VerificationManager_Delay(self, 10, func() any { return err })
			p.TryComplete(v, err)
		})
		future = p
	} else {
		future = lspFutureSuccessful(struct{}{})
	}
	return lspFutureMap(future, func(struct{}) any {
		var result any
		self.Synchronized(func() { result = f() })
		return result
	}, self.Ec())
}

func VerificationManager_Delay[T any](self VerificationManager, ms int, block func() T) JobFuture[T] {
	p := core.NewPromise[T]()
	time.AfterFunc(time.Duration(ms)*time.Millisecond, func() {
		self.Ec().Execute(func() {
			v, err := rt.Try(block)
			p.TryComplete(v, err)
		})
	})
	return p
}

func VerificationManager_PrepareVerification(self VerificationManager, mt bool) {
	self.SetManuallyTriggered(mt)

	self.SetIs_verifying(true)
	self.SetIs_aborting(false)
	self.SetState(VerificationState.Stopped())
	self.SetNeverParsed(false)
	self.SetTimeMs(0)
	self.SetParsingCompleted(true)
	self.SetTypeCheckingCompleted(true)
	self.SetInternalErrorMessage("")
}

func VerificationManager_Stop(self VerificationManager) UnitFuture {
	coordinator := self.Coordinator()
	coordinator.Logger().Trace(fmt.Sprintf("stop verification of %s", self.File_uri()))
	verJob, ok := self.Handler().VerHandle().Unpack()
	if !ok {
		coordinator.Logger().Trace(fmt.Sprintf("verification of %s did not have to be stopped because there is no ongoing verification", self.File_uri()))
		return unitFutureSuccessful()
	}
	coordinator.Logger().Info("Aborting running verification.")
	self.SetIs_aborting(true)
	stopped := core.NewPromise[struct{}]()
	core.FutureOnComplete(self.Ec().Execute, coordinator.Server().StopVerification(verJob, rt.Some(coordinator.LocalLogger())), func(_ bool, err error) {
		if err == nil {
			self.SetIs_verifying(false)
			self.SetLastSuccess(VerificationSuccess.Aborted())
		} else {
			coordinator.Logger().Debug(fmt.Sprintf("Error aborting verification of %s: %s", self.Filename(), rt.Str(err)))
		}
		stopped.TryComplete(struct{}{}, err)
	})
	var stop UnitFuture = lspUnitResult{stopped}
	self.verificationManagerMixin().futureCancel = rt.Some(stop)
	self.Handler().ClearWaitingOn()
	return stop
}

// VerificationManager_RunParseTypecheck runs parsing and typechecking but no verification
func VerificationManager_RunParseTypecheck(self VerificationManager, loader *FileContent) bool {
	logger := self.Coordinator().Logger()
	logger.Info(fmt.Sprintf("construct AST for %s", self.Filename()))
	if self.verificationManagerMixin().anyFutureRunning() {
		logger.Debug("Already running parse/typecheck or verification")
		return false
	}
	backend := ViperBackendConfigObj.Apply2(
		self.LastBackendClassName().GetOrElse(func() string { return "silicon" }),
		self.LastCustomArgs().GetOrElse(func() string { return "" }))
	// Execute all handles
	return verificationManagerStartConstructAst(self, backend, loader, false).IsDefined()
}

func VerificationManager_ReformatFile(self VerificationManager) rt.Option[string] {
	coordinator := self.Coordinator()
	coordinator.Logger().Info(fmt.Sprintf("reformatting the file %s", self.Filename()))
	return coordinator.Server().ReformatFile(self.Path().String(), rt.Some(coordinator.LocalLogger()))
}

// VerificationManager_StartVerification does full parsing, type checking and verification
func VerificationManager_StartVerification(self VerificationManager, backendClassName string, customArgs string, loader *FileContent, mt bool) JobFuture[bool] {
	coordinator := self.Coordinator()
	m := self.verificationManagerMixin()
	self.SetLastBackendClassName(rt.Some(backendClassName))
	self.SetLastCustomArgs(rt.Some(customArgs))
	backend := ViperBackendConfigObj.Apply2(backendClassName, customArgs)

	coordinator.Logger().Info(fmt.Sprintf("verify %s (%s %s)", self.Filename(), backendClassName, customArgs))
	if self.Handler().IsVerifying() {
		self.Stop()
	}
	cancelled := m.futureCancel.GetOrElse(unitFutureSuccessful)
	return lspFutureMap(lspUnitValues{cancelled}, func(struct{}) bool {
		self.SetLastPhase(rt.None[VerificationPhase]())

		astJob, running := self.Handler().AstHandle().Unpack()
		if running {
			// If an AST job is already running (due file edit or LSP features), reuse it instead of cancelling and rebuilding.
			coordinator.Logger().Info(fmt.Sprintf("Reusing existing AST job %d for verification", astJob.Id()))
			self.SetManuallyTriggered(mt)
		} else {
			// Otherwise, start a new AST job for verification.
			self.Handler().ClearWaitingOn()
			ast, started := verificationManagerStartConstructAst(self, backend, loader, mt).Unpack()
			if !started {
				// case None => return Future.successful(false). This non-local return leaves the callback as an exception
				// after startVerification has returned, so its value is lost and the resulting future never completes.
				panic(newLspNonLocalReturnControl())
			}
			astJob = ast
		}

		verJob := coordinator.Server().VerifyAst(astJob, rt.Str(self.File()), backend, rt.Some(coordinator.LocalLogger()))
		if verJob.Id() >= 0 {
			// Execute all handles
			self.ResetContainers(false)
			self.ResetDiagnostics(false)
			self.SetErrorCount(0)
			self.SetDiagnosticCount(0)
			self.Handler().WaitOn2(verJob)
			receiver := self.Props(rt.Some(backendClassName))
			m.futureVer = coordinator.Server().StartStreamingVer(verJob, receiver, rt.Some(coordinator.LocalLogger()))
			return true
		}
		// Ver pool full — free the orphaned AST slot
		coordinator.Server().DiscardAstJob(astJob)
		return false
	}, self.Ec())
}

func verificationManagerStartConstructAst(self VerificationManager, backend ViperBackendConfig, loader *FileContent, mt bool) rt.Option[*AstJobId] {
	coordinator := self.Coordinator()
	coordinator.Logger().Debug("startConstructAst")
	self.PrepareVerification(mt)

	filename := self.Filename()
	params := NewStateChangeParams(VerificationState.ConstructingAst().Id(), -1, VerificationSuccess.NA().Id(), -1, -1, &filename, nil, -1, -1, nil, nil, nil)
	coordinator.SendStateChangeNotification(params, rt.Some(self))

	astJob := coordinator.Server().ConstructAst(self.Path().String(), backend, rt.Some(coordinator.LocalLogger()), rt.Some[silver.FileLoader](loader))
	if astJob.Id() >= 0 {
		self.ResetDiagnostics(true)
		// Execute all handles
		newFut := coordinator.Server().StartStreamingAst(astJob, self.Props(rt.None[string]()), rt.Some(coordinator.LocalLogger()))
		self.verificationManagerMixin().futureAst = newFut
		self.Handler().WaitOn(astJob)
		return rt.Some(astJob)
	}
	return rt.None[*AstJobId]()
}

// VerificationManager_ProcessErrors has the upstream default errorMsgPrefix = None.
func VerificationManager_ProcessErrors(self VerificationManager, backendClassName rt.Option[string], errors []silver.AbstractError, errorMsgPrefix rt.Option[string]) {
	logger := self.Coordinator().Logger()
	errMsgPrefixWithWhitespace := errorMsgPrefix.Map(func(s string) string { return s + " " }).GetOrElse(func() string { return "" })
	files := rt.NewMutSet[string]()

	diags := rt.Map1(errors, func(err silver.AbstractError) rt.Tuple2[VerificationPhase, *Diagnostic] {
		logger.Info(fmt.Sprintf("Handling error %s", rt.Str(err)))
		errorType := ""
		var phase VerificationPhase = ParseEnd
		severity := lsp4j.DiagnosticSeverity_Error
		// The original also checks `err.fullId != null`; a Go string is never null.
		switch err.FullId() {
		case "typechecker.error":
			self.SetTypeCheckingCompleted(false)
			errorType = "Typechecker error"
		case "parser.error":
			self.SetParsingCompleted(false)
			self.SetTypeCheckingCompleted(false)
			errorType = "Parser error"
		case "typechecker.warning":
			severity = lsp4j.DiagnosticSeverity_Warning
			errorType = "Typechecker warning"
		case "parser.warning":
			severity = lsp4j.DiagnosticSeverity_Warning
			errorType = "Parser warning"
		case "verifier.warning":
			severity = lsp4j.DiagnosticSeverity_Warning
			errorType = "Verification warning"
		default:
			phase = VerifyEnd
			errorType = "Verification error"
		}

		var range_ *LSPRange
		var rp *RangePosition
		switch pos := err.Pos().(type) {
		case silver.AbstractSourcePosition:
			range_ = Common.ToRange(pos)
			rp = NewRangePosition(pos.File(), pos.Start(), pos.End().GetOrElse(pos.Start))
		case silver.HasLineColumn:
			start := Common.ToPosition(pos)
			range_ = &LSPRange{Start: start, End: start}
			rp = NewRangePosition(self.Path(), pos, pos)
		default:
			start := Common.ToPosition(pos)
			range_ = &LSPRange{Start: start, End: start}
			rp = NewRangePosition(self.Path(), silver.NewLineColumnPosition(1, 1), silver.NewLineColumnPosition(1, 1))
		}
		files.Add(commonPathToUri(rp.File()))

		errFullId := fmt.Sprintf("[%s] ", err.FullId())
		backendString := ""
		if backendClassName.IsDefined() {
			backendString = fmt.Sprintf(" [%s]", backendClassName.Get())
		}
		logger.Debug(fmt.Sprintf("%s:%s %s", errorType, backendString, errFullId) +
			fmt.Sprintf("%d:%d %s%ss", range_.Start.Line+1, range_.Start.Character+1, errMsgPrefixWithWhitespace, err.ReadableMessage()))

		cachFlag := ""
		if err.Cached() {
			cachFlag = " (cached)"
		}
		message := errMsgPrefixWithWhitespace + err.ReadableMessage() + cachFlag
		return rt.T2(phase, NewDiagnostic(backendClassName, rp, message, severity, err.Cached(), errorMsgPrefix))
	})
	self.SetDiagnosticCount(self.DiagnosticCount() + len(errors))
	self.SetErrorCount(self.ErrorCount() + rt.Count(diags, func(d rt.Tuple2[VerificationPhase, *Diagnostic]) bool {
		return d.F2.Severity() == lsp4j.DiagnosticSeverity_Error
	}))
	rt.GroupBy(diags, func(d rt.Tuple2[VerificationPhase, *Diagnostic]) VerificationPhase { return d.F1 }).
		Foreach(func(phase VerificationPhase, diags []rt.Tuple2[VerificationPhase, *Diagnostic]) {
			self.AddDiagnostic(phase.Order() <= TypeckEnd.Order(), rt.Map1(diags, func(d rt.Tuple2[VerificationPhase, *Diagnostic]) *Diagnostic { return d.F2 }))
		})
}
