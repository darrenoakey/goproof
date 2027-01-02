// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/RelayActor.scala

package server

import (
	"fmt"

	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
	"gobra-direct/viper/server/core"
)

type MessageHandler interface {
	ProjectManager
	VerificationManager
	QuantifierCodeLens
	QuantifierInlayHints
	File_SignatureHelp_SignatureHelp
	Is_MessageHandler()
	Progress() *ProgressCoordinator
	SetProgress(v *ProgressCoordinator)
	CompletionHandler(code int)
}

// MessageHandlerBase is the state and the concrete members of MessageHandler. ProjectManager is the main chain, the
// other traits are mixins whose members are delegated to below.
type MessageHandlerBase struct {
	ProjectManagerBase
	VerificationManagerMixin
	QuantifierCodeLensMixin
	File_SignatureHelp_SignatureHelpMixin
	progress *ProgressCoordinator
}

// InitMessageHandler runs the bodies of the mixed-in traits in linearisation order. Root() and Ec() of self must
// already be available.
func (b *MessageHandlerBase) InitMessageHandler(self MessageHandler) {
	b.InitProjectManager(self)
	b.InitVerificationManager(self)
	b.InitQuantifierCodeLens(self)
	b.progress = nil
}
func (b *MessageHandlerBase) self() MessageHandler               { return b.Self().(MessageHandler) }
func (*MessageHandlerBase) Is_MessageHandler()                   {}
func (*MessageHandlerBase) Is_QuantifierInlayHints()             {}
func (b *MessageHandlerBase) Progress() *ProgressCoordinator     { return b.progress }
func (b *MessageHandlerBase) SetProgress(v *ProgressCoordinator) { b.progress = v }

// VerificationManager
func (b *MessageHandlerBase) StopRunningVerification() JobFuture[bool] {
	return VerificationManager_StopRunningVerification(b.self())
}
func (b *MessageHandlerBase) GetInFuture(f func() any) JobFuture[any] {
	return VerificationManager_GetInFuture(b.self(), f)
}
func (b *MessageHandlerBase) PrepareVerification(mt bool) {
	VerificationManager_PrepareVerification(b.self(), mt)
}
func (b *MessageHandlerBase) Stop() UnitFuture { return VerificationManager_Stop(b.self()) }
func (b *MessageHandlerBase) RunParseTypecheck(loader *FileContent) bool {
	return VerificationManager_RunParseTypecheck(b.self(), loader)
}
func (b *MessageHandlerBase) ReformatFile() rt.Option[string] {
	return VerificationManager_ReformatFile(b.self())
}
func (b *MessageHandlerBase) StartVerification(backendClassName string, customArgs string, loader *FileContent, mt bool) JobFuture[bool] {
	return VerificationManager_StartVerification(b.self(), backendClassName, customArgs, loader, mt)
}
func (b *MessageHandlerBase) ProcessErrors(backendClassName rt.Option[string], errors []silver.AbstractError, errorMsgPrefix rt.Option[string]) {
	VerificationManager_ProcessErrors(b.self(), backendClassName, errors, errorMsgPrefix)
}

// QuantifierCodeLens
func (b *MessageHandlerBase) QuantToPos(quantifier string) rt.Option[*RangePosition] {
	return QuantifierCodeLens_QuantToPos(b.self(), quantifier)
}
func (b *MessageHandlerBase) HandleQuantifierInstantiations(quantifier string, instantiations int, maxGen int, maxCost int) {
	QuantifierCodeLens_HandleQuantifierInstantiations(b.self(), quantifier, instantiations, maxGen, maxCost)
}
func (b *MessageHandlerBase) SetQIsInFile(m *LeafManager, pos *RangePosition, instantiations int, maxGen int, maxCost int) {
	QuantifierCodeLens_SetQIsInFile(b.self(), m, pos, instantiations, maxGen, maxCost)
}

// QuantifierInlayHints
func (b *MessageHandlerBase) HandleQuantifierChosenTriggers(quantifier silver.QuantifiedExp, triggers []*silver.Trigger, oldTriggers []*silver.Trigger) {
	QuantifierInlayHints_HandleQuantifierChosenTriggers(b.self(), quantifier, triggers, oldTriggers)
}

// SignatureHelp
func (b *MessageHandlerBase) GetSignatureHelp(uri string, pos *LSPPosition, isRetrigger bool) rt.Option[*lsp4j.SignatureHelp] {
	return File_SignatureHelp_SignatureHelp_GetSignatureHelp(b.self(), uri, pos, isRetrigger)
}

func (b *MessageHandlerBase) Props(backendClassName rt.Option[string]) ActorProps {
	return RelayActorObj.Props(b.self(), backendClassName)
}

func (b *MessageHandlerBase) determineSuccess(code int) *rt.EnumValue {
	self := b.self()
	if code != 0 {
		return VerificationSuccess.Error()
	} else if !self.ParsingCompleted() {
		return VerificationSuccess.ParsingFailed()
	} else if !self.TypeCheckingCompleted() {
		return VerificationSuccess.TypecheckingFailed()
	} else if self.Is_aborting() {
		return VerificationSuccess.Aborted()
	} else if self.ErrorCount() != 0 {
		return VerificationSuccess.VerificationFailed()
	} else {
		return VerificationSuccess.Success()
	}
}

func (b *MessageHandlerBase) CompletionHandler(code int) {
	self := b.self()
	coordinator := self.Coordinator()
	rt.TryCatch(func() struct{} {
		coordinator.Logger().Debug(fmt.Sprintf("completionHandler is called with code %d", code))

		var params *StateChangeParams
		success := VerificationSuccess.NA()
		mt := 0.0
		if self.ManuallyTriggered() {
			mt = 1
		}
		filename, uri, noError := self.Filename(), self.File_uri(), ""

		isVerifyingStage := true

		// do we need to start a followUp Stage?
		if isVerifyingStage {
			// inform client about postProcessing
			success = b.determineSuccess(code)
			params = NewStateChangeParams(VerificationState.PostProcessing().Id(), -1, VerificationSuccess.NA().Id(), -1, -1, &filename, nil, -1, -1, nil, nil, nil)
			coordinator.SendStateChangeNotification(params, rt.Some[VerificationManager](self))

			// notify client about outcome of verification
			params = NewStateChangeParams(VerificationState.Ready().Id(), -1, success.Id(), 1, mt,
				&filename, nil, float64(self.TimeMs())/1000, -1, &uri, nil, &noError)
			coordinator.SendStateChangeNotification(params, rt.Some[VerificationManager](self))

			if code != 0 && code != 1 && code != 899 {
				coordinator.Logger().Debug(fmt.Sprintf("Verification Backend Terminated Abnormally: with code %d", code))
			}
		} else {
			if self.Is_aborting() {
				success = VerificationSuccess.Aborted()
			} else {
				success = VerificationSuccess.Success()
			}
			params = NewStateChangeParams(VerificationState.Ready().Id(), -1, success.Id(), 0, mt,
				&filename, nil, float64(self.TimeMs())/1000, -1, &uri, nil, &noError)
			coordinator.SendStateChangeNotification(params, rt.Some[VerificationManager](self))
		}

		// reset for next verification
		self.SetLastSuccess(success)
		if success == VerificationSuccess.VerificationFailed() || success == VerificationSuccess.Success() {
			self.SetLastPhase(rt.Some[VerificationPhase](VerifyEnd))
		}
		self.SetTimeMs(0)
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		coordinator.Client().Foreach(func(c IdeLanguageClient) {
			c.NotifyVerificationNotStarted(NewVerificationNotStartedParams(self.File_uri()))
		})
		coordinator.Logger().Debug(fmt.Sprintf("Error handling verification completion: %s", rt.Str(e)))
		return struct{}{}, true
	}, nil)
}

type RelayActorObjT struct{ _ byte }

var RelayActorObj = &RelayActorObjT{}

func (*RelayActorObjT) Props(task MessageHandler, backendClassName rt.Option[string]) ActorProps {
	return ActorProps{Create: func() Actor { return NewRelayActor(task, backendClassName) }}
}

type GetReportedErrors struct{ _ byte }

func NewGetReportedErrors() *GetReportedErrors      { return &GetReportedErrors{} }
func (*GetReportedErrors) ProductPrefix() string    { return "GetReportedErrors" }
func (*GetReportedErrors) ProductElements() []any   { return nil }

type RelayActor struct {
	task             MessageHandler
	backendClassName rt.Option[string]
	coordinator      *ClientCoordinator
	/**
	 * errors together with the offending node's position (only for errors that have an offending node (i.e. implement
	 * `ErrorMessage`). Storing the position along with the error fixes the issue that two errors with offending nodes
	 * at different position just get dropped.
	 */
	reportedErrors rt.Set[rt.Tuple2[silver.AbstractError, rt.Option[silver.Position]]]
}

func NewRelayActor(task MessageHandler, backendClassName rt.Option[string]) *RelayActor {
	return &RelayActor{
		task:             task,
		backendClassName: backendClassName,
		coordinator:      task.Coordinator(),
		reportedErrors:   rt.EmptySet[rt.Tuple2[silver.AbstractError, rt.Option[silver.Position]]](),
	}
}
func (a *RelayActor) Coordinator() *ClientCoordinator { return a.coordinator }
func (a *RelayActor) ReportedErrors() rt.Set[rt.Tuple2[silver.AbstractError, rt.Option[silver.Position]]] {
	return a.reportedErrors
}
func (a *RelayActor) SetReportedErrors(v rt.Set[rt.Tuple2[silver.AbstractError, rt.Option[silver.Position]]]) {
	a.reportedErrors = v
}

// relayActorReportedKey is the element of `reportedErrors` which stands for err.
func relayActorReportedKey(err silver.AbstractError) rt.Tuple2[silver.AbstractError, rt.Option[silver.Position]] {
	if message, ok := err.(silver.ErrorMessage); ok {
		return rt.T2(err, rt.Some(message.OffendingNode().Pos()))
	}
	return rt.T2(err, rt.None[silver.Position]())
}

/** helper function to add an error to `reportedErrors` */
func (a *RelayActor) markErrorAsReported(err silver.AbstractError) {
	a.reportedErrors = a.reportedErrors.Plus(relayActorReportedKey(err))
}

/** helper function to add errors to `reportedErrors` */
func (a *RelayActor) markErrorsAsReported(errs []silver.AbstractError) {
	rt.Foreach(errs, a.markErrorAsReported)
}

/** helper function to check whether an error is contained in `reportedErrors` */
func (a *RelayActor) hasAlreadyBeenReported(err silver.AbstractError) bool {
	return a.reportedErrors.Contains(relayActorReportedKey(err))
}

func (a *RelayActor) Receive(ctx ActorContext, msg any) bool {
	task, coordinator, backendClassName := a.task, a.coordinator, a.backendClassName
	logger := coordinator.Logger()
	// prefix is s"[receive@${task.filename}/${backendClassName.isDefined}] "
	prefix := fmt.Sprintf("[receive@%s/%t] ", task.Filename(), backendClassName.IsDefined())
	noPrefix := rt.None[string]()

	if task.Is_aborting() {
		logger.Debug(prefix + fmt.Sprintf("ignoring message because we are aborting: %s", rt.Str(msg)))
		return true
	}

	switch m := msg.(type) {
	case *silver.PProgramReport:
		typeckSuccess, pProgram := m.SemanticAnalysisSuccess(), m.PProgram()
		// New project
		logger.Debug(prefix + fmt.Sprintf("got new pProgram for %s", task.Filename()))
		files := rt.SetFromSeq(rt.Map1(
			rt.FlatMap(pProgram.Imports(), func(i *silver.PImport) []*rt.Path { return i.Resolved().ToSeq() }),
			commonPathToUri))
		task.SetupProject(files)
		parseSuccess := len(pProgram.Errors()) == 0
		var phase VerificationPhase
		if typeckSuccess {
			phase = TypeckEnd
		} else if parseSuccess {
			phase = ParseEnd
		} else {
			phase = ParseStart
		}
		if typeckSuccess || task.LastPhase().Forall(func(p VerificationPhase) bool { return p.Order() <= phase.Order() }) {
			task.ResetContainers(true)
			task.SetLastPhase(rt.Some(phase))

			beginnerMode := coordinator.Server().Config().BeginnerMode().Apply()
			task.AddCodeLens(true, HasCodeLensObj.Apply(pProgram))
			task.AddDocumentSymbol(true, HasDocumentSymbolObj.Apply(pProgram))
			task.AddHoverHint(true, HasHoverHintsObj.Apply(pProgram))
			task.AddGotoDefinition(true, HasGotoDefinitionsObj.Apply(pProgram))
			task.AddFindReferences(true, HasReferenceTosObj.Apply(pProgram))
			task.AddFoldingRange(true, HasFoldingRangesObj.Apply(pProgram))
			task.AddInlayHint(true, HasInlayHintsObj.Apply(pProgram, beginnerMode))
			task.AddSemanticHighlight(true, HasSemanticHighlightsObj.Apply(pProgram))
			task.AddSignatureHelp(true, HasSignatureHelpsObj.Apply(pProgram))
			task.AddSuggestionScopeRange(true, HasSuggestionScopeRangesObj.Apply(pProgram))
			task.AddCompletionProposal(true, HasCompletionProposalsObj.Apply(pProgram))
		}
	case *silver.StatisticsReport:
		logger.Debug(prefix + "StatisticsReport")
		task.SetProgress(NewProgressCoordinator(coordinator, m.NOfPredicates(), m.NOfFunctions(), m.NOfMethods()))
		a.sendVerificationRunning(0)
	case *silver.AstConstructionFailureMessage:
		res := m.Result()
		logger.Debug(prefix + "AstConstructionFailureMessage")
		a.markErrorsAsReported(res.Errors())
		task.ProcessErrors(backendClassName, res.Errors(), rt.Some("Constructing the AST has failed:"))
	case *silver.ExceptionReport:
		e := m.E()
		// getStackTrace() is an array, whose toString is its class name and identity hash.
		stackTrace := fmt.Sprintf("[Ljava.lang.StackTraceElement;@%x", uint32(rt.Hash(rt.StackTraceOf(e))))
		logger.Debug(prefix + fmt.Sprintf("ExceptionReport (%s, %s)", rt.Str(e), stackTrace))
		task.ProcessErrors(backendClassName, []silver.AbstractError{silver.NewAbortedExceptionally(e)}, noPrefix)
	case *silver.InvalidArgumentsReport:
		errors := m.Errors()
		logger.Debug(prefix + "InvalidArgumentsReport")
		a.markErrorsAsReported(errors)
		task.ProcessErrors(backendClassName, errors, rt.Some(fmt.Sprintf("Invalid arguments have been passed to the backend %s:", rt.Str(backendClassName))))
	case *silver.EntitySuccessMessage:
		logger.Debug(prefix + "EntitySuccessMessage")
		if task.Progress() == nil {
			logger.Debug("The backend must send a VerificationStart message before the ...Verified message.")
		} else {
			name := m.Concerning().Name()
			output := NewBackendOutput(BackendOutputType.FunctionVerified(), &name, nil, -1, -1, -1, -1, nil, nil, nil)
			task.Progress().UpdateProgress(output)
			progressPercentage := task.Progress().ToPercent()
			a.sendVerificationRunning(progressPercentage)
		}
	case *silver.EntityFailureMessage:
		res := m.Result().(*silver.Failure)
		logger.Debug(prefix + "EntityFailureMessage")
		a.markErrorsAsReported(res.Errors())
		task.ProcessErrors(backendClassName, res.Errors(), noPrefix)
	case *silver.OverallSuccessMessage:
		logger.Debug(prefix + "OverallSuccessMessage")
		task.SetState(VerificationState.VerificationReporting())
		task.SetTimeMs(m.VerificationTime())
		// the completion handler is not yet invoked (but as part of Status.Success)
	case *silver.OverallFailureMessage:
		failure := m.Result().(*silver.Failure)
		logger.Debug(prefix + "OverallFailureMessage")
		task.SetState(VerificationState.VerificationReporting())
		task.SetTimeMs(m.VerificationTime())
		// we filter `failure.errors` such that only new errors are reported
		// this is important since Silicon provides errors as part of EntityFailureMessages and the OverallFailureMessage
		// where else Carbon does not produce EntityFailureMessages (except for cached members in which case
		// ViperServer produces EntitySuccessMessage and EntityFailureMessages)
		newErrors := rt.FilterNot(failure.Errors(), a.hasAlreadyBeenReported)
		a.markErrorsAsReported(newErrors)
		task.ProcessErrors(backendClassName, newErrors, noPrefix)
	case *silver.WarningsDuringParsing:
		warnings := rt.Up[silver.AbstractError](m.Warnings())
		a.markErrorsAsReported(warnings)
		task.ProcessErrors(backendClassName, warnings, noPrefix)
	case *silver.WarningsDuringTypechecking:
		warnings := rt.Up[silver.AbstractError](m.Warnings())
		a.markErrorsAsReported(warnings)
		task.ProcessErrors(backendClassName, warnings, noPrefix)
	case *silver.WarningsDuringVerification:
		warnings := rt.Up[silver.AbstractError](m.Warnings())
		a.markErrorsAsReported(warnings)
		task.ProcessErrors(backendClassName, warnings, noPrefix)
	// the completion handler is not yet invoked (but as part of Status.Success)
	case *silver.QuantifierChosenTriggersMessage:
		logger.Trace(prefix + "QuantifierChosenTriggersMessage")
		task.HandleQuantifierChosenTriggers(m.Quantifier(), m.Triggers(), m.OldTriggers())
	case *silver.QuantifierInstantiationsMessage:
		logger.Trace(prefix + "QuantifierInstantiationsMessage")
		task.HandleQuantifierInstantiations(m.Quantifier(), m.Instantiations(), m.MaxGen(), m.MaxCost())
	case silver.Message:
		logger.Debug(prefix + "Message")
		coordinator.Client().Foreach(func(c IdeLanguageClient) {
			c.NotifyUnhandledViperServerMessage(NewUnhandledViperServerMessageTypeParams(m.Name(), m.String(), LogLevel.Info().Id()))
		})
	case *StatusSuccessT:
		logger.Debug(prefix + "Status.Success")
		// Success is sent when the stream is completed
		if backendClassName.IsDefined() {
			task.CompletionHandler(0)
		}
		ctx.Self().Tell(core.PoisonPill)
	case *StatusFailure:
		logger.Info(prefix + fmt.Sprintf("Streaming messages has failed in RelayActor with cause %s", rt.Str(m.Cause())))
		if backendClassName.IsDefined() {
			task.CompletionHandler(-1) // no success
		}
		ctx.Self().Tell(core.PoisonPill)
	case *GetReportedErrors:
		ctx.Sender().Tell(rt.Map1(a.reportedErrors.ToSeq(), func(e rt.Tuple2[silver.AbstractError, rt.Option[silver.Position]]) silver.AbstractError {
			return e.F1
		}))
	case error:
		logger.Debug(prefix + fmt.Sprintf("RelayActor received throwable: %s", rt.Str(m)))
	default:
		return false
	}
	return true
}

// sendVerificationRunning sends StateChangeParams(VerificationRunning.id, progress = progress, filename = task.filename).
func (a *RelayActor) sendVerificationRunning(progress float64) {
	filename := a.task.Filename()
	params := NewStateChangeParams(VerificationState.VerificationRunning().Id(), progress, VerificationSuccess.NA().Id(), -1, -1, &filename, nil, -1, -1, nil, nil, nil)
	a.coordinator.SendStateChangeNotification(params, rt.Some[VerificationManager](a.task))
}
