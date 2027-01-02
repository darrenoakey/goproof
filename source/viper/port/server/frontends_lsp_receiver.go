// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/Receiver.scala

package server

import (
	"fmt"
	"math"
	"time"

	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

// CompletableFuture[T] is JobFuture[T] (UnitFuture for Unit), so `.asJava.toCompletableFuture` is the identity.

type StandardReceiver interface {
	Is_StandardReceiver()
	Coordinator() *ClientCoordinator

	Executor() VerificationExecutionContext
}

type LanguageReceiver interface {
	StandardReceiver
	lsp4j.LanguageServer
	Is_LanguageReceiver()
}

// LanguageReceiverBase holds the concrete members of LanguageReceiver.
type LanguageReceiverBase struct {
	rt.SelfHolder
	lsp4j.LanguageServerBase
}

func (b *LanguageReceiverBase) InitLanguageReceiver(self LanguageReceiver) { b.InitSelf(self) }
func (*LanguageReceiverBase) Is_StandardReceiver()                         {}
func (*LanguageReceiverBase) Is_LanguageReceiver()                         {}

func (b *LanguageReceiverBase) coordinator_() *ClientCoordinator {
	return b.Self().(LanguageReceiver).Coordinator()
}

func (b *LanguageReceiverBase) Initialize(params *lsp4j.InitializeParams) JobFuture[*lsp4j.InitializeResult] {
	b.coordinator_().Logger().Debug(fmt.Sprintf("[Req: initialize] %s", params.String()))
	capabilities := lsp4j.NewServerCapabilities()
	capabilities.SetTextDocumentSync(lsp4j.TextDocumentSyncKind.Incremental)
	// Features https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/#languageFeatures
	// Go to Declaration:       [N/A]
	// Go to Definition:
	capabilities.SetDefinitionProvider(true)
	// Go to Type Definition:   [N/A]
	// Go to Implementation:    [N/A]
	// Find References:
	capabilities.SetReferencesProvider(true)
	// Prepare Call Hierarchy:  [N/A]
	// Incoming Calls:        [N/A]
	// Outgoing Calls:        [N/A]
	// Prepare Type Hierarchy:  [N/A]
	// Super Types:           [N/A]
	// Sub Types:             [N/A]
	// Document Highlight:
	capabilities.SetDocumentHighlightProvider(true)
	// Document Link (disabled Resolve):
	capabilities.SetDocumentLinkProvider(lsp4j.NewDocumentLinkOptions(false))
	// Hover:
	capabilities.SetHoverProvider(true)
	// Code Lens (disabled Resolve):
	capabilities.SetCodeLensProvider(lsp4j.NewCodeLensOptions(false))
	// Folding Range:
	capabilities.SetFoldingRangeProvider(true)
	// Selection Range:         [N/A]
	// could try extracting from document symbols,
	// but this req doesn't seem to ever be sent
	// Document Symbols:
	capabilities.SetDocumentSymbolProvider(true)
	// Semantic Tokens:
	legend := lsp4j.NewSemanticTokensLegend(
		[]string{lsp4j.SemanticTokenTypes.Namespace, lsp4j.SemanticTokenTypes.Type, lsp4j.SemanticTokenTypes.Class, lsp4j.SemanticTokenTypes.Enum,
			lsp4j.SemanticTokenTypes.Interface, lsp4j.SemanticTokenTypes.Struct, lsp4j.SemanticTokenTypes.TypeParameter, lsp4j.SemanticTokenTypes.Parameter,
			lsp4j.SemanticTokenTypes.Variable, lsp4j.SemanticTokenTypes.Property, lsp4j.SemanticTokenTypes.EnumMember, lsp4j.SemanticTokenTypes.Event,
			lsp4j.SemanticTokenTypes.Function, lsp4j.SemanticTokenTypes.Method, lsp4j.SemanticTokenTypes.Macro, lsp4j.SemanticTokenTypes.Keyword,
			lsp4j.SemanticTokenTypes.Modifier, lsp4j.SemanticTokenTypes.Comment, lsp4j.SemanticTokenTypes.String, lsp4j.SemanticTokenTypes.Number,
			lsp4j.SemanticTokenTypes.Regexp, lsp4j.SemanticTokenTypes.Operator, lsp4j.SemanticTokenTypes.Decorator, "constant"},
		[]string{lsp4j.SemanticTokenModifiers.Declaration, lsp4j.SemanticTokenModifiers.Definition, lsp4j.SemanticTokenModifiers.Readonly, lsp4j.SemanticTokenModifiers.Static,
			lsp4j.SemanticTokenModifiers.Deprecated, lsp4j.SemanticTokenModifiers.Abstract, lsp4j.SemanticTokenModifiers.Async, lsp4j.SemanticTokenModifiers.Modification,
			lsp4j.SemanticTokenModifiers.Documentation, lsp4j.SemanticTokenModifiers.DefaultLibrary, "controlFlow"},
	)
	capabilities.SetSemanticTokensProvider(lsp4j.NewSemanticTokensWithRegistrationOptions(legend, true))
	// Inline Value:            [N/A]
	// Inlay Hint (disabled Resolve):
	capabilities.SetInlayHintProvider(true)
	// Moniker:                 [N/A]
	// Completion Proposals:
	capabilities.SetCompletionProvider(lsp4j.NewCompletionOptions(false, []string{".", ":", "(", "["}))
	// Pull Diagnostics:        DISABLED (we use `publishDiagnostics` instead)
	// capabilities.setDiagnosticProvider(new DiagnosticRegistrationOptions(true, false))
	// Signature Help:
	// Allow a `,` to try and restart the signature help even after it has ended
	capabilities.SetSignatureHelpProvider(lsp4j.NewSignatureHelpOptions([]string{"(", ","}, []string{}))
	// Code Action:
	capabilities.SetCodeActionProvider(true)
	// Document Color:          [N/A]
	// Color Presentation:      [N/A]
	// Formatting:              TODO?
	capabilities.SetDocumentFormattingProvider(true)
	// Range Formatting:        TODO
	// On type Formatting:      [N/A]
	// Rename & Prepare Rename:
	capabilities.SetRenameProvider(lsp4j.NewRenameOptions(true))
	// Linked Editing Range:    [N/A]
	// Disabled for now, in VSCode requires that `editor.linkedEditing` is enabled.
	// This acts like "Change All Occurrences" but without any explicit action. With the
	// current implementation this would mean that renaming a definition would
	// automatically cause all references to be renamed. This would probably be too annoying.
	capabilities.SetLinkedEditingRangeProvider(false)

	return lspFutureSuccessful(lsp4j.NewInitializeResult(capabilities))
}

func (b *LanguageReceiverBase) Initialized(params *lsp4j.InitializedParams) {
	b.coordinator_().Logger().Trace(fmt.Sprintf("[Req: initialized] %s", params.String()))
}

func (b *LanguageReceiverBase) Exit() {
	b.coordinator_().Logger().Trace("[Req: exit]")
	b.coordinator_().Exit()
}

// Shutdown is called before 'exit'
func (b *LanguageReceiverBase) Shutdown() JobFuture[any] {
	b.coordinator_().Logger().Trace("[Req: shutdown]")
	// we instruct the server to stop all verifications but we only wait for 2s for their completion since
	// the LSP client expects a response within 3s
	stopVerifications := b.coordinator_().StopAllRunningVerifications()
	timeout := core.NewPromise[struct{}]()
	time.AfterFunc(2*time.Second, func() { lspFutureComplete(timeout, struct{}{}, nil) })
	return lspFutureMap(lspFutureFirstCompletedOf([]JobFuture[struct{}]{lspUnitValues{stopVerifications}, timeout}),
		func(struct{}) any { return nil }, b.Self().(LanguageReceiver).Executor())
}

func (b *LanguageReceiverBase) SetTrace(params *lsp4j.SetTraceParams) {
	b.coordinator_().Logger().Trace(fmt.Sprintf("[Req: $/setTrace] %s", params.String()))
}

func (b *LanguageReceiverBase) CancelProgress(params *lsp4j.WorkDoneProgressCancelParams) {
	b.coordinator_().Logger().Trace(fmt.Sprintf("[Req: window/workDoneProgress/cancel] %s", params.String()))
}

// TextDocumentReceiver is mixed in next to LanguageReceiver: its concrete members are the
// TextDocumentReceiver_* functions, to which the mixing class delegates.
type TextDocumentReceiver interface {
	StandardReceiver
	lsp4j.TextDocumentService
	Is_TextDocumentReceiver()
}

func TextDocumentReceiver_DidOpen(self TextDocumentReceiver, params *lsp4j.DidOpenTextDocumentParams) {
	// This sends the entire file contents, so `trace` to avoid spam
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/didOpen] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	rt.TryCatch(func() struct{} {
		lspFutureMap(self.Coordinator().IsViperSourceFile(uri), func(bool) *FileManager {
			//create new task for opened file
			return self.Coordinator().EnsureFmExists(uri, params.GetTextDocument().GetText())
		}, self.Executor())
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		self.Coordinator().Logger().Debug(fmt.Sprintf("Error handling TextDocument opened: %s", rt.Str(e)))
		return struct{}{}, true
	}, nil)
}

func TextDocumentReceiver_DidChange(self TextDocumentReceiver, params *lsp4j.DidChangeTextDocumentParams) {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/didChange] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	for _, cc := range params.GetContentChanges() {
		range_, text := cc.GetRange(), cc.GetText()
		self.Coordinator().HandleChange(uri, range_, text)
	}
	self.Coordinator().StartParseTypecheck(uri)
}

func TextDocumentReceiver_DidClose(self TextDocumentReceiver, params *lsp4j.DidCloseTextDocumentParams) {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/didClose] %s", params.String()))
	rt.TryCatch(func() struct{} {
		uri := params.GetTextDocument().GetUri()
		self.Coordinator().CloseFile(uri)
		return struct{}{}
	}, func(error) (struct{}, bool) {
		self.Coordinator().Logger().Debug("Error handling TextDocument opened")
		return struct{}{}, true
	}, nil)
}

func TextDocumentReceiver_DidSave(self TextDocumentReceiver, params *lsp4j.DidSaveTextDocumentParams) {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/didSave] %s", params.String()))
}

//////////////////
// Optional
//////////////////

// TextDocumentReceiver_DocumentSymbol: `SymbolInformation` is deprecated but the LSP4J interface still requires it as the left
// alternative of the returned `Either`.
func TextDocumentReceiver_DocumentSymbol(self TextDocumentReceiver, params *lsp4j.DocumentSymbolParams) JobFuture[[]*lsp4j.Either[*lsp4j.SymbolInformation, *lsp4j.DocumentSymbol]] {
	// This happens for every edit, so `trace` to avoid spam
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/documentSymbol] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	ds := self.Coordinator().GetRoot(uri).GetDocumentSymbols(uri)
	return lspFutureMap(ds, func(ds []*lsp4j.DocumentSymbol) []*lsp4j.Either[*lsp4j.SymbolInformation, *lsp4j.DocumentSymbol] {
		symbols := []*lsp4j.Either[*lsp4j.SymbolInformation, *lsp4j.DocumentSymbol]{}
		for _, d := range ds {
			symbols = append(symbols, lsp4j.EitherForRight[*lsp4j.SymbolInformation, *lsp4j.DocumentSymbol](d))
		}
		return symbols
	}, self.Executor())
}

func TextDocumentReceiver_Definition(self TextDocumentReceiver, params *lsp4j.DefinitionParams) JobFuture[*lsp4j.Either[[]*LSPLocation, []*lsp4j.LocationLink]] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/definition] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	pos := params.GetPosition()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetGotoDefinitions(uri, pos), func(defns []*lsp4j.LocationLink) *lsp4j.Either[[]*LSPLocation, []*lsp4j.LocationLink] {
		return lsp4j.EitherForRight[[]*LSPLocation, []*lsp4j.LocationLink](lspJavaList(defns))
	}, self.Executor())
}

func TextDocumentReceiver_Hover(self TextDocumentReceiver, params *lsp4j.HoverParams) JobFuture[*lsp4j.Hover] {
	// This happens for every hover, so `trace` to avoid spam
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/hover] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	pos := params.GetPosition()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetHoverHints(uri, pos), func(hovers []*lsp4j.Hover) *lsp4j.Hover {
		return rt.HeadOption(hovers).GetOrNil()
	}, self.Executor())
}

func TextDocumentReceiver_FoldingRange(self TextDocumentReceiver, params *lsp4j.FoldingRangeRequestParams) JobFuture[[]*lsp4j.FoldingRange] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/foldingRange] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetFoldingRanges(uri), lspJavaList[*lsp4j.FoldingRange], self.Executor())
}

func TextDocumentReceiver_SemanticTokensFull(self TextDocumentReceiver, params *lsp4j.SemanticTokensParams) JobFuture[*lsp4j.SemanticTokens] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/semanticTokens/full] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	st := self.Coordinator().GetRoot(uri).GetSemanticHighlights(uri)
	return lspFutureMap(st, func(st []*Lsp4jSemanticHighlight) *lsp4j.SemanticTokens {
		return lsp4j.NewSemanticTokens(append([]int{}, rt.FlatMap(st, func(h *Lsp4jSemanticHighlight) []int { return h.ToSeq() })...))
	}, self.Executor())
}

func TextDocumentReceiver_InlayHint(self TextDocumentReceiver, params *lsp4j.InlayHintParams) JobFuture[[]*lsp4j.InlayHint] {
	// This happens for every scroll, so `trace` to avoid spam
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/inlayHint] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	ih := self.Coordinator().GetRoot(uri).GetInlayHints(uri)
	range_ := params.GetRange()
	return lspFutureMap(ih, func(hints []*lsp4j.InlayHint) []*lsp4j.InlayHint {
		return append([]*lsp4j.InlayHint{}, rt.Filter(hints, func(ih *lsp4j.InlayHint) bool { return Common.ContainsPosition(range_, ih.GetPosition()) == 0 })...)
	}, self.Executor())
}

func TextDocumentReceiver_CodeLens(self TextDocumentReceiver, params *lsp4j.CodeLensParams) JobFuture[[]*lsp4j.CodeLens] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/codeLens] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetCodeLens(uri), lspJavaList[*lsp4j.CodeLens], self.Executor())
}

func TextDocumentReceiver_SignatureHelp(self TextDocumentReceiver, params *lsp4j.SignatureHelpParams) JobFuture[*lsp4j.SignatureHelp] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/signatureHelp] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	ctx := params.GetContext() // nullable
	isRetrigger := ctx != nil && ctx.IsRetrigger()
	helpOpt := self.Coordinator().GetRoot(uri).GetSignatureHelp(uri, params.GetPosition(), isRetrigger)
	if ctx != nil {
		if active := ctx.GetActiveSignatureHelp(); active != nil {
			if help, ok := helpOpt.Unpack(); ok {
				if active.GetActiveSignature() < len(help.GetSignatures()) && active.GetActiveSignature() != len(active.GetSignatures())-1 {
					help.SetActiveSignature(active.GetActiveSignature())
				}
			}
		}
	}
	return lspFutureSuccessful(helpOpt.GetOrNil())
}

func TextDocumentReceiver_References(self TextDocumentReceiver, params *lsp4j.ReferenceParams) JobFuture[[]*LSPLocation] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/references] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	id := params.GetContext().IsIncludeDeclaration()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetFindReferences(uri, params.GetPosition(), id, true), lspJavaList[*LSPLocation], self.Executor())
}

func TextDocumentReceiver_PrepareRename(self TextDocumentReceiver, params *lsp4j.PrepareRenameParams) JobFuture[*lsp4j.Either3[*LSPRange, *lsp4j.PrepareRenameResult, *lsp4j.PrepareRenameDefaultBehavior]] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/prepareRename] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	pos := params.GetPosition()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetFindReferences(uri, pos, true, true), func(refs []*LSPLocation) *lsp4j.Either3[*LSPRange, *lsp4j.PrepareRenameResult, *lsp4j.PrepareRenameDefaultBehavior] {
		for _, r := range refs {
			if r.URI == uri && Common.ContainsPosition(r.Range, pos) == 0 {
				return lsp4j.Either3ForFirst[*LSPRange, *lsp4j.PrepareRenameResult, *lsp4j.PrepareRenameDefaultBehavior](r.Range)
			}
		}
		return nil
	}, self.Executor())
}

func TextDocumentReceiver_Rename(self TextDocumentReceiver, params *lsp4j.RenameParams) JobFuture[*lsp4j.WorkspaceEdit] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/rename] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	pos := params.GetPosition()
	newName := params.GetNewName()
	return self.Coordinator().GetRoot(uri).GetRename(uri, pos, newName)
}

func TextDocumentReceiver_DocumentHighlight(self TextDocumentReceiver, params *lsp4j.DocumentHighlightParams) JobFuture[[]*lsp4j.DocumentHighlight] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/documentHighlight] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	pos := params.GetPosition()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetFindReferences(uri, pos, true, true), func(refs []*LSPLocation) []*lsp4j.DocumentHighlight {
		highlights := []*lsp4j.DocumentHighlight{}
		for _, r := range refs {
			if r.URI == uri {
				highlights = append(highlights, lsp4j.NewDocumentHighlight(r.Range, lsp4j.DocumentHighlightKind.Read))
			}
		}
		return highlights
	}, self.Executor())
}

func TextDocumentReceiver_DocumentLink(self TextDocumentReceiver, params *lsp4j.DocumentLinkParams) JobFuture[[]*lsp4j.DocumentLink] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/documentLink] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetDocumentLinks(uri), lspJavaList[*lsp4j.DocumentLink], self.Executor())
}

func TextDocumentReceiver_Completion(self TextDocumentReceiver, params *lsp4j.CompletionParams) JobFuture[*lsp4j.Either[[]*lsp4j.CompletionItem, *lsp4j.CompletionList]] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/completion] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	pos := params.GetPosition()
	char := params.GetContext().GetTriggerCharacter() // nullable
	proposals := self.Coordinator().GetRoot(uri).GetCompletionProposal2(uri, pos, lspNullableString(char))
	return lspFutureMap(proposals, func(p []*lsp4j.CompletionItem) *lsp4j.Either[[]*lsp4j.CompletionItem, *lsp4j.CompletionList] {
		return lsp4j.EitherForLeft[[]*lsp4j.CompletionItem, *lsp4j.CompletionList](lspJavaList(p))
	}, self.Executor())
}

// lspJavaList is xs.asJava: an empty Seq is an empty list and never null, while an empty Go slice may be nil,
// which would be sent to the client as null.
func lspJavaList[T any](xs []T) []T {
	if xs == nil {
		return []T{}
	}
	return xs
}

// lspNullableString is Option(s) for a nullable String.
func lspNullableString(s *string) rt.Option[string] {
	if s == nil {
		return rt.None[string]()
	}
	return rt.Some(*s)
}

func TextDocumentReceiver_CodeAction(self TextDocumentReceiver, params *lsp4j.CodeActionParams) JobFuture[[]*lsp4j.Either[*lsp4j.Command, *lsp4j.CodeAction]] {
	// TODO (upstream)
	return lspFutureSuccessful([]*lsp4j.Either[*lsp4j.Command, *lsp4j.CodeAction]{})
}

func TextDocumentReceiver_Formatting(self TextDocumentReceiver, params *lsp4j.DocumentFormattingParams) JobFuture[[]*lsp4j.TextEdit] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/formatting] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	result := []*lsp4j.TextEdit{}
	if e, ok := self.Coordinator().GetRoot(uri).ReformatFile().Unpack(); ok {
		range_ := &LSPRange{Start: &LSPPosition{Line: 0, Character: 0}, End: &LSPPosition{Line: math.MaxInt32, Character: math.MaxInt32}}
		result = append(result, lsp4j.NewTextEdit(range_, e))
	}
	return lspFutureSuccessful(result)
}

// TextDocumentReceiver_Diagnostic --- DISABLED, see comment in `initialize` ---
func TextDocumentReceiver_Diagnostic(self TextDocumentReceiver, params *lsp4j.DocumentDiagnosticParams) JobFuture[*lsp4j.DocumentDiagnosticReport] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/diagnostic] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	ds := self.Coordinator().GetRoot(uri).GetDiagnostics(uri)
	return lspFutureMap(ds, func(ds []*lsp4j.Diagnostic) *lsp4j.DocumentDiagnosticReport {
		diagnostics := lsp4j.NewRelatedFullDocumentDiagnosticReport(lspJavaList(ds))
		// Maybe use this in future LSP versions?
		// diagnostics.setRelatedDocuments
		return lsp4j.NewDocumentDiagnosticReport(diagnostics)
	}, self.Executor())
}

// TextDocumentReceiver_LinkedEditingRange --- DISABLED, see comment in `initialize` ---
func TextDocumentReceiver_LinkedEditingRange(self TextDocumentReceiver, params *lsp4j.LinkedEditingRangeParams) JobFuture[*lsp4j.LinkedEditingRanges] {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: textDocument/linkedEditingRange] %s", params.String()))
	uri := params.GetTextDocument().GetUri()
	pos := params.GetPosition()
	return lspFutureMap(self.Coordinator().GetRoot(uri).GetFindReferences(uri, pos, true, false), func(refs []*LSPLocation) *lsp4j.LinkedEditingRanges {
		ranges := []*LSPRange{}
		for _, r := range refs {
			if r.URI == uri {
				ranges = append(ranges, r.Range)
			}
		}
		return lsp4j.NewLinkedEditingRanges(ranges)
	}, self.Executor())
}

// WorkspaceReceiver is mixed in next to LanguageReceiver, like TextDocumentReceiver.
type WorkspaceReceiver interface {
	StandardReceiver
	lsp4j.WorkspaceService
	Is_WorkspaceReceiver()
}

func WorkspaceReceiver_DidChangeConfiguration(self WorkspaceReceiver, params *lsp4j.DidChangeConfigurationParams) {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: workspace/didChangeConfiguration] %s", params.String()))
}

func WorkspaceReceiver_DidChangeWatchedFiles(self WorkspaceReceiver, params *lsp4j.DidChangeWatchedFilesParams) {
	self.Coordinator().Logger().Trace(fmt.Sprintf("[Req: workspace/didChangeWatchedFiles] %s", params.String()))
}

// CustomReceiver extends LanguageClientAware with LanguageReceiver with WorkspaceReceiver with TextDocumentReceiver.
// The lsp4j bases provide the default methods of the Java service interfaces.
type CustomReceiver struct {
	LanguageReceiverBase
	lsp4j.WorkspaceServiceBase
	lsp4j.TextDocumentServiceBase
	config             *ViperConfig
	server             *ViperServerService
	serverUrl          string
	executor           VerificationExecutionContext
	coordinator        *ClientCoordinator
	min_CLIENT_VERSION string
}

func NewCustomReceiver(config *ViperConfig, server *ViperServerService, serverUrl string, executor VerificationExecutionContext) *CustomReceiver {
	r := &CustomReceiver{config: config, server: server, serverUrl: serverUrl, executor: executor}
	r.InitLanguageReceiver(r)
	r.coordinator = NewClientCoordinator(server, executor)
	r.min_CLIENT_VERSION = "5.0.0"
	return r
}

func (*CustomReceiver) Is_WorkspaceReceiver()    {}
func (*CustomReceiver) Is_TextDocumentReceiver() {}

func (r *CustomReceiver) Coordinator() *ClientCoordinator { return r.coordinator }

func (r *CustomReceiver) Executor() VerificationExecutionContext { return r.executor }

func (r *CustomReceiver) GetTextDocumentService() lsp4j.TextDocumentService { return r }

func (r *CustomReceiver) GetWorkspaceService() lsp4j.WorkspaceService { return r }

func (r *CustomReceiver) MIN_CLIENT_VERSION() string { return r.min_CLIENT_VERSION }

// JsonRequests carries the @JsonRequest annotations of this class: the JSON-RPC method and the member it invokes.
func (*CustomReceiver) JsonRequests() map[string]string {
	return map[string]string{
		C2S_Commands.GetVersion():           "OnGetVersion",
		C2S_Commands.RemoveDiagnostics():    "OnRemoveDiagnostics",
		C2S_Commands.GetLanguageServerUrl(): "OnGetServerUrl",
		C2S_Commands.FlushCache():           "OnFlushCache",
		C2S_Commands.StopVerification():     "OnStopVerification",
	}
}

// JsonNotifications carries the @JsonNotification annotations of this class.
func (*CustomReceiver) JsonNotifications() map[string]string {
	return map[string]string{C2S_Commands.Verify(): "OnVerify"}
}

// OnGetVersion receives version of client to perform some checks before replying with the server's version
// @JsonRequest(C2S_Commands.GetVersion)
func (r *CustomReceiver) OnGetVersion(request *GetVersionRequest) JobFuture[*GetVersionResponse] {
	supported := true
	if !r.config.DisableClientVersionCheck().Apply() {
		res := Common.CompareSemVer(request.ClientVersion(), r.MIN_CLIENT_VERSION())
		supported = res >= 0
	}
	if supported {
		return lspFutureSuccessful(NewGetVersionResponse(BuildInfo.ProjectVersion(), nil))
	} else {
		errorMsg := fmt.Sprintf("Client is not compatible with server - expected at least client version %s but is %s", r.MIN_CLIENT_VERSION(), request.ClientVersion())
		return lspFutureSuccessful(NewGetVersionResponse(BuildInfo.ProjectVersion(), &errorMsg))
	}
}

// @JsonRequest(C2S_Commands.RemoveDiagnostics)
func (r *CustomReceiver) OnRemoveDiagnostics(request *RemoveDiagnosticsRequest) JobFuture[*RemoveDiagnosticsResponse] {
	r.coordinator.Logger().Debug("On removing diagnostics")
	r.coordinator.ResetDiagnostics(lspNullableString(request.Uri()))
	return lspFutureSuccessful(NewRemoveDiagnosticsResponse(true))
}

// @JsonRequest(C2S_Commands.GetLanguageServerUrl)
func (r *CustomReceiver) OnGetServerUrl() JobFuture[*GetLanguageServerUrlResponse] {
	r.coordinator.Logger().Debug("On getting server URL")
	return lspFutureSuccessful(NewGetLanguageServerUrlResponse(r.serverUrl))
}

// @JsonNotification(C2S_Commands.Verify)
func (r *CustomReceiver) OnVerify(data *VerifyParams) {
	coordinator := r.coordinator
	notifyNotStarted := func(client IdeLanguageClient) {
		client.NotifyVerificationNotStarted(NewVerificationNotStartedParams(data.Uri()))
	}
	coordinator.Logger().Debug("On verifying")
	if coordinator.CanVerificationBeStarted(data.Uri(), data.Content(), data.ManuallyTriggered()) {
		// stop all other verifications because the backend crashes if multiple verifications are run in parallel
		coordinator.Logger().Trace("verification can be started - all running verifications are now going to be stopped")
		started := lspFutureMap(lspUnitValues{coordinator.StopAllRunningVerifications()}, func(struct{}) struct{} {
			coordinator.Logger().Info("start or restart verification")

			lspFutureMap(coordinator.StartVerification(data.Backend(), data.CustomArgs(), data.Uri(), data.ManuallyTriggered()), func(verificationStarted bool) struct{} {
				if verificationStarted {
					coordinator.Logger().Info("Verification Started")
				} else {
					coordinator.Client().Foreach(notifyNotStarted)
				}
				return struct{}{}
			}, r.executor)
			return struct{}{}
		}, r.executor)
		lspFutureRecover(started, func(e error) struct{} {
			coordinator.Logger().Debug(fmt.Sprintf("Error handling verify request: %s", rt.Str(e)))
			coordinator.Client().Foreach(notifyNotStarted)
			return struct{}{}
		}, r.executor)
	} else {
		coordinator.Logger().Info("The verification cannot be started.")
		coordinator.Client().Foreach(notifyNotStarted)
	}
}

// @JsonRequest(C2S_Commands.FlushCache)
func (r *CustomReceiver) OnFlushCache(params *FlushCacheParams) UnitFuture {
	r.coordinator.Logger().Debug("flushing cache...")
	uriOpt := lspNullableString(params.Uri())
	backendOpt := lspNullableString(params.Backend())
	return r.coordinator.FlushCache(uriOpt, backendOpt)
}

// @JsonRequest(C2S_Commands.StopVerification)
func (r *CustomReceiver) OnStopVerification(request *StopVerificationRequest) JobFuture[*StopVerificationResponse] {
	r.coordinator.Logger().Debug("on stopping verification")
	return rt.TryCatch(func() JobFuture[*StopVerificationResponse] {
		return lspFutureMap(r.coordinator.StopRunningVerification(request.Uri()),
			func(success bool) *StopVerificationResponse { return NewStopVerificationResponse(success) }, r.executor)
	}, func(e error) (JobFuture[*StopVerificationResponse], bool) {
		r.coordinator.Logger().Debug(fmt.Sprintf("Error handling stop verification request (critical): %s", rt.Str(e)))
		return lspFutureSuccessful(NewStopVerificationResponse(false)), true
	}, nil)
}

func (r *CustomReceiver) Connect(client lsp4j.LanguageClient) {
	c := client.(IdeLanguageClient)
	r.coordinator.SetClient(c)
}

// Disconnected is called when stream to the client is closed. No messages should be sent afterwards
func (r *CustomReceiver) Disconnected() {
	r.coordinator.Exit()
}

// Members mixed in from TextDocumentReceiver and WorkspaceReceiver.

func (r *CustomReceiver) DidOpen(params *lsp4j.DidOpenTextDocumentParams) {
	TextDocumentReceiver_DidOpen(r, params)
}

func (r *CustomReceiver) DidChange(params *lsp4j.DidChangeTextDocumentParams) {
	TextDocumentReceiver_DidChange(r, params)
}

func (r *CustomReceiver) DidClose(params *lsp4j.DidCloseTextDocumentParams) {
	TextDocumentReceiver_DidClose(r, params)
}

func (r *CustomReceiver) DidSave(params *lsp4j.DidSaveTextDocumentParams) {
	TextDocumentReceiver_DidSave(r, params)
}

func (r *CustomReceiver) DocumentSymbol(params *lsp4j.DocumentSymbolParams) JobFuture[[]*lsp4j.Either[*lsp4j.SymbolInformation, *lsp4j.DocumentSymbol]] {
	return TextDocumentReceiver_DocumentSymbol(r, params)
}

func (r *CustomReceiver) Definition(params *lsp4j.DefinitionParams) JobFuture[*lsp4j.Either[[]*LSPLocation, []*lsp4j.LocationLink]] {
	return TextDocumentReceiver_Definition(r, params)
}

func (r *CustomReceiver) Hover(params *lsp4j.HoverParams) JobFuture[*lsp4j.Hover] {
	return TextDocumentReceiver_Hover(r, params)
}

func (r *CustomReceiver) FoldingRange(params *lsp4j.FoldingRangeRequestParams) JobFuture[[]*lsp4j.FoldingRange] {
	return TextDocumentReceiver_FoldingRange(r, params)
}

func (r *CustomReceiver) SemanticTokensFull(params *lsp4j.SemanticTokensParams) JobFuture[*lsp4j.SemanticTokens] {
	return TextDocumentReceiver_SemanticTokensFull(r, params)
}

func (r *CustomReceiver) InlayHint(params *lsp4j.InlayHintParams) JobFuture[[]*lsp4j.InlayHint] {
	return TextDocumentReceiver_InlayHint(r, params)
}

func (r *CustomReceiver) CodeLens(params *lsp4j.CodeLensParams) JobFuture[[]*lsp4j.CodeLens] {
	return TextDocumentReceiver_CodeLens(r, params)
}

func (r *CustomReceiver) SignatureHelp(params *lsp4j.SignatureHelpParams) JobFuture[*lsp4j.SignatureHelp] {
	return TextDocumentReceiver_SignatureHelp(r, params)
}

func (r *CustomReceiver) References(params *lsp4j.ReferenceParams) JobFuture[[]*LSPLocation] {
	return TextDocumentReceiver_References(r, params)
}

func (r *CustomReceiver) PrepareRename(params *lsp4j.PrepareRenameParams) JobFuture[*lsp4j.Either3[*LSPRange, *lsp4j.PrepareRenameResult, *lsp4j.PrepareRenameDefaultBehavior]] {
	return TextDocumentReceiver_PrepareRename(r, params)
}

func (r *CustomReceiver) Rename(params *lsp4j.RenameParams) JobFuture[*lsp4j.WorkspaceEdit] {
	return TextDocumentReceiver_Rename(r, params)
}

func (r *CustomReceiver) DocumentHighlight(params *lsp4j.DocumentHighlightParams) JobFuture[[]*lsp4j.DocumentHighlight] {
	return TextDocumentReceiver_DocumentHighlight(r, params)
}

func (r *CustomReceiver) DocumentLink(params *lsp4j.DocumentLinkParams) JobFuture[[]*lsp4j.DocumentLink] {
	return TextDocumentReceiver_DocumentLink(r, params)
}

func (r *CustomReceiver) Completion(params *lsp4j.CompletionParams) JobFuture[*lsp4j.Either[[]*lsp4j.CompletionItem, *lsp4j.CompletionList]] {
	return TextDocumentReceiver_Completion(r, params)
}

func (r *CustomReceiver) CodeAction(params *lsp4j.CodeActionParams) JobFuture[[]*lsp4j.Either[*lsp4j.Command, *lsp4j.CodeAction]] {
	return TextDocumentReceiver_CodeAction(r, params)
}

func (r *CustomReceiver) Formatting(params *lsp4j.DocumentFormattingParams) JobFuture[[]*lsp4j.TextEdit] {
	return TextDocumentReceiver_Formatting(r, params)
}

func (r *CustomReceiver) Diagnostic(params *lsp4j.DocumentDiagnosticParams) JobFuture[*lsp4j.DocumentDiagnosticReport] {
	return TextDocumentReceiver_Diagnostic(r, params)
}

func (r *CustomReceiver) LinkedEditingRange(params *lsp4j.LinkedEditingRangeParams) JobFuture[*lsp4j.LinkedEditingRanges] {
	return TextDocumentReceiver_LinkedEditingRange(r, params)
}

func (r *CustomReceiver) DidChangeConfiguration(params *lsp4j.DidChangeConfigurationParams) {
	WorkspaceReceiver_DidChangeConfiguration(r, params)
}

func (r *CustomReceiver) DidChangeWatchedFiles(params *lsp4j.DidChangeWatchedFilesParams) {
	WorkspaceReceiver_DidChangeWatchedFiles(r, params)
}
