// Service and client interfaces of org.eclipse.lsp4j.services. The API is documented in API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"encoding/json"

	"gobra-direct/viper/rt"
)

// CompletableFuture is a result that arrives later. Value blocks until Done is closed.
type CompletableFuture[T any] = rt.Future[T]

// LanguageServer is the server as the client sees it.
type LanguageServer interface {
	Initialize(params *InitializeParams) CompletableFuture[*InitializeResult]
	Initialized(params *InitializedParams)
	Shutdown() CompletableFuture[any]
	Exit()
	GetTextDocumentService() TextDocumentService
	GetWorkspaceService() WorkspaceService
	SetTrace(params *SetTraceParams)
	CancelProgress(params *WorkDoneProgressCancelParams)
}

// TextDocumentService has the textDocument members that ViperServer implements.
type TextDocumentService interface {
	DidOpen(params *DidOpenTextDocumentParams)
	DidChange(params *DidChangeTextDocumentParams)
	DidClose(params *DidCloseTextDocumentParams)
	DidSave(params *DidSaveTextDocumentParams)
	DocumentSymbol(params *DocumentSymbolParams) CompletableFuture[[]*Either[*SymbolInformation, *DocumentSymbol]]
	Definition(params *DefinitionParams) CompletableFuture[*Either[[]*Location, []*LocationLink]]
	Hover(params *HoverParams) CompletableFuture[*Hover]
	FoldingRange(params *FoldingRangeRequestParams) CompletableFuture[[]*FoldingRange]
	SemanticTokensFull(params *SemanticTokensParams) CompletableFuture[*SemanticTokens]
	InlayHint(params *InlayHintParams) CompletableFuture[[]*InlayHint]
	CodeLens(params *CodeLensParams) CompletableFuture[[]*CodeLens]
	SignatureHelp(params *SignatureHelpParams) CompletableFuture[*SignatureHelp]
	References(params *ReferenceParams) CompletableFuture[[]*Location]
	PrepareRename(params *PrepareRenameParams) CompletableFuture[*Either3[*Range, *PrepareRenameResult, *PrepareRenameDefaultBehavior]]
	Rename(params *RenameParams) CompletableFuture[*WorkspaceEdit]
	DocumentHighlight(params *DocumentHighlightParams) CompletableFuture[[]*DocumentHighlight]
	DocumentLink(params *DocumentLinkParams) CompletableFuture[[]*DocumentLink]
	Completion(params *CompletionParams) CompletableFuture[*Either[[]*CompletionItem, *CompletionList]]
	CodeAction(params *CodeActionParams) CompletableFuture[[]*Either[*Command, *CodeAction]]
	Formatting(params *DocumentFormattingParams) CompletableFuture[[]*TextEdit]
	Diagnostic(params *DocumentDiagnosticParams) CompletableFuture[*DocumentDiagnosticReport]
	LinkedEditingRange(params *LinkedEditingRangeParams) CompletableFuture[*LinkedEditingRanges]
}

// WorkspaceService has the workspace members that ViperServer implements.
type WorkspaceService interface {
	DidChangeConfiguration(params *DidChangeConfigurationParams)
	DidChangeWatchedFiles(params *DidChangeWatchedFilesParams)
}

func newUnsupportedOperationException() error {
	return rt.NewThrowableOf("java.lang.UnsupportedOperationException", "")
}

// LanguageServerBase holds the default methods of LanguageServer.
type LanguageServerBase struct{}

func (LanguageServerBase) Initialized(*InitializedParams) {}
func (LanguageServerBase) SetTrace(*SetTraceParams)       { panic(newUnsupportedOperationException()) }
func (LanguageServerBase) CancelProgress(*WorkDoneProgressCancelParams) {
	panic(newUnsupportedOperationException())
}

// TextDocumentServiceBase stands for the default methods of TextDocumentService. ViperServer overrides all that are in
// the Go interface; the launcher answers the others (see standardMethods).
type TextDocumentServiceBase struct{}

// WorkspaceServiceBase stands for the default methods of WorkspaceService, like TextDocumentServiceBase.
type WorkspaceServiceBase struct{}

const noOperation = "-"

// The standard JSON-RPC methods of each service and the Go members they invoke. An empty member is a default method of
// the Java interface, which throws an UnsupportedOperationException, and noOperation one that does nothing.
var (
	languageServerMethods = map[string]string{
		"initialize":                     "Initialize",
		"initialized":                    "Initialized",
		"shutdown":                       "Shutdown",
		"exit":                           "Exit",
		"$/setTrace":                     "SetTrace",
		"window/workDoneProgress/cancel": "CancelProgress",
	}
	textDocumentMethods = map[string]string{
		"textDocument/didOpen":                   "DidOpen",
		"textDocument/didChange":                 "DidChange",
		"textDocument/didClose":                  "DidClose",
		"textDocument/didSave":                   "DidSave",
		"textDocument/documentSymbol":            "DocumentSymbol",
		"textDocument/definition":                "Definition",
		"textDocument/hover":                     "Hover",
		"textDocument/foldingRange":              "FoldingRange",
		"textDocument/semanticTokens/full":       "SemanticTokensFull",
		"textDocument/inlayHint":                 "InlayHint",
		"textDocument/codeLens":                  "CodeLens",
		"textDocument/signatureHelp":             "SignatureHelp",
		"textDocument/references":                "References",
		"textDocument/prepareRename":             "PrepareRename",
		"textDocument/rename":                    "Rename",
		"textDocument/documentHighlight":         "DocumentHighlight",
		"textDocument/documentLink":              "DocumentLink",
		"textDocument/completion":                "Completion",
		"textDocument/codeAction":                "CodeAction",
		"textDocument/formatting":                "Formatting",
		"textDocument/diagnostic":                "Diagnostic",
		"textDocument/linkedEditingRange":        "LinkedEditingRange",
		"textDocument/willSave":                  noOperation,
		"textDocument/willSaveWaitUntil":         "",
		"textDocument/declaration":               "",
		"textDocument/typeDefinition":            "",
		"textDocument/implementation":            "",
		"textDocument/rangeFormatting":           "",
		"textDocument/onTypeFormatting":          "",
		"textDocument/documentColor":             "",
		"textDocument/colorPresentation":         "",
		"textDocument/selectionRange":            "",
		"textDocument/semanticTokens/full/delta": "",
		"textDocument/semanticTokens/range":      "",
		"textDocument/moniker":                   "",
		"textDocument/inlineValue":               "",
		"textDocument/prepareTypeHierarchy":      "",
		"textDocument/prepareCallHierarchy":      "",
		"typeHierarchy/supertypes":               "",
		"typeHierarchy/subtypes":                 "",
		"callHierarchy/incomingCalls":            "",
		"callHierarchy/outgoingCalls":            "",
		"completionItem/resolve":                 "",
		"codeAction/resolve":                     "",
		"codeLens/resolve":                       "",
		"documentLink/resolve":                   "",
		"inlayHint/resolve":                      "",
	}
	workspaceMethods = map[string]string{
		"workspace/didChangeConfiguration":    "DidChangeConfiguration",
		"workspace/didChangeWatchedFiles":     "DidChangeWatchedFiles",
		"workspace/didChangeWorkspaceFolders": "",
		"workspace/executeCommand":            "",
		"workspace/symbol":                    "",
		"workspaceSymbol/resolve":             "",
		"workspace/diagnostic":                "",
		"workspace/willCreateFiles":           "",
		"workspace/didCreateFiles":            "",
		"workspace/willRenameFiles":           "",
		"workspace/didRenameFiles":            "",
		"workspace/willDeleteFiles":           "",
		"workspace/didDeleteFiles":            "",
	}
)

// LanguageClient is the client as the server sees it, with the members that ViperServer calls.
type LanguageClient interface {
	PublishDiagnostics(diagnostics *PublishDiagnosticsParams)
	RefreshSemanticTokens() CompletableFuture[any]
	RefreshInlayHints() CompletableFuture[any]
	RefreshCodeLenses() CompletableFuture[any]
}

type languageClientProxy struct{ endpoint Endpoint }

// NewLanguageClientProxy returns a LanguageClient that sends each call to the endpoint.
func NewLanguageClientProxy(endpoint Endpoint) LanguageClient {
	return &languageClientProxy{endpoint: endpoint}
}

func (p *languageClientProxy) PublishDiagnostics(diagnostics *PublishDiagnosticsParams) {
	p.endpoint.Notify("textDocument/publishDiagnostics", diagnostics)
}

func (p *languageClientProxy) RefreshSemanticTokens() CompletableFuture[any] {
	return voidFuture{p.endpoint.Request("workspace/semanticTokens/refresh", nil)}
}

func (p *languageClientProxy) RefreshInlayHints() CompletableFuture[any] {
	return voidFuture{p.endpoint.Request("workspace/inlayHint/refresh", nil)}
}

func (p *languageClientProxy) RefreshCodeLenses() CompletableFuture[any] {
	return voidFuture{p.endpoint.Request("workspace/codeLens/refresh", nil)}
}

// voidFuture is a CompletableFuture<Void>: it completes with the response, whose result it drops.
type voidFuture struct {
	response CompletableFuture[json.RawMessage]
}

func (f voidFuture) Done() <-chan struct{} { return f.response.Done() }
func (f voidFuture) Value() (any, error) {
	_, err := f.response.Value()
	return nil, err
}
