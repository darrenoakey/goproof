// Protocol types of org.eclipse.lsp4j as used by ViperServer. The API is documented in API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"encoding/json"

	"gobra-direct/viper/rt"
)

// The codec (codec.go) reads and writes the unexported fields: the JSON name is the field name without a trailing
// underscore, and a nil field or a zero enum value is Java null, which is omitted. Nullable scalars are pointers.

// Position is a zero-based line and UTF-16 character offset. Equals, String and HashCode are structural, as in LSP4J.
type Position struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

// Range is a half-open range of a document.
type Range struct {
	Start *Position `json:"start,omitempty"`
	End   *Position `json:"end,omitempty"`
}

// Location is a range inside a document.
type Location struct {
	URI   string `json:"uri"`
	Range *Range `json:"range,omitempty"`
}

func (x *Position) Equals(other any) bool { return dataEquals(x, other) }
func (x *Position) HashCode() int32       { return dataHash(x) }
func (x *Position) String() string        { return dataString(x) }

func (x *Range) Equals(other any) bool { return dataEquals(x, other) }
func (x *Range) HashCode() int32       { return dataHash(x) }
func (x *Range) String() string        { return dataString(x) }

func (x *Location) Equals(other any) bool { return dataEquals(x, other) }
func (x *Location) HashCode() int32       { return dataHash(x) }
func (x *Location) String() string        { return dataString(x) }

// TextDocumentIdentifier identifies a text document by its URI.
type TextDocumentIdentifier struct {
	uri string
}

func (x *TextDocumentIdentifier) GetUri() string { return x.uri }

func (x *TextDocumentIdentifier) Equals(other any) bool { return dataEquals(x, other) }
func (x *TextDocumentIdentifier) HashCode() int32       { return dataHash(x) }
func (x *TextDocumentIdentifier) String() string        { return dataString(x) }

// VersionedTextDocumentIdentifier is a TextDocumentIdentifier with a nullable version.
type VersionedTextDocumentIdentifier struct {
	version *int `json:",null"`
	uri     string
}

func (x *VersionedTextDocumentIdentifier) GetUri() string { return x.uri }

func (x *VersionedTextDocumentIdentifier) Equals(other any) bool { return dataEquals(x, other) }
func (x *VersionedTextDocumentIdentifier) HashCode() int32       { return dataHash(x) }
func (x *VersionedTextDocumentIdentifier) String() string        { return dataString(x) }

// TextDocumentItem is a document transferred from the client.
type TextDocumentItem struct {
	uri        string
	languageId string
	version    int
	text       string
}

func (x *TextDocumentItem) GetUri() string  { return x.uri }
func (x *TextDocumentItem) GetText() string { return x.text }

func (x *TextDocumentItem) Equals(other any) bool { return dataEquals(x, other) }
func (x *TextDocumentItem) HashCode() int32       { return dataHash(x) }
func (x *TextDocumentItem) String() string        { return dataString(x) }

// TextDocumentContentChangeEvent is one change; a nil range replaces the whole document.
type TextDocumentContentChangeEvent struct {
	range_      *Range
	rangeLength *int
	text        string
}

func (x *TextDocumentContentChangeEvent) GetRange() *Range { return x.range_ }
func (x *TextDocumentContentChangeEvent) GetText() string  { return x.text }

func (x *TextDocumentContentChangeEvent) Equals(other any) bool { return dataEquals(x, other) }
func (x *TextDocumentContentChangeEvent) HashCode() int32       { return dataHash(x) }
func (x *TextDocumentContentChangeEvent) String() string        { return dataString(x) }

// TextEdit is a textual edit of a document.
type TextEdit struct {
	range_  *Range
	newText string
}

func NewTextEdit(range_ *Range, newText string) *TextEdit {
	return &TextEdit{range_: required(range_, "range"), newText: newText}
}

func (x *TextEdit) Equals(other any) bool { return dataEquals(x, other) }
func (x *TextEdit) HashCode() int32       { return dataHash(x) }
func (x *TextEdit) String() string        { return dataString(x) }

// WorkspaceEdit holds the changes for each document URI.
type WorkspaceEdit struct {
	changes rt.Map[string, []*TextEdit]
}

func NewWorkspaceEdit(changes rt.Map[string, []*TextEdit]) *WorkspaceEdit {
	return &WorkspaceEdit{changes: changes}
}

func (x *WorkspaceEdit) Equals(other any) bool { return dataEquals(x, other) }
func (x *WorkspaceEdit) HashCode() int32       { return dataHash(x) }
func (x *WorkspaceEdit) String() string        { return dataString(x) }

// Command is a reference to a command.
type Command struct {
	title     string
	command   string
	arguments []any
}

func NewCommand(title string, command string) *Command {
	return &Command{title: title, command: command}
}

func (x *Command) Equals(other any) bool { return dataEquals(x, other) }
func (x *Command) HashCode() int32       { return dataHash(x) }
func (x *Command) String() string        { return dataString(x) }

// MarkupContent is a string that the client renders according to kind.
type MarkupContent struct {
	kind  string
	value string
}

func NewMarkupContent(kind string, value string) *MarkupContent {
	return &MarkupContent{kind: kind, value: value}
}

func (x *MarkupContent) Equals(other any) bool { return dataEquals(x, other) }
func (x *MarkupContent) HashCode() int32       { return dataHash(x) }
func (x *MarkupContent) String() string        { return dataString(x) }

// ClientInfo describes the client.
type ClientInfo struct {
	name    string
	version *string
}

func (x *ClientInfo) Equals(other any) bool { return dataEquals(x, other) }
func (x *ClientInfo) HashCode() int32       { return dataHash(x) }
func (x *ClientInfo) String() string        { return dataString(x) }

// WorkspaceFolder is an open workspace folder.
type WorkspaceFolder struct {
	uri  string
	name string
}

func (x *WorkspaceFolder) Equals(other any) bool { return dataEquals(x, other) }
func (x *WorkspaceFolder) HashCode() int32       { return dataHash(x) }
func (x *WorkspaceFolder) String() string        { return dataString(x) }

// InitializeParams is the parameter of initialize; the client capabilities are kept as JSON.
type InitializeParams struct {
	workDoneToken         *Either[string, int]
	processId             *int    `json:",null"`
	rootPath              *string
	rootUri               *string `json:",null"`
	initializationOptions json.RawMessage
	capabilities          json.RawMessage
	clientInfo            *ClientInfo
	locale                *string
	trace                 *string
	workspaceFolders      []*WorkspaceFolder
}

func (x *InitializeParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *InitializeParams) HashCode() int32       { return dataHash(x) }
func (x *InitializeParams) String() string        { return dataString(x) }

// InitializedParams is the parameter of initialized.
type InitializedParams struct{}

func (x *InitializedParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *InitializedParams) HashCode() int32       { return dataHash(x) }
func (x *InitializedParams) String() string        { return dataString(x) }

// InitializeResult is the result of initialize.
type InitializeResult struct {
	capabilities *ServerCapabilities
}

func NewInitializeResult(capabilities *ServerCapabilities) *InitializeResult {
	return &InitializeResult{capabilities: required(capabilities, "capabilities")}
}

func (x *InitializeResult) Equals(other any) bool { return dataEquals(x, other) }
func (x *InitializeResult) HashCode() int32       { return dataHash(x) }
func (x *InitializeResult) String() string        { return dataString(x) }

// SetTraceParams is the parameter of $/setTrace.
type SetTraceParams struct {
	value string
}

func (x *SetTraceParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *SetTraceParams) HashCode() int32       { return dataHash(x) }
func (x *SetTraceParams) String() string        { return dataString(x) }

// WorkDoneProgressCancelParams is the parameter of window/workDoneProgress/cancel.
type WorkDoneProgressCancelParams struct {
	token *Either[string, int]
}

func (x *WorkDoneProgressCancelParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *WorkDoneProgressCancelParams) HashCode() int32       { return dataHash(x) }
func (x *WorkDoneProgressCancelParams) String() string        { return dataString(x) }

// DocumentLinkOptions configures textDocument/documentLink.
type DocumentLinkOptions struct {
	resolveProvider *bool
}

func NewDocumentLinkOptions(resolveProvider bool) *DocumentLinkOptions {
	return &DocumentLinkOptions{resolveProvider: &resolveProvider}
}

func (x *DocumentLinkOptions) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentLinkOptions) HashCode() int32       { return dataHash(x) }
func (x *DocumentLinkOptions) String() string        { return dataString(x) }

// CodeLensOptions configures textDocument/codeLens.
type CodeLensOptions struct {
	resolveProvider *bool
}

func NewCodeLensOptions(resolveProvider bool) *CodeLensOptions {
	return &CodeLensOptions{resolveProvider: &resolveProvider}
}

func (x *CodeLensOptions) Equals(other any) bool { return dataEquals(x, other) }
func (x *CodeLensOptions) HashCode() int32       { return dataHash(x) }
func (x *CodeLensOptions) String() string        { return dataString(x) }

// CompletionOptions configures textDocument/completion.
type CompletionOptions struct {
	resolveProvider   *bool
	triggerCharacters []string
}

func NewCompletionOptions(resolveProvider bool, triggerCharacters []string) *CompletionOptions {
	return &CompletionOptions{resolveProvider: &resolveProvider, triggerCharacters: nonNull(triggerCharacters)}
}

func (x *CompletionOptions) Equals(other any) bool { return dataEquals(x, other) }
func (x *CompletionOptions) HashCode() int32       { return dataHash(x) }
func (x *CompletionOptions) String() string        { return dataString(x) }

// SignatureHelpOptions configures textDocument/signatureHelp.
type SignatureHelpOptions struct {
	triggerCharacters   []string
	retriggerCharacters []string
}

func NewSignatureHelpOptions(triggerCharacters []string, retriggerCharacters []string) *SignatureHelpOptions {
	return &SignatureHelpOptions{triggerCharacters: nonNull(triggerCharacters), retriggerCharacters: nonNull(retriggerCharacters)}
}

func (x *SignatureHelpOptions) Equals(other any) bool { return dataEquals(x, other) }
func (x *SignatureHelpOptions) HashCode() int32       { return dataHash(x) }
func (x *SignatureHelpOptions) String() string        { return dataString(x) }

// RenameOptions configures textDocument/rename.
type RenameOptions struct {
	prepareProvider *bool
}

func NewRenameOptions(prepareProvider bool) *RenameOptions {
	return &RenameOptions{prepareProvider: &prepareProvider}
}

func (x *RenameOptions) Equals(other any) bool { return dataEquals(x, other) }
func (x *RenameOptions) HashCode() int32       { return dataHash(x) }
func (x *RenameOptions) String() string        { return dataString(x) }

// SemanticTokensLegend names the token types and modifiers by index.
type SemanticTokensLegend struct {
	tokenTypes     []string
	tokenModifiers []string
}

func NewSemanticTokensLegend(tokenTypes []string, tokenModifiers []string) *SemanticTokensLegend {
	return &SemanticTokensLegend{tokenTypes: nonNull(tokenTypes), tokenModifiers: nonNull(tokenModifiers)}
}

func (x *SemanticTokensLegend) Equals(other any) bool { return dataEquals(x, other) }
func (x *SemanticTokensLegend) HashCode() int32       { return dataHash(x) }
func (x *SemanticTokensLegend) String() string        { return dataString(x) }

// SemanticTokensWithRegistrationOptions configures textDocument/semanticTokens.
type SemanticTokensWithRegistrationOptions struct {
	legend *SemanticTokensLegend
	full   *bool
}

func NewSemanticTokensWithRegistrationOptions(legend *SemanticTokensLegend, full bool) *SemanticTokensWithRegistrationOptions {
	return &SemanticTokensWithRegistrationOptions{legend: required(legend, "legend"), full: &full}
}

func (x *SemanticTokensWithRegistrationOptions) Equals(other any) bool { return dataEquals(x, other) }
func (x *SemanticTokensWithRegistrationOptions) HashCode() int32       { return dataHash(x) }
func (x *SemanticTokensWithRegistrationOptions) String() string        { return dataString(x) }

// ServerCapabilities lists what the server provides.
type ServerCapabilities struct {
	textDocumentSync           *TextDocumentSyncKindValue
	hoverProvider              *bool
	completionProvider         *CompletionOptions
	signatureHelpProvider      *SignatureHelpOptions
	definitionProvider         *bool
	referencesProvider         *bool
	documentHighlightProvider  *bool
	documentSymbolProvider     *bool
	codeActionProvider         *bool
	codeLensProvider           *CodeLensOptions
	documentFormattingProvider *bool
	renameProvider             *RenameOptions
	documentLinkProvider       *DocumentLinkOptions
	foldingRangeProvider       *bool
	linkedEditingRangeProvider *bool
	semanticTokensProvider     *SemanticTokensWithRegistrationOptions
	inlayHintProvider          *bool
}

func NewServerCapabilities() *ServerCapabilities {
	return &ServerCapabilities{}
}

func (x *ServerCapabilities) SetTextDocumentSync(textDocumentSync TextDocumentSyncKindValue)                          { x.textDocumentSync = &textDocumentSync }
func (x *ServerCapabilities) SetHoverProvider(hoverProvider bool)                                                     { x.hoverProvider = &hoverProvider }
func (x *ServerCapabilities) SetCompletionProvider(completionProvider *CompletionOptions)                             { x.completionProvider = completionProvider }
func (x *ServerCapabilities) SetSignatureHelpProvider(signatureHelpProvider *SignatureHelpOptions)                    { x.signatureHelpProvider = signatureHelpProvider }
func (x *ServerCapabilities) SetDefinitionProvider(definitionProvider bool)                                           { x.definitionProvider = &definitionProvider }
func (x *ServerCapabilities) SetReferencesProvider(referencesProvider bool)                                           { x.referencesProvider = &referencesProvider }
func (x *ServerCapabilities) SetDocumentHighlightProvider(documentHighlightProvider bool)                             { x.documentHighlightProvider = &documentHighlightProvider }
func (x *ServerCapabilities) SetDocumentSymbolProvider(documentSymbolProvider bool)                                   { x.documentSymbolProvider = &documentSymbolProvider }
func (x *ServerCapabilities) SetCodeActionProvider(codeActionProvider bool)                                           { x.codeActionProvider = &codeActionProvider }
func (x *ServerCapabilities) SetCodeLensProvider(codeLensProvider *CodeLensOptions)                                   { x.codeLensProvider = codeLensProvider }
func (x *ServerCapabilities) SetDocumentFormattingProvider(documentFormattingProvider bool)                           { x.documentFormattingProvider = &documentFormattingProvider }
func (x *ServerCapabilities) SetRenameProvider(renameProvider *RenameOptions)                                         { x.renameProvider = renameProvider }
func (x *ServerCapabilities) SetDocumentLinkProvider(documentLinkProvider *DocumentLinkOptions)                       { x.documentLinkProvider = documentLinkProvider }
func (x *ServerCapabilities) SetFoldingRangeProvider(foldingRangeProvider bool)                                       { x.foldingRangeProvider = &foldingRangeProvider }
func (x *ServerCapabilities) SetLinkedEditingRangeProvider(linkedEditingRangeProvider bool)                           { x.linkedEditingRangeProvider = &linkedEditingRangeProvider }
func (x *ServerCapabilities) SetSemanticTokensProvider(semanticTokensProvider *SemanticTokensWithRegistrationOptions) { x.semanticTokensProvider = semanticTokensProvider }
func (x *ServerCapabilities) SetInlayHintProvider(inlayHintProvider bool)                                             { x.inlayHintProvider = &inlayHintProvider }

func (x *ServerCapabilities) Equals(other any) bool { return dataEquals(x, other) }
func (x *ServerCapabilities) HashCode() int32       { return dataHash(x) }
func (x *ServerCapabilities) String() string        { return dataString(x) }

// DidOpenTextDocumentParams is the parameter of textDocument/didOpen.
type DidOpenTextDocumentParams struct {
	textDocument *TextDocumentItem
}

func (x *DidOpenTextDocumentParams) GetTextDocument() *TextDocumentItem { return x.textDocument }

func (x *DidOpenTextDocumentParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DidOpenTextDocumentParams) HashCode() int32       { return dataHash(x) }
func (x *DidOpenTextDocumentParams) String() string        { return dataString(x) }

// DidChangeTextDocumentParams is the parameter of textDocument/didChange.
type DidChangeTextDocumentParams struct {
	textDocument   *VersionedTextDocumentIdentifier
	contentChanges []*TextDocumentContentChangeEvent
}

func (x *DidChangeTextDocumentParams) GetTextDocument() *VersionedTextDocumentIdentifier    { return x.textDocument }
func (x *DidChangeTextDocumentParams) GetContentChanges() []*TextDocumentContentChangeEvent { return x.contentChanges }

func (x *DidChangeTextDocumentParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DidChangeTextDocumentParams) HashCode() int32       { return dataHash(x) }
func (x *DidChangeTextDocumentParams) String() string        { return dataString(x) }

// DidCloseTextDocumentParams is the parameter of textDocument/didClose.
type DidCloseTextDocumentParams struct {
	textDocument *TextDocumentIdentifier
}

func (x *DidCloseTextDocumentParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }

func (x *DidCloseTextDocumentParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DidCloseTextDocumentParams) HashCode() int32       { return dataHash(x) }
func (x *DidCloseTextDocumentParams) String() string        { return dataString(x) }

// DidSaveTextDocumentParams is the parameter of textDocument/didSave.
type DidSaveTextDocumentParams struct {
	textDocument *TextDocumentIdentifier
	text         *string
}

func (x *DidSaveTextDocumentParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DidSaveTextDocumentParams) HashCode() int32       { return dataHash(x) }
func (x *DidSaveTextDocumentParams) String() string        { return dataString(x) }

// DidChangeConfigurationParams is the parameter of workspace/didChangeConfiguration.
type DidChangeConfigurationParams struct {
	settings json.RawMessage
}

func (x *DidChangeConfigurationParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DidChangeConfigurationParams) HashCode() int32       { return dataHash(x) }
func (x *DidChangeConfigurationParams) String() string        { return dataString(x) }

// FileEvent is one change of a watched file.
type FileEvent struct {
	uri   string
	type_ FileChangeType
}

func (x *FileEvent) Equals(other any) bool { return dataEquals(x, other) }
func (x *FileEvent) HashCode() int32       { return dataHash(x) }
func (x *FileEvent) String() string        { return dataString(x) }

// DidChangeWatchedFilesParams is the parameter of workspace/didChangeWatchedFiles.
type DidChangeWatchedFilesParams struct {
	changes []*FileEvent
}

func (x *DidChangeWatchedFilesParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DidChangeWatchedFilesParams) HashCode() int32       { return dataHash(x) }
func (x *DidChangeWatchedFilesParams) String() string        { return dataString(x) }

// DiagnosticRelatedInformation points at code related to a diagnostic.
type DiagnosticRelatedInformation struct {
	location *Location
	message  string
}

func (x *DiagnosticRelatedInformation) Equals(other any) bool { return dataEquals(x, other) }
func (x *DiagnosticRelatedInformation) HashCode() int32       { return dataHash(x) }
func (x *DiagnosticRelatedInformation) String() string        { return dataString(x) }

// DiagnosticCodeDescription links to a description of a diagnostic code.
type DiagnosticCodeDescription struct {
	href string
}

func (x *DiagnosticCodeDescription) Equals(other any) bool { return dataEquals(x, other) }
func (x *DiagnosticCodeDescription) HashCode() int32       { return dataHash(x) }
func (x *DiagnosticCodeDescription) String() string        { return dataString(x) }

// Diagnostic is an error, a warning or another remark about a range.
type Diagnostic struct {
	range_             *Range
	severity           DiagnosticSeverity
	code               *Either[string, int]
	codeDescription    *DiagnosticCodeDescription
	source             *string
	message            string
	tags               []DiagnosticTag
	relatedInformation []*DiagnosticRelatedInformation
	data               any
}

func NewDiagnostic(range_ *Range, message string, severity DiagnosticSeverity, source string) *Diagnostic {
	return &Diagnostic{range_: required(range_, "range"), message: message, severity: severity, source: &source}
}

func (x *Diagnostic) Equals(other any) bool { return dataEquals(x, other) }
func (x *Diagnostic) HashCode() int32       { return dataHash(x) }
func (x *Diagnostic) String() string        { return dataString(x) }

// PublishDiagnosticsParams is the parameter of textDocument/publishDiagnostics.
type PublishDiagnosticsParams struct {
	uri         string
	diagnostics []*Diagnostic
	version     *int
}

func NewPublishDiagnosticsParams(uri string, diagnostics []*Diagnostic) *PublishDiagnosticsParams {
	return &PublishDiagnosticsParams{uri: uri, diagnostics: nonNull(diagnostics)}
}

func (x *PublishDiagnosticsParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *PublishDiagnosticsParams) HashCode() int32       { return dataHash(x) }
func (x *PublishDiagnosticsParams) String() string        { return dataString(x) }

// DocumentDiagnosticParams is the parameter of textDocument/diagnostic.
type DocumentDiagnosticParams struct {
	textDocument       *TextDocumentIdentifier
	identifier         *string
	previousResultId   *string
	workDoneToken      *Either[string, int]
	partialResultToken *Either[string, int]
}

func (x *DocumentDiagnosticParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }

func (x *DocumentDiagnosticParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentDiagnosticParams) HashCode() int32       { return dataHash(x) }
func (x *DocumentDiagnosticParams) String() string        { return dataString(x) }

// DocumentSymbolParams is the parameter of textDocument/documentSymbol.
type DocumentSymbolParams struct {
	textDocument       *TextDocumentIdentifier
	workDoneToken      *Either[string, int]
	partialResultToken *Either[string, int]
}

func (x *DocumentSymbolParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }

func (x *DocumentSymbolParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentSymbolParams) HashCode() int32       { return dataHash(x) }
func (x *DocumentSymbolParams) String() string        { return dataString(x) }

// DocumentSymbol is a hierarchical symbol of a document.
type DocumentSymbol struct {
	name           string
	kind           SymbolKind
	range_         *Range
	selectionRange *Range
	detail         *string
	tags           []SymbolTag
	deprecated     *bool
	children       []*DocumentSymbol
}

func NewDocumentSymbol(name string, kind SymbolKind, range_ *Range, selectionRange *Range, detail rt.Option[string], children []*DocumentSymbol) *DocumentSymbol {
	return &DocumentSymbol{name: name, kind: kind, range_: required(range_, "range"), selectionRange: required(selectionRange, "selectionRange"), detail: optionPointer(detail), children: nonNull(children)}
}

func (x *DocumentSymbol) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentSymbol) HashCode() int32       { return dataHash(x) }
func (x *DocumentSymbol) String() string        { return dataString(x) }

// SymbolInformation is the deprecated flat form of DocumentSymbol.
type SymbolInformation struct {
	name          string
	kind          SymbolKind
	tags          []SymbolTag
	deprecated    *bool
	location      *Location
	containerName *string
}

func (x *SymbolInformation) Equals(other any) bool { return dataEquals(x, other) }
func (x *SymbolInformation) HashCode() int32       { return dataHash(x) }
func (x *SymbolInformation) String() string        { return dataString(x) }

// DefinitionParams is the parameter of textDocument/definition.
type DefinitionParams struct {
	partialResultToken *Either[string, int]
	workDoneToken      *Either[string, int]
	textDocument       *TextDocumentIdentifier
	position           *Position
}

func (x *DefinitionParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *DefinitionParams) GetPosition() *Position                   { return x.position }

func (x *DefinitionParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DefinitionParams) HashCode() int32       { return dataHash(x) }
func (x *DefinitionParams) String() string        { return dataString(x) }

// LocationLink links an origin range to a target.
type LocationLink struct {
	originSelectionRange *Range
	targetUri            string
	targetRange          *Range
	targetSelectionRange *Range
}

func NewLocationLink(targetUri string, targetRange *Range, targetSelectionRange *Range, originSelectionRange *Range) *LocationLink {
	return &LocationLink{targetUri: targetUri, targetRange: required(targetRange, "targetRange"), targetSelectionRange: required(targetSelectionRange, "targetSelectionRange"), originSelectionRange: originSelectionRange}
}

func (x *LocationLink) GetTargetUri() string            { return x.targetUri }
func (x *LocationLink) GetTargetSelectionRange() *Range { return x.targetSelectionRange }

func (x *LocationLink) Equals(other any) bool { return dataEquals(x, other) }
func (x *LocationLink) HashCode() int32       { return dataHash(x) }
func (x *LocationLink) String() string        { return dataString(x) }

// HoverParams is the parameter of textDocument/hover.
type HoverParams struct {
	workDoneToken *Either[string, int]
	textDocument  *TextDocumentIdentifier
	position      *Position
}

func (x *HoverParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *HoverParams) GetPosition() *Position                   { return x.position }

func (x *HoverParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *HoverParams) HashCode() int32       { return dataHash(x) }
func (x *HoverParams) String() string        { return dataString(x) }

// Hover is the result of textDocument/hover.
type Hover struct {
	contents *MarkupContent
	range_   *Range
}

func NewHover(contents *MarkupContent, range_ *Range) *Hover {
	return &Hover{contents: required(contents, "contents"), range_: range_}
}

func (x *Hover) Equals(other any) bool { return dataEquals(x, other) }
func (x *Hover) HashCode() int32       { return dataHash(x) }
func (x *Hover) String() string        { return dataString(x) }

// FoldingRangeRequestParams is the parameter of textDocument/foldingRange.
type FoldingRangeRequestParams struct {
	textDocument       *TextDocumentIdentifier
	workDoneToken      *Either[string, int]
	partialResultToken *Either[string, int]
}

func (x *FoldingRangeRequestParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }

func (x *FoldingRangeRequestParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *FoldingRangeRequestParams) HashCode() int32       { return dataHash(x) }
func (x *FoldingRangeRequestParams) String() string        { return dataString(x) }

// FoldingRange is a range that can be folded.
type FoldingRange struct {
	startLine      int
	endLine        int
	startCharacter *int
	endCharacter   *int
	kind           *string
	collapsedText  *string
}

func NewFoldingRange(startLine int, endLine int) *FoldingRange {
	return &FoldingRange{startLine: startLine, endLine: endLine}
}

func (x *FoldingRange) SetStartCharacter(startCharacter int) { x.startCharacter = &startCharacter }
func (x *FoldingRange) SetEndCharacter(endCharacter int)     { x.endCharacter = &endCharacter }
func (x *FoldingRange) SetKind(kind string)                  { x.kind = &kind }

func (x *FoldingRange) Equals(other any) bool { return dataEquals(x, other) }
func (x *FoldingRange) HashCode() int32       { return dataHash(x) }
func (x *FoldingRange) String() string        { return dataString(x) }

// SemanticTokensParams is the parameter of textDocument/semanticTokens/full.
type SemanticTokensParams struct {
	textDocument       *TextDocumentIdentifier
	workDoneToken      *Either[string, int]
	partialResultToken *Either[string, int]
}

func (x *SemanticTokensParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }

func (x *SemanticTokensParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *SemanticTokensParams) HashCode() int32       { return dataHash(x) }
func (x *SemanticTokensParams) String() string        { return dataString(x) }

// SemanticTokens holds the encoded tokens, five integers for each.
type SemanticTokens struct {
	resultId *string
	data     []int
}

func NewSemanticTokens(data []int) *SemanticTokens {
	return &SemanticTokens{data: nonNull(data)}
}

func (x *SemanticTokens) Equals(other any) bool { return dataEquals(x, other) }
func (x *SemanticTokens) HashCode() int32       { return dataHash(x) }
func (x *SemanticTokens) String() string        { return dataString(x) }

// InlayHintParams is the parameter of textDocument/inlayHint.
type InlayHintParams struct {
	workDoneToken *Either[string, int]
	textDocument  *TextDocumentIdentifier
	range_        *Range
}

func (x *InlayHintParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *InlayHintParams) GetRange() *Range                         { return x.range_ }

func (x *InlayHintParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *InlayHintParams) HashCode() int32       { return dataHash(x) }
func (x *InlayHintParams) String() string        { return dataString(x) }

// InlayHintLabelPart is one part of an inlay hint label.
type InlayHintLabelPart struct {
	value    string
	tooltip  *Either[string, *MarkupContent]
	location *Location
	command  *Command
}

func NewInlayHintLabelPart(value string) *InlayHintLabelPart {
	return &InlayHintLabelPart{value: value}
}

func (x *InlayHintLabelPart) SetTooltip(tooltip rt.Either[string, *MarkupContent]) { x.tooltip = eitherOf(tooltip) }
func (x *InlayHintLabelPart) SetLocation(location *Location)                       { x.location = location }

func (x *InlayHintLabelPart) Equals(other any) bool { return dataEquals(x, other) }
func (x *InlayHintLabelPart) HashCode() int32       { return dataHash(x) }
func (x *InlayHintLabelPart) String() string        { return dataString(x) }

// InlayHint is a hint shown between characters of the source.
type InlayHint struct {
	position     *Position
	label        *Either[string, []*InlayHintLabelPart]
	kind         InlayHintKind
	textEdits    []*TextEdit
	tooltip      *Either[string, *MarkupContent]
	paddingLeft  *bool
	paddingRight *bool
	data         any
}

func NewInlayHint(position *Position, label rt.Either[string, []*InlayHintLabelPart]) *InlayHint {
	return &InlayHint{position: required(position, "position"), label: eitherOf(label)}
}

func (x *InlayHint) GetPosition() *Position { return x.position }

func (x *InlayHint) SetKind(kind InlayHintKind)        { x.kind = kind }
func (x *InlayHint) SetPaddingLeft(paddingLeft bool)   { x.paddingLeft = &paddingLeft }
func (x *InlayHint) SetPaddingRight(paddingRight bool) { x.paddingRight = &paddingRight }

func (x *InlayHint) Equals(other any) bool { return dataEquals(x, other) }
func (x *InlayHint) HashCode() int32       { return dataHash(x) }
func (x *InlayHint) String() string        { return dataString(x) }

// CodeLensParams is the parameter of textDocument/codeLens.
type CodeLensParams struct {
	textDocument       *TextDocumentIdentifier
	workDoneToken      *Either[string, int]
	partialResultToken *Either[string, int]
}

func (x *CodeLensParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }

func (x *CodeLensParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *CodeLensParams) HashCode() int32       { return dataHash(x) }
func (x *CodeLensParams) String() string        { return dataString(x) }

// CodeLens is a command shown next to source text.
type CodeLens struct {
	range_  *Range
	command *Command
	data    any
}

func NewCodeLens(range_ *Range, command *Command, data any) *CodeLens {
	return &CodeLens{range_: required(range_, "range"), command: command, data: data}
}

func (x *CodeLens) Equals(other any) bool { return dataEquals(x, other) }
func (x *CodeLens) HashCode() int32       { return dataHash(x) }
func (x *CodeLens) String() string        { return dataString(x) }

// SignatureHelpContext says how signature help was triggered.
type SignatureHelpContext struct {
	triggerKind         SignatureHelpTriggerKind
	triggerCharacter    *string
	isRetrigger         bool
	activeSignatureHelp *SignatureHelp
}

func (x *SignatureHelpContext) IsRetrigger() bool                      { return x.isRetrigger }
func (x *SignatureHelpContext) GetActiveSignatureHelp() *SignatureHelp { return x.activeSignatureHelp }

func (x *SignatureHelpContext) Equals(other any) bool { return dataEquals(x, other) }
func (x *SignatureHelpContext) HashCode() int32       { return dataHash(x) }
func (x *SignatureHelpContext) String() string        { return dataString(x) }

// SignatureHelpParams is the parameter of textDocument/signatureHelp.
type SignatureHelpParams struct {
	context       *SignatureHelpContext
	workDoneToken *Either[string, int]
	textDocument  *TextDocumentIdentifier
	position      *Position
}

func (x *SignatureHelpParams) GetContext() *SignatureHelpContext        { return x.context }
func (x *SignatureHelpParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *SignatureHelpParams) GetPosition() *Position                   { return x.position }

func (x *SignatureHelpParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *SignatureHelpParams) HashCode() int32       { return dataHash(x) }
func (x *SignatureHelpParams) String() string        { return dataString(x) }

// ParameterInformation is a parameter of a signature; the label is a text or its [start, end) offsets.
type ParameterInformation struct {
	label         *Either[string, rt.Tuple2[int, int]]
	documentation *Either[string, *MarkupContent]
}

func NewParameterInformation() *ParameterInformation {
	return &ParameterInformation{}
}

func (x *ParameterInformation) SetLabel(label rt.Either[string, rt.Tuple2[int, int]])            { x.label = eitherOf(label) }
func (x *ParameterInformation) SetDocumentation(documentation rt.Either[string, *MarkupContent]) { x.documentation = eitherOf(documentation) }

func (x *ParameterInformation) Equals(other any) bool { return dataEquals(x, other) }
func (x *ParameterInformation) HashCode() int32       { return dataHash(x) }
func (x *ParameterInformation) String() string        { return dataString(x) }

// SignatureInformation is the signature of something callable.
type SignatureInformation struct {
	label           string
	documentation   *Either[string, *MarkupContent]
	parameters      []*ParameterInformation
	activeParameter *int
}

func NewSignatureInformation(label string) *SignatureInformation {
	return &SignatureInformation{label: label}
}

func (x *SignatureInformation) SetDocumentation(documentation rt.Either[string, *MarkupContent]) { x.documentation = eitherOf(documentation) }
func (x *SignatureInformation) SetParameters(parameters []*ParameterInformation)                 { x.parameters = nonNull(parameters) }
func (x *SignatureInformation) SetActiveParameter(activeParameter int)                           { x.activeParameter = &activeParameter }

func (x *SignatureInformation) Equals(other any) bool { return dataEquals(x, other) }
func (x *SignatureInformation) HashCode() int32       { return dataHash(x) }
func (x *SignatureInformation) String() string        { return dataString(x) }

// SignatureHelp is the result of textDocument/signatureHelp.
type SignatureHelp struct {
	signatures      []*SignatureInformation
	activeSignature *int
	activeParameter *int
}

func NewSignatureHelp(signatures []*SignatureInformation, activeSignature int, activeParameter int) *SignatureHelp {
	return &SignatureHelp{signatures: nonNull(signatures), activeSignature: &activeSignature, activeParameter: &activeParameter}
}

func (x *SignatureHelp) GetSignatures() []*SignatureInformation { return x.signatures }
// GetActiveSignature unboxes the nullable Integer: null is a NullPointerException, as at the Scala call site.
func (x *SignatureHelp) GetActiveSignature() int { return unbox(x.activeSignature) }

func (x *SignatureHelp) SetActiveSignature(activeSignature int) { x.activeSignature = &activeSignature }

func (x *SignatureHelp) Equals(other any) bool { return dataEquals(x, other) }
func (x *SignatureHelp) HashCode() int32       { return dataHash(x) }
func (x *SignatureHelp) String() string        { return dataString(x) }

// ReferenceContext configures a reference search.
type ReferenceContext struct {
	includeDeclaration bool
}

func (x *ReferenceContext) IsIncludeDeclaration() bool { return x.includeDeclaration }

func (x *ReferenceContext) Equals(other any) bool { return dataEquals(x, other) }
func (x *ReferenceContext) HashCode() int32       { return dataHash(x) }
func (x *ReferenceContext) String() string        { return dataString(x) }

// ReferenceParams is the parameter of textDocument/references.
type ReferenceParams struct {
	context            *ReferenceContext
	partialResultToken *Either[string, int]
	workDoneToken      *Either[string, int]
	textDocument       *TextDocumentIdentifier
	position           *Position
}

func (x *ReferenceParams) GetContext() *ReferenceContext            { return x.context }
func (x *ReferenceParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *ReferenceParams) GetPosition() *Position                   { return x.position }

func (x *ReferenceParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *ReferenceParams) HashCode() int32       { return dataHash(x) }
func (x *ReferenceParams) String() string        { return dataString(x) }

// PrepareRenameParams is the parameter of textDocument/prepareRename.
type PrepareRenameParams struct {
	workDoneToken *Either[string, int]
	textDocument  *TextDocumentIdentifier
	position      *Position
}

func (x *PrepareRenameParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *PrepareRenameParams) GetPosition() *Position                   { return x.position }

func (x *PrepareRenameParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *PrepareRenameParams) HashCode() int32       { return dataHash(x) }
func (x *PrepareRenameParams) String() string        { return dataString(x) }

// PrepareRenameResult is the range and text to rename.
type PrepareRenameResult struct {
	range_      *Range
	placeholder string
}

func (x *PrepareRenameResult) Equals(other any) bool { return dataEquals(x, other) }
func (x *PrepareRenameResult) HashCode() int32       { return dataHash(x) }
func (x *PrepareRenameResult) String() string        { return dataString(x) }

// PrepareRenameDefaultBehavior lets the client determine the range to rename.
type PrepareRenameDefaultBehavior struct {
	defaultBehavior bool
}

func (x *PrepareRenameDefaultBehavior) Equals(other any) bool { return dataEquals(x, other) }
func (x *PrepareRenameDefaultBehavior) HashCode() int32       { return dataHash(x) }
func (x *PrepareRenameDefaultBehavior) String() string        { return dataString(x) }

// RenameParams is the parameter of textDocument/rename.
type RenameParams struct {
	newName       string
	workDoneToken *Either[string, int]
	textDocument  *TextDocumentIdentifier
	position      *Position
}

func (x *RenameParams) GetNewName() string                       { return x.newName }
func (x *RenameParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *RenameParams) GetPosition() *Position                   { return x.position }

func (x *RenameParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *RenameParams) HashCode() int32       { return dataHash(x) }
func (x *RenameParams) String() string        { return dataString(x) }

// DocumentHighlightParams is the parameter of textDocument/documentHighlight.
type DocumentHighlightParams struct {
	partialResultToken *Either[string, int]
	workDoneToken      *Either[string, int]
	textDocument       *TextDocumentIdentifier
	position           *Position
}

func (x *DocumentHighlightParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *DocumentHighlightParams) GetPosition() *Position                   { return x.position }

func (x *DocumentHighlightParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentHighlightParams) HashCode() int32       { return dataHash(x) }
func (x *DocumentHighlightParams) String() string        { return dataString(x) }

// DocumentHighlight is a highlighted range of a document.
type DocumentHighlight struct {
	range_ *Range
	kind   DocumentHighlightKindValue
}

func NewDocumentHighlight(range_ *Range, kind DocumentHighlightKindValue) *DocumentHighlight {
	return &DocumentHighlight{range_: required(range_, "range"), kind: kind}
}

func (x *DocumentHighlight) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentHighlight) HashCode() int32       { return dataHash(x) }
func (x *DocumentHighlight) String() string        { return dataString(x) }

// DocumentLinkParams is the parameter of textDocument/documentLink.
type DocumentLinkParams struct {
	textDocument       *TextDocumentIdentifier
	workDoneToken      *Either[string, int]
	partialResultToken *Either[string, int]
}

func (x *DocumentLinkParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }

func (x *DocumentLinkParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentLinkParams) HashCode() int32       { return dataHash(x) }
func (x *DocumentLinkParams) String() string        { return dataString(x) }

// DocumentLink is a range that links to a resource.
type DocumentLink struct {
	range_  *Range
	target  *string
	tooltip *string
	data    any
}

func NewDocumentLink(range_ *Range, target string) *DocumentLink {
	return &DocumentLink{range_: required(range_, "range"), target: &target}
}

func (x *DocumentLink) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentLink) HashCode() int32       { return dataHash(x) }
func (x *DocumentLink) String() string        { return dataString(x) }

// CompletionContext says how completion was triggered.
type CompletionContext struct {
	triggerKind      CompletionTriggerKind
	triggerCharacter *string
}

func (x *CompletionContext) GetTriggerCharacter() *string { return x.triggerCharacter }

func (x *CompletionContext) Equals(other any) bool { return dataEquals(x, other) }
func (x *CompletionContext) HashCode() int32       { return dataHash(x) }
func (x *CompletionContext) String() string        { return dataString(x) }

// CompletionParams is the parameter of textDocument/completion.
type CompletionParams struct {
	context            *CompletionContext
	partialResultToken *Either[string, int]
	workDoneToken      *Either[string, int]
	textDocument       *TextDocumentIdentifier
	position           *Position
}

func (x *CompletionParams) GetContext() *CompletionContext           { return x.context }
func (x *CompletionParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *CompletionParams) GetPosition() *Position                   { return x.position }

func (x *CompletionParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *CompletionParams) HashCode() int32       { return dataHash(x) }
func (x *CompletionParams) String() string        { return dataString(x) }

// CompletionItemLabelDetails is shown next to the label of a completion item.
type CompletionItemLabelDetails struct {
	detail      *string
	description *string
}

func NewCompletionItemLabelDetails() *CompletionItemLabelDetails {
	return &CompletionItemLabelDetails{}
}

func (x *CompletionItemLabelDetails) SetDetail(detail string)           { x.detail = &detail }
func (x *CompletionItemLabelDetails) SetDescription(description string) { x.description = &description }

func (x *CompletionItemLabelDetails) Equals(other any) bool { return dataEquals(x, other) }
func (x *CompletionItemLabelDetails) HashCode() int32       { return dataHash(x) }
func (x *CompletionItemLabelDetails) String() string        { return dataString(x) }

// CompletionItem is one completion proposal.
type CompletionItem struct {
	label            string
	labelDetails     *CompletionItemLabelDetails
	kind             CompletionItemKind
	tags             []CompletionItemTag
	detail           *string
	documentation    *Either[string, *MarkupContent]
	sortText         *string
	insertText       *string
	insertTextFormat InsertTextFormat
}

func NewCompletionItem(label string) *CompletionItem {
	return &CompletionItem{label: label}
}

func (x *CompletionItem) SetLabelDetails(labelDetails *CompletionItemLabelDetails)         { x.labelDetails = labelDetails }
func (x *CompletionItem) SetKind(kind CompletionItemKind)                                  { x.kind = kind }
func (x *CompletionItem) SetTags(tags []CompletionItemTag)                                 { x.tags = nonNull(tags) }
func (x *CompletionItem) SetDetail(detail string)                                          { x.detail = &detail }
func (x *CompletionItem) SetDocumentation(documentation rt.Either[string, *MarkupContent]) { x.documentation = eitherOf(documentation) }
func (x *CompletionItem) SetSortText(sortText string)                                      { x.sortText = &sortText }
func (x *CompletionItem) SetInsertText(insertText string)                                  { x.insertText = &insertText }
func (x *CompletionItem) SetInsertTextFormat(insertTextFormat InsertTextFormat)            { x.insertTextFormat = insertTextFormat }

func (x *CompletionItem) Equals(other any) bool { return dataEquals(x, other) }
func (x *CompletionItem) HashCode() int32       { return dataHash(x) }
func (x *CompletionItem) String() string        { return dataString(x) }

// CompletionList is a possibly incomplete list of completion items.
type CompletionList struct {
	isIncomplete bool
	items        []*CompletionItem
}

func (x *CompletionList) Equals(other any) bool { return dataEquals(x, other) }
func (x *CompletionList) HashCode() int32       { return dataHash(x) }
func (x *CompletionList) String() string        { return dataString(x) }

// CodeActionContext says for what code actions are requested.
type CodeActionContext struct {
	diagnostics []*Diagnostic
	only        []string
	triggerKind CodeActionTriggerKind
}

func (x *CodeActionContext) Equals(other any) bool { return dataEquals(x, other) }
func (x *CodeActionContext) HashCode() int32       { return dataHash(x) }
func (x *CodeActionContext) String() string        { return dataString(x) }

// CodeActionParams is the parameter of textDocument/codeAction.
type CodeActionParams struct {
	textDocument       *TextDocumentIdentifier
	range_             *Range
	context            *CodeActionContext
	workDoneToken      *Either[string, int]
	partialResultToken *Either[string, int]
}

func (x *CodeActionParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *CodeActionParams) HashCode() int32       { return dataHash(x) }
func (x *CodeActionParams) String() string        { return dataString(x) }

// CodeActionDisabled says why a code action cannot be applied.
type CodeActionDisabled struct {
	reason string
}

func (x *CodeActionDisabled) Equals(other any) bool { return dataEquals(x, other) }
func (x *CodeActionDisabled) HashCode() int32       { return dataHash(x) }
func (x *CodeActionDisabled) String() string        { return dataString(x) }

// CodeAction is a change that can be performed in code.
type CodeAction struct {
	title       string
	kind        *string
	diagnostics []*Diagnostic
	isPreferred *bool
	disabled    *CodeActionDisabled
	edit        *WorkspaceEdit
	command     *Command
	data        any
}

func (x *CodeAction) Equals(other any) bool { return dataEquals(x, other) }
func (x *CodeAction) HashCode() int32       { return dataHash(x) }
func (x *CodeAction) String() string        { return dataString(x) }

// DocumentFormattingParams is the parameter of textDocument/formatting.
type DocumentFormattingParams struct {
	workDoneToken *Either[string, int]
	textDocument  *TextDocumentIdentifier
	options       json.RawMessage
}

func (x *DocumentFormattingParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }

func (x *DocumentFormattingParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentFormattingParams) HashCode() int32       { return dataHash(x) }
func (x *DocumentFormattingParams) String() string        { return dataString(x) }

// LinkedEditingRangeParams is the parameter of textDocument/linkedEditingRange.
type LinkedEditingRangeParams struct {
	workDoneToken *Either[string, int]
	textDocument  *TextDocumentIdentifier
	position      *Position
}

func (x *LinkedEditingRangeParams) GetTextDocument() *TextDocumentIdentifier { return x.textDocument }
func (x *LinkedEditingRangeParams) GetPosition() *Position                   { return x.position }

func (x *LinkedEditingRangeParams) Equals(other any) bool { return dataEquals(x, other) }
func (x *LinkedEditingRangeParams) HashCode() int32       { return dataHash(x) }
func (x *LinkedEditingRangeParams) String() string        { return dataString(x) }

// LinkedEditingRanges lists ranges with identical content.
type LinkedEditingRanges struct {
	ranges      []*Range
	wordPattern *string
}

func NewLinkedEditingRanges(ranges []*Range) *LinkedEditingRanges {
	return &LinkedEditingRanges{ranges: nonNull(ranges)}
}

func (x *LinkedEditingRanges) Equals(other any) bool { return dataEquals(x, other) }
func (x *LinkedEditingRanges) HashCode() int32       { return dataHash(x) }
func (x *LinkedEditingRanges) String() string        { return dataString(x) }
