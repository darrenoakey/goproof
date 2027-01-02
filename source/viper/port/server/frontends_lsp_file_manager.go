// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/Manager.scala

package server

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
)

type Diagnostic struct {
	backendClassName rt.Option[string]
	position         *RangePosition
	message          string
	severity         lsp4j.DiagnosticSeverity
	cached           bool
	errorMsgPrefix   rt.Option[string]
}

func NewDiagnostic(backendClassName rt.Option[string], position *RangePosition, message string, severity lsp4j.DiagnosticSeverity, cached bool, errorMsgPrefix rt.Option[string]) *Diagnostic {
	return &Diagnostic{backendClassName, position, message, severity, cached, errorMsgPrefix}
}
func (*Diagnostic) Is_HasRangePositions()                 {}
func (*Diagnostic) Is_BelongsToFile()                     {}
func (d *Diagnostic) BackendClassName() rt.Option[string]   { return d.backendClassName }
func (d *Diagnostic) Position() *RangePosition              { return d.position }
func (d *Diagnostic) Message() string                       { return d.message }
func (d *Diagnostic) Severity() lsp4j.DiagnosticSeverity    { return d.severity }
func (d *Diagnostic) Cached() bool                          { return d.cached }
func (d *Diagnostic) ErrorMsgPrefix() rt.Option[string]     { return d.errorMsgPrefix }
func (*Diagnostic) ProductPrefix() string                 { return "Diagnostic" }
func (d *Diagnostic) ProductElements() []any {
	return []any{d.backendClassName, d.position, d.message, d.severity, d.cached, d.errorMsgPrefix}
}
func (d *Diagnostic) RangePositions() []*RangePosition { return []*RangePosition{d.position} }
func (d *Diagnostic) File() *rt.Path                   { return d.position.File() }

type Manager interface {
	Is_Manager()
	File() *PathInfo
	Content() *FileContent
	Coordinator() *ClientCoordinator
	Logger() *logging.Logger

	AddContainer(c AnyLspContainer)
	ResetContainers(first bool)

	GetCodeLens() []*lsp4j.CodeLens
	AddCodeLens(first bool, vs []*CodeLens)

	GetDiagnostic() []*lsp4j.Diagnostic
	AddDiagnostic(first bool, vs []*Diagnostic)
	ResetDiagnostics(first bool)

	GetDocumentSymbol() []*lsp4j.DocumentSymbol
	AddDocumentSymbol(first bool, vs []*DocumentSymbol)

	GetDocumentLink() []*lsp4j.DocumentLink

	GetFoldingRange() []*lsp4j.FoldingRange
	AddFoldingRange(first bool, vs []*FoldingRange)

	GetGotoDefinition(pos rt.Option[*LSPPosition], keyword rt.Option[rt.Tuple2[string, *LSPRange]]) []*lsp4j.LocationLink
	AddGotoDefinition(first bool, vs []*GotoDefinition)

	GetHoverHint(pos rt.Option[*LSPPosition], keyword rt.Option[rt.Tuple2[string, *LSPRange]]) []*lsp4j.Hover
	AddHoverHint(first bool, vs []*HoverHint)

	GetInlayHint() []*lsp4j.InlayHint
	AddInlayHint(first bool, vs []*InlayHint)

	GetSemanticHighlight() []*Lsp4jSemanticHighlight
	AddSemanticHighlight(first bool, vs []*SemanticHighlight)

	GetSignatureHelp(pos rt.Option[*LSPPosition], keyword rt.Option[rt.Tuple2[string, *LSPRange]]) []*lsp4j.SignatureInformation
	AddSignatureHelp(first bool, vs []*SignatureHelp_SignatureHelp)

	GetSuggestionScopeRange(pos *LSPPosition) []SuggestionScope
	AddSuggestionScopeRange(first bool, vs []*SuggestionScopeRange)

	GetCompletionProposal(scope SuggestionScope, pos rt.Option[*LSPPosition], char rune) []*lsp4j.CompletionItem
	AddCompletionProposal(first bool, vs []*CompletionProposal)
}

// ManagerBase holds the concrete member of trait Manager.
type ManagerBase struct {
	rt.SelfHolder
}

func (*ManagerBase) Is_Manager()             {}
func (b *ManagerBase) Logger() *logging.Logger { return b.Self().(Manager).Coordinator().Logger() }

// StandardManager stores and handles all aspects relating the the lsp features:
//   - CodeLens
//   - Diagnostic
//   - DocumentSymbol
//   - DocumentLink
//   - FoldingRange
//   - GotoDefinition
//   - HoverHint
//   - InlayHint
//   - SemanticHighlight
//   - SignatureHelp
//   - SuggestionScopeRange
//   - CompletionProposal
type StandardManager interface {
	Manager
	Is_StandardManager()
	HandleContentChange(range_ *LSPRange, text string)
	CodeLensContainer() *CodeLensContainer
	DiagnosticContainer() *DiagnosticContainer
	RemoveDiagnostics()
	DocumentSymbolContainer() *DocumentSymbolContainer
	FoldingRangeContainer() *FoldingRangeContainer
	GotoDefinitionContainer() *GotoDefinitionContainer
	HoverHintContainer() *HoverHintContainer
	InlayHintContainer() *InlayHintContainer
	SemanticHighlightContainer() *SemanticHighlightContainer
	SignatureHelpContainer() *SignatureHelpContainer
	SuggestionScopeRangeContainer() *SuggestionScopeRangeContainer
	CompletionProposalContainer() *CompletionProposalContainer
}

// The type members of trait StandardManager.
type (
	CodeLensContainer             = ArrayContainer[*CodeLens, *lsp4j.CodeLens]
	DiagnosticContainer           = ArrayContainer[*Diagnostic, *lsp4j.Diagnostic]
	DocumentSymbolContainer       = ArrayContainer[*DocumentSymbol, *lsp4j.DocumentSymbol]
	FoldingRangeContainer         = ArrayContainer[*FoldingRange, *lsp4j.FoldingRange]
	GotoDefinitionContainer       = RangeContainer[*GotoDefinition, *lsp4j.LocationLink]
	HoverHintContainer            = RangeContainer[*HoverHint, *lsp4j.Hover]
	InlayHintContainer            = ArrayContainer[*InlayHint, *lsp4j.InlayHint]
	SemanticHighlightContainer    = ArrayContainer[*SemanticHighlight, *Lsp4jSemanticHighlight]
	SignatureHelpContainer        = RangeContainer[*SignatureHelp_SignatureHelp, *lsp4j.SignatureInformation]
	SuggestionScopeRangeContainer = RangeContainer[*SuggestionScopeRange, SuggestionScope]
	CompletionProposalContainer   = SuggestableContainer[*CompletionProposal, *lsp4j.CompletionItem]
)

type StandardManagerBase struct {
	ManagerBase
	containers                    *rt.Buffer[AnyLspContainer]
	codeLensContainer             *CodeLensContainer
	diagnosticContainer           *DiagnosticContainer
	documentSymbolContainer       *DocumentSymbolContainer
	foldingRangeContainer         *FoldingRangeContainer
	gotoDefinitionContainer       *GotoDefinitionContainer
	hoverHintContainer            *HoverHintContainer
	inlayHintContainer            *InlayHintContainer
	semanticHighlightContainer    *SemanticHighlightContainer
	signatureHelpContainer        *SignatureHelpContainer
	suggestionScopeRangeContainer *SuggestionScopeRangeContainer
	completionProposalContainer   *CompletionProposalContainer
}

func (*StandardManagerBase) Is_StandardManager() {}

// InitStandardManager runs the trait body. InitSelf must have been called, and File, Content and Coordinator
// of the object must already be available.
func (b *StandardManagerBase) InitStandardManager() {
	coordinator := b.Self().(Manager).Coordinator()
	noUpdate := func() {}
	b.containers = rt.NewBuffer[AnyLspContainer]()

	// CodeLens
	refreshCodeLenses := noUpdate
	if client, ok := coordinator.Client().Unpack(); ok {
		refreshCodeLenses = func() { client.RefreshCodeLenses() }
	}
	b.codeLensContainer = NewLspContainer(CodeLensTranslator, refreshCodeLenses, false, StageArrayContainerObj.Default[*CodeLens]())
	b.containers.Append(b.codeLensContainer)

	// Diagnostic
	b.diagnosticContainer = NewLspContainer(DiagnosticTranslator, b.publishDiags, false, StageArrayContainerObj.Default[*Diagnostic]())
	// containers.addOne(diagnosticContainer)

	// DocumentSymbol
	b.documentSymbolContainer = NewLspContainer(DocumentSymbolTranslator, noUpdate, false, StageArrayContainerObj.Default[*DocumentSymbol]())
	b.containers.Append(b.documentSymbolContainer)

	// FoldingRange
	b.foldingRangeContainer = NewLspContainer(FoldingRangeTranslator, noUpdate, false, StageArrayContainerObj.Default[*FoldingRange]())
	b.containers.Append(b.foldingRangeContainer)

	// GotoDefinition
	b.gotoDefinitionContainer = NewLspContainer(GotoDefinitionTranslator, noUpdate, false, StageRangeContainerObj.Default[*GotoDefinition]())
	b.containers.Append(b.gotoDefinitionContainer)

	// HoverHint
	b.hoverHintContainer = NewLspContainer(HoverHintTranslator, noUpdate, false, StageRangeContainerObj.Default[*HoverHint]())
	b.containers.Append(b.hoverHintContainer)

	// InlayHint
	refreshInlayHints := noUpdate
	if client, ok := coordinator.Client().Unpack(); ok {
		refreshInlayHints = func() { client.RefreshInlayHints() }
	}
	b.inlayHintContainer = NewLspContainer(InlayHintTranslator, refreshInlayHints, false, StageArrayContainerObj.Default[*InlayHint]())
	b.containers.Append(b.inlayHintContainer)

	// SemanticHighlight
	refreshSemanticTokens := noUpdate
	if client, ok := coordinator.Client().Unpack(); ok {
		refreshSemanticTokens = func() { client.RefreshSemanticTokens() }
	}
	b.semanticHighlightContainer = NewLspContainer(SemanticHighlightTranslator, refreshSemanticTokens, false, StageArrayContainerObj.Default[*SemanticHighlight]())
	b.containers.Append(b.semanticHighlightContainer)

	// SignatureHelp
	b.signatureHelpContainer = NewLspContainer(SignatureHelpTranslator, noUpdate, false, StageRangeContainerObj.Default[*SignatureHelp_SignatureHelp]())
	b.containers.Append(b.signatureHelpContainer)

	// SuggestionScopeRange
	b.suggestionScopeRangeContainer = NewLspContainer(SuggestionScopeRangeTranslator, noUpdate, true, StageRangeContainerObj.Default[*SuggestionScopeRange]())
	b.containers.Append(b.suggestionScopeRangeContainer)

	// CompletionProposal
	b.completionProposalContainer = NewLspContainer(CompletionProposalTranslator, noUpdate, true, StageSuggestableContainerObj.Default[*CompletionProposal]())
	b.containers.Append(b.completionProposalContainer)
}

func (b *StandardManagerBase) AddContainer(c AnyLspContainer) { b.containers.Append(c) }
func (b *StandardManagerBase) ResetContainers(first bool) {
	for _, c := range b.containers.ToSeq() {
		c.Reset(first)
	}
}
func (b *StandardManagerBase) HandleContentChange(range_ *LSPRange, text string) {
	b.Self().(Manager).Content().HandleChange(range_, text)
	for _, c := range b.containers.ToSeq() {
		c.ResetModifiedFlag()
	}
	for _, c := range b.containers.ToSeq() {
		c.UpdatePositions(range_, text)
	}
}

// StandardManager_Add is the private generic method StandardManager.add.
func StandardManager_Add[C StageContainer[K, V, I], K any, V HasRangePositions, I, U any](c *LspContainer[C, K, V, I, U], first bool, vs []V) {
	for _, v := range vs {
		c.Receive(first, v)
	}
	c.OnUpdate()()
}

// CodeLens
func (b *StandardManagerBase) CodeLensContainer() *CodeLensContainer { return b.codeLensContainer }
func (b *StandardManagerBase) GetCodeLens() []*lsp4j.CodeLens {
	return b.codeLensContainer.Get(struct{}{}, b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddCodeLens(first bool, vs []*CodeLens) {
	StandardManager_Add(b.codeLensContainer, first, vs)
}

// Diagnostic
func (b *StandardManagerBase) DiagnosticContainer() *DiagnosticContainer { return b.diagnosticContainer }
func (b *StandardManagerBase) publishDiags() {
	self := b.Self().(Manager)
	diagnosticParams := lsp4j.NewPublishDiagnosticsParams(self.File().File_uri(), rt.Distinct(self.GetDiagnostic()))
	self.Coordinator().Client().Foreach(func(c IdeLanguageClient) { c.PublishDiagnostics(diagnosticParams) })
}
func (b *StandardManagerBase) GetDiagnostic() []*lsp4j.Diagnostic {
	return b.diagnosticContainer.Get(struct{}{}, b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddDiagnostic(first bool, vs []*Diagnostic) {
	StandardManager_Add(b.diagnosticContainer, first, vs)
}
func (b *StandardManagerBase) RemoveDiagnostics()          { b.diagnosticContainer.ResetAll() }
func (b *StandardManagerBase) ResetDiagnostics(first bool) { b.diagnosticContainer.Reset(first) }

// DocumentSymbol
func (b *StandardManagerBase) DocumentSymbolContainer() *DocumentSymbolContainer {
	return b.documentSymbolContainer
}
func (b *StandardManagerBase) GetDocumentSymbol() []*lsp4j.DocumentSymbol {
	return b.documentSymbolContainer.Get(struct{}{}, b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddDocumentSymbol(first bool, vs []*DocumentSymbol) {
	StandardManager_Add(b.documentSymbolContainer, first, vs)
}

// DocumentLink
func (b *StandardManagerBase) GetDocumentLink() []*lsp4j.DocumentLink {
	symbols := b.documentSymbolContainer.All(func(ds *DocumentSymbol) bool { return ds.Imports().IsDefined() })
	return rt.Map1(symbols, func(ds *DocumentSymbol) *lsp4j.DocumentLink {
		return lsp4j.NewDocumentLink(Common.ToRange(ds.SelectionRange()), commonPathToUri(ds.Imports().Get()))
	})
}

// FoldingRange
func (b *StandardManagerBase) FoldingRangeContainer() *FoldingRangeContainer {
	return b.foldingRangeContainer
}
func (b *StandardManagerBase) GetFoldingRange() []*lsp4j.FoldingRange {
	return b.foldingRangeContainer.Get(struct{}{}, b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddFoldingRange(first bool, vs []*FoldingRange) {
	StandardManager_Add(b.foldingRangeContainer, first, vs)
}

// GotoDefinition
func (b *StandardManagerBase) GotoDefinitionContainer() *GotoDefinitionContainer {
	return b.gotoDefinitionContainer
}
func (b *StandardManagerBase) GetGotoDefinition(pos rt.Option[*LSPPosition], keyword rt.Option[rt.Tuple2[string, *LSPRange]]) []*lsp4j.LocationLink {
	return b.gotoDefinitionContainer.Get(rt.T3(pos, keyword, false), b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddGotoDefinition(first bool, vs []*GotoDefinition) {
	StandardManager_Add(b.gotoDefinitionContainer, first, vs)
}

// HoverHint
func (b *StandardManagerBase) HoverHintContainer() *HoverHintContainer { return b.hoverHintContainer }
func (b *StandardManagerBase) GetHoverHint(pos rt.Option[*LSPPosition], keyword rt.Option[rt.Tuple2[string, *LSPRange]]) []*lsp4j.Hover {
	return b.hoverHintContainer.Get(rt.T3(pos, keyword, true), b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddHoverHint(first bool, vs []*HoverHint) {
	StandardManager_Add(b.hoverHintContainer, first, vs)
}

// InlayHint
func (b *StandardManagerBase) InlayHintContainer() *InlayHintContainer { return b.inlayHintContainer }
func (b *StandardManagerBase) GetInlayHint() []*lsp4j.InlayHint {
	return b.inlayHintContainer.Get(struct{}{}, b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddInlayHint(first bool, vs []*InlayHint) {
	StandardManager_Add(b.inlayHintContainer, first, vs)
}

// SemanticHighlight
func (b *StandardManagerBase) SemanticHighlightContainer() *SemanticHighlightContainer {
	return b.semanticHighlightContainer
}
func (b *StandardManagerBase) GetSemanticHighlight() []*Lsp4jSemanticHighlight {
	return b.semanticHighlightContainer.Get(struct{}{}, b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddSemanticHighlight(first bool, vs []*SemanticHighlight) {
	StandardManager_Add(b.semanticHighlightContainer, first, vs)
}

// SignatureHelp
func (b *StandardManagerBase) SignatureHelpContainer() *SignatureHelpContainer {
	return b.signatureHelpContainer
}
func (b *StandardManagerBase) GetSignatureHelp(pos rt.Option[*LSPPosition], keyword rt.Option[rt.Tuple2[string, *LSPRange]]) []*lsp4j.SignatureInformation {
	return b.signatureHelpContainer.Get(rt.T3(pos, keyword, false), b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddSignatureHelp(first bool, vs []*SignatureHelp_SignatureHelp) {
	StandardManager_Add(b.signatureHelpContainer, first, vs)
}

// SuggestionScopeRange
func (b *StandardManagerBase) SuggestionScopeRangeContainer() *SuggestionScopeRangeContainer {
	return b.suggestionScopeRangeContainer
}
func (b *StandardManagerBase) GetSuggestionScopeRange(pos *LSPPosition) []SuggestionScope {
	return b.suggestionScopeRangeContainer.Get(rt.T3(rt.Some(pos), rt.None[rt.Tuple2[string, *LSPRange]](), false), b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddSuggestionScopeRange(first bool, vs []*SuggestionScopeRange) {
	StandardManager_Add(b.suggestionScopeRangeContainer, first, vs)
}

// CompletionProposal
func (b *StandardManagerBase) CompletionProposalContainer() *CompletionProposalContainer {
	return b.completionProposalContainer
}
func (b *StandardManagerBase) GetCompletionProposal(scope SuggestionScope, pos rt.Option[*LSPPosition], char rune) []*lsp4j.CompletionItem {
	return b.completionProposalContainer.Get(rt.T3(scope, pos, char), b.Self().(Manager).Logger())
}
func (b *StandardManagerBase) AddCompletionProposal(first bool, vs []*CompletionProposal) {
	StandardManager_Add(b.completionProposalContainer, first, vs)
}

// LeafManager stores and manages all lsp features for an imported file in a Viper project.
// Owned by the `ProjectManager` of the root file, which holds a `LeafManager` for all imported files.
// See documentation of `ClientCoordinator`.
type LeafManager struct {
	StandardManagerBase
	FindReferencesManagerState
	file        *PathInfo
	coordinator *ClientCoordinator
	content     *FileContent
}

func NewLeafManager(file *PathInfo, coordinator *ClientCoordinator, content *FileContent) *LeafManager {
	m := &LeafManager{file: file, coordinator: coordinator, content: content}
	m.InitSelf(m)
	m.InitStandardManager()
	m.InitFindReferencesManager(m)
	return m
}
func (m *LeafManager) File() *PathInfo                 { return m.file }
func (m *LeafManager) Coordinator() *ClientCoordinator { return m.coordinator }
func (m *LeafManager) Content() *FileContent           { return m.content }
func (*LeafManager) ProductPrefix() string           { return "LeafManager" }
func (m *LeafManager) ProductElements() []any          { return []any{m.file, m.coordinator, m.content} }

// Members mixed in from trait FindReferencesManager.
func (*LeafManager) Is_FindReferencesManager() {}
func (m *LeafManager) GetFindReferences(pos *LSPPosition, includeDeclaration bool) []*LSPLocation {
	return FindReferencesManager_GetFindReferences(m, pos, includeDeclaration)
}
func (m *LeafManager) AddFindReferences(first bool, vs []*ReferenceTo) {
	FindReferencesManager_AddFindReferences(m, first, vs)
}
func (m *LeafManager) GetRename(references []*LSPLocation, newName string) rt.Option[*lsp4j.WorkspaceEdit] {
	return FindReferencesManager_GetRename(m, references, newName)
}

type LeafManagerObjT struct{ _ byte }

var LeafManagerObj = &LeafManagerObjT{}

func (*LeafManagerObjT) Apply(uri string, content string, coordinator *ClientCoordinator) *LeafManager {
	file := NewPathInfo(uri)
	return NewLeafManager(file, coordinator, FileContentObj.Apply(file.Path(), content))
}
