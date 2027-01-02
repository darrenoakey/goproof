// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/ProjectManager.scala

package server

import (
	"fmt"
	"strings"

	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
)

type LeafInfo struct {
	roots *rt.Buffer[string]
}

func NewLeafInfo(roots *rt.Buffer[string]) *LeafInfo { return &LeafInfo{roots} }
func (*LeafInfo) ProductPrefix() string              { return "LeafInfo" }
func (l *LeafInfo) ProductElements() []any           { return []any{l.roots} }
func (l *LeafInfo) LastRoot() string                 { return l.roots.Last() }

// subtractRoot is `roots -= root`: it removes the first occurrence, if any.
func (l *LeafInfo) subtractRoot(root string) {
	if i := rt.IndexOf(l.roots.ToSeq(), root); i >= 0 {
		l.roots.Remove(i)
	}
}
func (l *LeafInfo) AddRoot(root string) {
	l.subtractRoot(root)
	l.roots.Append(root)
}
func (l *LeafInfo) RemoveRoot(root string) bool {
	l.subtractRoot(root)
	return l.roots.IsEmpty()
}
func (l *LeafInfo) RootsIter() []string { return l.roots.ToSeq() }

type LeafInfoObjT struct{ _ byte }

var LeafInfoObj = &LeafInfoObjT{}

func (*LeafInfoObjT) Apply(root string) *LeafInfo { return NewLeafInfo(rt.NewBuffer(root)) }

type ProjectAware interface {
	ManagesLeaf
	Is_ProjectAware()
	GetInProjectOpt(uri string) rt.Option[*LeafManager]
	GetInProject(uri string) *LeafManager
	GetSignatureHelpProject(uri string, keyword string, pos *LSPPosition, range_ *LSPRange) []*lsp4j.SignatureInformation
}

// ProjectManager manages a Viper project consisting of the root file and all imported files.
// Note that any Viper file can be either of the two: a root of a project or as
// a leaf in other project(s). See documentation of `ClientCoordinator`.
type ProjectManager interface {
	ProjectAware
	Is_ProjectManager()
	// Project is the current project for which this is a root (Left), or the set of project
	// roots for which this file is a leaf (Right). If this is a leaf, this
	// `ProjectManager` will not handle any lsp features: that will instead be
	// done by the `LeafManager` duplicated in the corresponding roots.
	Project() rt.Either[*rt.MutMap[string, *LeafManager], *LeafInfo]
	SetProject(project rt.Either[*rt.MutMap[string, *LeafManager], *LeafInfo])

	RemoveFromOtherProject(toRemove string) bool
	AddToOtherProject(newRoot string, getContents bool) rt.Option[string]
	AddToThisProject(uri string) *LeafManager
	TeardownProject()
	SetupProject(imports rt.Set[string])

	ProjectRoot() rt.Option[string]
	ProjectLeaves() rt.Option[rt.Set[string]]
	ProjectManagers() rt.Option[[]*LeafManager]
	IsRoot() bool
	RemoveDiagnostics()

	AddCodeLens(first bool, vs []*CodeLens)
	AddDocumentSymbol(first bool, vs []*DocumentSymbol)
	AddFoldingRange(first bool, vs []*FoldingRange)
	AddGotoDefinition(first bool, vs []*GotoDefinition)
	GetGotoDefinitionProject(uri string, pos *LSPPosition) []*lsp4j.LocationLink
	AddHoverHint(first bool, vs []*HoverHint)
	GetHoverHintProject(uri string, pos *LSPPosition) []*lsp4j.Hover
	AddInlayHint(first bool, vs []*InlayHint)
	AddSemanticHighlight(first bool, vs []*SemanticHighlight)
	AddSignatureHelp(first bool, vs []*SignatureHelp_SignatureHelp)
	AddFindReferences(first bool, vs []*ReferenceTo)
	GetFindReferencesProject(uri string, pos *LSPPosition, includeDeclaration bool, fromReferences bool) []*LSPLocation
	AddSuggestionScopeRange(first bool, vs []*SuggestionScopeRange)
	AddCompletionProposal(first bool, vs []*CompletionProposal)
	GetCompletionProposal(uri string, pos *LSPPosition, char rt.Option[string], u struct{}) []*lsp4j.CompletionItem
	GetIdentAtPos(uri string, pos *LSPPosition) rt.Option[rt.Tuple2[string, *LSPRange]]

	HandleContentChange(range_ *LSPRange, text string)
	HandleChangeInLeaf(leaf string, range_ *LSPRange, text string)

	GetCodeLens(uri string) JobFuture[[]*lsp4j.CodeLens]
	GetDiagnostics(uri string) JobFuture[[]*lsp4j.Diagnostic]
	GetInlayHints(uri string) JobFuture[[]*lsp4j.InlayHint]
	GetSemanticHighlights(uri string) JobFuture[[]*Lsp4jSemanticHighlight]
	GetGotoDefinitions(uri string, pos *LSPPosition) JobFuture[[]*lsp4j.LocationLink]
	GetHoverHints(uri string, pos *LSPPosition) JobFuture[[]*lsp4j.Hover]
	// GetFindReferences: the upstream default of fromReferences is true.
	GetFindReferences(uri string, pos *LSPPosition, includeDeclaration bool, fromReferences bool) JobFuture[[]*LSPLocation]
	GetRename(uri string, pos *LSPPosition, newName string) JobFuture[*lsp4j.WorkspaceEdit]
	GetDocumentSymbols(uri string) JobFuture[[]*lsp4j.DocumentSymbol]
	GetDocumentLinks(uri string) JobFuture[[]*lsp4j.DocumentLink]
	GetFoldingRanges(uri string) JobFuture[[]*lsp4j.FoldingRange]
	GetCompletionProposal2(uri string, pos *LSPPosition, char rt.Option[string]) JobFuture[[]*lsp4j.CompletionItem]
}

// ProjectManagerBase holds the state and the concrete members of trait ProjectManager.
type ProjectManagerBase struct {
	ManagesLeafBase
	project rt.Either[*rt.MutMap[string, *LeafManager], *LeafInfo]
}

func emptyProject() rt.Either[*rt.MutMap[string, *LeafManager], *LeafInfo] {
	return rt.Left[*rt.MutMap[string, *LeafManager], *LeafInfo](rt.NewMutMap[string, *LeafManager]())
}

// InitProjectManager runs the trait body.
func (b *ProjectManagerBase) InitProjectManager(self ProjectManager) {
	b.InitSelf(self)
	b.project = emptyProject()
}
func (b *ProjectManagerBase) projectManager() ProjectManager { return b.Self().(ProjectManager) }
func (*ProjectManagerBase) Is_ProjectAware()                 {}
func (*ProjectManagerBase) Is_ProjectManager()               {}
func (b *ProjectManagerBase) Project() rt.Either[*rt.MutMap[string, *LeafManager], *LeafInfo] {
	return b.project
}
func (b *ProjectManagerBase) SetProject(project rt.Either[*rt.MutMap[string, *LeafManager], *LeafInfo]) {
	b.project = project
}
func (b *ProjectManagerBase) getRootOpt() rt.Option[*rt.MutMap[string, *LeafManager]] {
	if b.project.IsLeft() {
		return rt.Some(b.project.LeftGet())
	}
	return rt.None[*rt.MutMap[string, *LeafManager]]()
}

func (b *ProjectManagerBase) RemoveFromOtherProject(toRemove string) bool {
	becomeRoot := false
	if b.project.IsRight() {
		becomeRoot = b.project.RightGet().RemoveRoot(toRemove)
	}
	if becomeRoot {
		b.project = emptyProject()
	}
	return becomeRoot
}
func (b *ProjectManagerBase) AddToOtherProject(newRoot string, getContents bool) rt.Option[string] {
	self := b.projectManager()
	self.TeardownProject()
	if b.project.IsLeft() {
		b.project = rt.Right[*rt.MutMap[string, *LeafManager]](LeafInfoObj.Apply(newRoot))
	} else {
		b.project.RightGet().AddRoot(newRoot)
	}
	if getContents {
		return rt.Some(strings.Join(self.Root().Content().FileContent().ToSeq(), "\n"))
	}
	return rt.None[string]()
}

func (b *ProjectManagerBase) AddToThisProject(uri string) *LeafManager {
	self := b.projectManager()
	project := b.getRootOpt().Get()
	existing := project.Get(uri)
	// We need to call this even if `existing` is defined to set ourselves as
	// the `lastRoot` in the `LeafInfo` of the leaf.
	file := self.Coordinator().AddToOtherProject(uri, self.File_uri(), existing.IsEmpty())
	return existing.GetOrElse(func() *LeafManager {
		self.Coordinator().Logger().Error("Creating new LeafManager for " + uri)
		l := LeafManagerObj.Apply(uri, file.Get(), self.Coordinator())
		project.Put(uri, l)
		return l
	})
}

func (b *ProjectManagerBase) TeardownProject() {
	self := b.projectManager()
	self.RemoveDiagnostics()
	self.ProjectLeaves().Foreach(func(p rt.Set[string]) {
		for _, leaf := range p.ToSeq() {
			self.Coordinator().RemoveFromOtherProject(leaf, self.File_uri())
		}
	})
}
func (b *ProjectManagerBase) SetupProject(imports rt.Set[string]) {
	self := b.projectManager()
	oldProject := b.getRootOpt().GetOrElse(func() *rt.MutMap[string, *LeafManager] { return rt.NewMutMap[string, *LeafManager]() })
	toRemove := oldProject.KeySet().Diff(imports)
	for _, p := range toRemove.ToSeq() {
		oldProject.Remove(p)
		self.Coordinator().RemoveFromOtherProject(p, self.File_uri())
	}
	b.project = rt.Left[*rt.MutMap[string, *LeafManager], *LeafInfo](oldProject)
	for _, p := range imports.ToSeq() {
		self.AddToThisProject(p)
	}

	setupProject := NewSetupProjectParams(self.File_uri(), imports.ToSeq())
	self.Coordinator().Client().Foreach(func(c IdeLanguageClient) { c.RequestSetupProject(setupProject) })
}

func (b *ProjectManagerBase) ProjectRoot() rt.Option[string] {
	if b.project.IsRight() {
		return rt.Some(b.project.RightGet().LastRoot())
	}
	return rt.None[string]()
}
func (b *ProjectManagerBase) ProjectLeaves() rt.Option[rt.Set[string]] {
	return b.getRootOpt().Map(func(p *rt.MutMap[string, *LeafManager]) rt.Set[string] { return p.KeySet() })
}
func (b *ProjectManagerBase) ProjectManagers() rt.Option[[]*LeafManager] {
	return b.getRootOpt().Map(func(p *rt.MutMap[string, *LeafManager]) []*LeafManager {
		return rt.Prepend(b.projectManager().Root(), p.Values())
	})
}
func (b *ProjectManagerBase) IsRoot() bool { return b.project.IsLeft() }

func (b *ProjectManagerBase) GetInProjectOpt(uri string) rt.Option[*LeafManager] {
	self := b.projectManager()
	if self.Unescape(uri) == self.Unescape(self.File_uri()) {
		return rt.Some(self.Root())
	}
	return b.getRootOpt().Get().Get(uri)
}

// GetInProject gets a file in the current project, or adds it if missing. The latter can
// happen when, e.g. we get errors in imported files before we get the
// `PProgram` itself (to setup the project).
func (b *ProjectManagerBase) GetInProject(uri string) *LeafManager {
	self := b.projectManager()
	return self.GetInProjectOpt(uri).GetOrElse(func() *LeafManager { return self.AddToThisProject(uri) })
}

// foreachManager is `projectManagers.foreach(_.foreach(f))`.
func (b *ProjectManagerBase) foreachManager(f func(*LeafManager)) {
	b.projectManager().ProjectManagers().Foreach(func(ms []*LeafManager) { rt.Foreach(ms, f) })
}
func (b *ProjectManagerBase) RemoveDiagnostics() {
	b.foreachManager(func(m *LeafManager) { m.RemoveDiagnostics() })
}

func (b *ProjectManagerBase) ResetDiagnostics(first bool) {
	b.foreachManager(func(m *LeafManager) { m.ResetDiagnostics(first) })
}
func (b *ProjectManagerBase) ResetContainers(first bool) {
	b.foreachManager(func(m *LeafManager) { m.ResetContainers(first) })
}

// ProjectManager_AddBtf is the private generic method ProjectManager.addBtf.
func ProjectManager_AddBtf[V interface {
	HasRangePositions
	BelongsToFile
}](self ProjectManager, toC func(uri string) func([]V), vs []V) {
	grouped := rt.GroupBy(vs, func(v V) string { return commonPathToUri(v.File()) })
	grouped.Foreach(func(uri string, g []V) { toC(uri)(g) })
}

// ProjectManager_AddSib is the private generic method ProjectManager.addSib.
func ProjectManager_AddSib[V interface {
	HasRangePositions
	SelectableInBound
}](self ProjectManager, toC func(uri string) func([]V), vs []V) {
	grouped := rt.GroupBy(vs, func(v V) string {
		if bound, ok := v.Bound().(SelectionBoundScopeTrait); ok {
			return commonPathToUri(bound.Scope().File())
		}
		return self.File_uri()
	})
	grouped.Foreach(func(uri string, g []V) { toC(uri)(g) })
}

func (b *ProjectManagerBase) AddCodeLens(first bool, vs []*CodeLens) {
	self := b.projectManager()
	ProjectManager_AddBtf(self, func(uri string) func([]*CodeLens) {
		m := self.GetInProject(uri)
		return func(g []*CodeLens) { m.AddCodeLens(first, g) }
	}, vs)
}

func (b *ProjectManagerBase) AddDiagnostic(first bool, vs []*Diagnostic) {
	self := b.projectManager()
	ProjectManager_AddBtf(self, func(uri string) func([]*Diagnostic) {
		m := self.GetInProject(uri)
		return func(g []*Diagnostic) { m.AddDiagnostic(first, g) }
	}, vs)
}

func (b *ProjectManagerBase) AddDocumentSymbol(first bool, vs []*DocumentSymbol) {
	self := b.projectManager()
	ProjectManager_AddBtf(self, func(uri string) func([]*DocumentSymbol) {
		m := self.GetInProject(uri)
		return func(g []*DocumentSymbol) { m.AddDocumentSymbol(first, g) }
	}, vs)
}

func (b *ProjectManagerBase) AddFoldingRange(first bool, vs []*FoldingRange) {
	self := b.projectManager()
	ProjectManager_AddBtf(self, func(uri string) func([]*FoldingRange) {
		m := self.GetInProject(uri)
		return func(g []*FoldingRange) { m.AddFoldingRange(first, g) }
	}, vs)
}

func (b *ProjectManagerBase) AddGotoDefinition(first bool, vs []*GotoDefinition) {
	self := b.projectManager()
	ProjectManager_AddSib(self, func(uri string) func([]*GotoDefinition) {
		m := self.GetInProject(uri)
		return func(g []*GotoDefinition) { m.AddGotoDefinition(first, g) }
	}, vs)
}
func (b *ProjectManagerBase) GetGotoDefinitionProject(uri string, pos *LSPPosition) []*lsp4j.LocationLink {
	self := b.projectManager()
	keyword := self.GetIdentAtPos(uri, pos)
	var inRoot []*lsp4j.LocationLink
	if uri != self.File_uri() {
		inRoot = self.Root().GetGotoDefinition(rt.None[*LSPPosition](), keyword)
	}
	return rt.Concat(inRoot, self.GetInProject(uri).GetGotoDefinition(rt.Some(pos), keyword))
}

func (b *ProjectManagerBase) AddHoverHint(first bool, vs []*HoverHint) {
	self := b.projectManager()
	ProjectManager_AddSib(self, func(uri string) func([]*HoverHint) {
		m := self.GetInProject(uri)
		return func(g []*HoverHint) { m.AddHoverHint(first, g) }
	}, vs)
}
func (b *ProjectManagerBase) GetHoverHintProject(uri string, pos *LSPPosition) []*lsp4j.Hover {
	self := b.projectManager()
	keyword := self.GetIdentAtPos(uri, pos)
	var inRoot []*lsp4j.Hover
	if uri != self.File_uri() {
		inRoot = self.Root().GetHoverHint(rt.None[*LSPPosition](), keyword)
	}
	return rt.Concat(inRoot, self.GetInProject(uri).GetHoverHint(rt.Some(pos), keyword))
}

func (b *ProjectManagerBase) AddInlayHint(first bool, vs []*InlayHint) {
	self := b.projectManager()
	ProjectManager_AddBtf(self, func(uri string) func([]*InlayHint) {
		m := self.GetInProject(uri)
		return func(g []*InlayHint) { m.AddInlayHint(first, g) }
	}, vs)
}

func (b *ProjectManagerBase) AddSemanticHighlight(first bool, vs []*SemanticHighlight) {
	self := b.projectManager()
	ProjectManager_AddBtf(self, func(uri string) func([]*SemanticHighlight) {
		m := self.GetInProject(uri)
		return func(g []*SemanticHighlight) { m.AddSemanticHighlight(first, g) }
	}, vs)
}

func (b *ProjectManagerBase) AddSignatureHelp(first bool, vs []*SignatureHelp_SignatureHelp) {
	self := b.projectManager()
	ProjectManager_AddSib(self, func(uri string) func([]*SignatureHelp_SignatureHelp) {
		m := self.GetInProject(uri)
		return func(g []*SignatureHelp_SignatureHelp) { m.AddSignatureHelp(first, g) }
	}, vs)
}
func (b *ProjectManagerBase) GetSignatureHelpProject(uri string, keyword string, pos *LSPPosition, range_ *LSPRange) []*lsp4j.SignatureInformation {
	self := b.projectManager()
	var inRoot []*lsp4j.SignatureInformation
	if uri == self.File_uri() {
		inRoot = self.Root().GetSignatureHelp(rt.None[*LSPPosition](), rt.Some(rt.T2(keyword, range_)))
	}
	return rt.Concat(inRoot, self.GetInProject(uri).GetSignatureHelp(rt.Some(pos), rt.Some(rt.T2(keyword, range_))))
}

func (b *ProjectManagerBase) AddFindReferences(first bool, vs []*ReferenceTo) {
	self := b.projectManager()
	ProjectManager_AddBtf(self, func(uri string) func([]*ReferenceTo) {
		m := self.GetInProject(uri)
		return func(g []*ReferenceTo) { m.AddFindReferences(first, g) }
	}, vs)
}
func (b *ProjectManagerBase) GetFindReferencesProject(uri string, pos *LSPPosition, includeDeclaration bool, fromReferences bool) []*LSPLocation {
	self := b.projectManager()
	refs := self.GetInProject(uri).GetFindReferences(pos, includeDeclaration)
	if len(refs) != 0 || !fromReferences {
		return refs
	}
	defns := self.GetGotoDefinitionProject(uri, pos)
	if len(defns) != 1 {
		return nil
	}
	return self.GetInProject(defns[0].GetTargetUri()).GetFindReferences(defns[0].GetTargetSelectionRange().Start, includeDeclaration)
}

func (b *ProjectManagerBase) AddSuggestionScopeRange(first bool, vs []*SuggestionScopeRange) {
	self := b.projectManager()
	ProjectManager_AddSib(self, func(uri string) func([]*SuggestionScopeRange) {
		m := self.GetInProject(uri)
		return func(g []*SuggestionScopeRange) { m.AddSuggestionScopeRange(first, g) }
	}, vs)
}

func (b *ProjectManagerBase) AddCompletionProposal(first bool, vs []*CompletionProposal) {
	self := b.projectManager()
	ProjectManager_AddSib(self, func(uri string) func([]*CompletionProposal) {
		m := self.GetInProject(uri)
		return func(g []*CompletionProposal) { m.AddCompletionProposal(first, g) }
	}, vs)
}
func (b *ProjectManagerBase) GetCompletionProposal(uri string, pos *LSPPosition, _ rt.Option[string], _ struct{}) []*lsp4j.CompletionItem {
	self := b.projectManager()
	m := self.GetInProject(uri)
	scope := rt.Head(m.GetSuggestionScopeRange(pos))
	c := m.Content()
	start := pos
	if ident, ok := c.GetIdentAtPos(pos).Unpack(); ok {
		start = ident.F2.Start
	}
	// Get character
	char := '\n'
	if found, ok := fileContentFindBefore(c, start, nil, func(c rune) bool { return c != ' ' }).Unpack(); ok {
		char = found.F1
	}
	var inRoot []*lsp4j.CompletionItem
	if uri == self.File_uri() {
		inRoot = self.Root().GetCompletionProposal(scope, rt.None[*LSPPosition](), char)
	}
	return rt.Distinct(rt.Concat(inRoot, self.GetInProject(uri).GetCompletionProposal(scope, rt.Some(pos), char)))
}

func (b *ProjectManagerBase) GetIdentAtPos(uri string, pos *LSPPosition) rt.Option[rt.Tuple2[string, *LSPRange]] {
	return b.projectManager().GetInProject(uri).Content().GetIdentAtPos(pos)
}

// HandleContentChange: The content of my file changed. Update the text in my local `LeafManager`
// but also forward the change to all other roots whose project I am a part
// of, so that they can update their local `LeafManager`s for this file
func (b *ProjectManagerBase) HandleContentChange(range_ *LSPRange, text string) {
	self := b.projectManager()
	self.Root().HandleContentChange(range_, text)
	if b.project.IsRight() {
		for _, root := range b.project.RightGet().RootsIter() {
			self.Coordinator().HandleChangeInLeaf(root, self.File_uri(), range_, text)
		}
	}
}

// HandleChangeInLeaf: The `ProjectManager` of one of my leaves received a content change
// message, update my local `LeafManager` instance to reflect that.
func (b *ProjectManagerBase) HandleChangeInLeaf(leaf string, range_ *LSPRange, text string) {
	logger := b.projectManager().Coordinator().Logger()
	if b.project.IsLeft() {
		if v, ok := b.project.LeftGet().Lookup(leaf); ok {
			v.HandleContentChange(range_, text)
		} else {
			logger.Error(fmt.Sprintf("handleChangeInLeaf called on project without leaf (%s)", leaf))
		}
	} else {
		logger.Error("handleChangeInLeaf called on non-root")
	}
}

// Can force a refresh in the future if we get new ones, so return immediately
func (b *ProjectManagerBase) GetCodeLens(uri string) JobFuture[[]*lsp4j.CodeLens] {
	return lspFutureSuccessful(b.projectManager().GetInProject(uri).GetCodeLens())
}

// Currently unused
func (b *ProjectManagerBase) GetDiagnostics(uri string) JobFuture[[]*lsp4j.Diagnostic] {
	return lspFutureSuccessful(b.projectManager().GetInProject(uri).GetDiagnostic())
}
func (b *ProjectManagerBase) GetInlayHints(uri string) JobFuture[[]*lsp4j.InlayHint] {
	return lspFutureSuccessful(b.projectManager().GetInProject(uri).GetInlayHint())
}
func (b *ProjectManagerBase) GetSemanticHighlights(uri string) JobFuture[[]*Lsp4jSemanticHighlight] {
	return lspFutureSuccessful(b.projectManager().GetInProject(uri).GetSemanticHighlight())
}

// Even though we may be returning a stale request
func (b *ProjectManagerBase) GetGotoDefinitions(uri string, pos *LSPPosition) JobFuture[[]*lsp4j.LocationLink] {
	self := b.projectManager()
	return ManagesLeaf_GetInFuture(self, func() []*lsp4j.LocationLink { return self.GetGotoDefinitionProject(uri, pos) })
}
func (b *ProjectManagerBase) GetHoverHints(uri string, pos *LSPPosition) JobFuture[[]*lsp4j.Hover] {
	return lspFutureSuccessful(b.projectManager().GetHoverHintProject(uri, pos))
}
func (b *ProjectManagerBase) GetFindReferences(uri string, pos *LSPPosition, includeDeclaration bool, fromReferences bool) JobFuture[[]*LSPLocation] {
	self := b.projectManager()
	return ManagesLeaf_GetInFuture(self, func() []*LSPLocation {
		return self.GetFindReferencesProject(uri, pos, includeDeclaration, fromReferences)
	})
}
func (b *ProjectManagerBase) GetRename(uri string, pos *LSPPosition, newName string) JobFuture[*lsp4j.WorkspaceEdit] {
	self := b.projectManager()
	return ManagesLeaf_GetInFuture(self, func() *lsp4j.WorkspaceEdit {
		references := self.GetFindReferencesProject(uri, pos, true, true)
		return self.GetInProject(uri).GetRename(references, newName).GetOrNil()
	})
}

func (b *ProjectManagerBase) GetDocumentSymbols(uri string) JobFuture[[]*lsp4j.DocumentSymbol] {
	self := b.projectManager()
	return ManagesLeaf_GetInFuture(self, func() []*lsp4j.DocumentSymbol { return self.GetInProject(uri).GetDocumentSymbol() })
}
func (b *ProjectManagerBase) GetDocumentLinks(uri string) JobFuture[[]*lsp4j.DocumentLink] {
	self := b.projectManager()
	return ManagesLeaf_GetInFuture(self, func() []*lsp4j.DocumentLink { return self.GetInProject(uri).GetDocumentLink() })
}
func (b *ProjectManagerBase) GetFoldingRanges(uri string) JobFuture[[]*lsp4j.FoldingRange] {
	self := b.projectManager()
	return ManagesLeaf_GetInFuture(self, func() []*lsp4j.FoldingRange { return self.GetInProject(uri).GetFoldingRange() })
}
func (b *ProjectManagerBase) GetCompletionProposal2(uri string, pos *LSPPosition, char rt.Option[string]) JobFuture[[]*lsp4j.CompletionItem] {
	self := b.projectManager()
	return ManagesLeaf_GetInFuture(self, func() []*lsp4j.CompletionItem {
		return self.GetCompletionProposal(uri, pos, char, struct{}{})
	})
}
