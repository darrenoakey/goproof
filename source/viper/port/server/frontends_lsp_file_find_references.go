// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/FindReferences.scala

package server

import (
	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
)

type FindReferences struct {
	bound      *SelectionBoundScope
	references []*RangePosition
}

func NewFindReferences(bound *SelectionBoundScope, references []*RangePosition) *FindReferences {
	return &FindReferences{bound, references}
}
func (*FindReferences) Is_HasRangePositions()          {}
func (*FindReferences) Is_SelectableInBound()          {}
func (f *FindReferences) Bound() SelectionBoundTrait     { return f.bound }
func (f *FindReferences) References() []*RangePosition   { return f.references }
func (*FindReferences) ProductPrefix() string          { return "FindReferences" }
func (f *FindReferences) ProductElements() []any         { return []any{f.bound, f.references} }
func (f *FindReferences) RangePositions() []*RangePosition { return rt.Prepend(f.bound.Scope(), f.references) }

// FindReferencesContainer is the type member of trait FindReferencesManager.
type FindReferencesContainer = RangeContainer[*FindReferences, *LSPLocation]

// FindReferencesManager stores and handles all aspects relating the the lsp FindReferences feature.
type FindReferencesManager interface {
	Manager
	Is_FindReferencesManager()
	FindReferencesContainer() *FindReferencesContainer
	GetFindReferences(pos *LSPPosition, includeDeclaration bool) []*LSPLocation
	AddFindReferences(first bool, vs []*ReferenceTo)
	GetRename(references []*LSPLocation, newName string) rt.Option[*lsp4j.WorkspaceEdit]
}

// FindReferencesManagerState is the state of trait FindReferencesManager, embedded by classes mixing it in.
type FindReferencesManagerState struct {
	findReferencesContainer *FindReferencesContainer
}

// InitFindReferencesManager runs the trait body.
func (s *FindReferencesManagerState) InitFindReferencesManager(self Manager) {
	s.findReferencesContainer = NewLspContainer(FindReferencesTranslator, func() {}, false, StageRangeContainerObj.Default[*FindReferences]())
	self.AddContainer(s.findReferencesContainer)
}
func (s *FindReferencesManagerState) FindReferencesContainer() *FindReferencesContainer {
	return s.findReferencesContainer
}

func FindReferencesManager_GetFindReferences(self FindReferencesManager, pos *LSPPosition, includeDeclaration bool) []*LSPLocation {
	locations := self.FindReferencesContainer().Get(rt.T3(rt.Some(pos), rt.None[rt.Tuple2[string, *LSPRange]](), false), self.Logger())
	return rt.Filter(locations, func(l *LSPLocation) bool {
		return includeDeclaration || Common.ContainsPosition(l.Range, pos) != 0
	})
}

func FindReferencesManager_AddFindReferences(self FindReferencesManager, first bool, vs []*ReferenceTo) {
	definitions := rt.NewMutMap[*RangePosition, *rt.Buffer[*RangePosition]]()
	for _, v := range vs {
		definitions.GetOrElseUpdate(v.To(), func() *rt.Buffer[*RangePosition] { return rt.NewBuffer[*RangePosition]() }).Append(v.From())
	}
	findReferences := rt.Map1(definitions.Entries(), func(e rt.Tuple2[*RangePosition, *rt.Buffer[*RangePosition]]) *FindReferences {
		return NewFindReferences(NewSelectionBoundScope(e.F1), e.F2.ToSeq())
	})
	for _, f := range findReferences {
		self.FindReferencesContainer().Receive(first, f)
	}
	self.FindReferencesContainer().OnUpdate()()
}

func FindReferencesManager_GetRename(self FindReferencesManager, references []*LSPLocation, newName string) rt.Option[*lsp4j.WorkspaceEdit] {
	if len(references) == 0 {
		return rt.None[*lsp4j.WorkspaceEdit]()
	}
	edits := rt.GroupBy(references, func(l *LSPLocation) string { return l.URI }).
		MapValues(func(ls []*LSPLocation) []*lsp4j.TextEdit {
			return rt.Map1(ls, func(l *LSPLocation) *lsp4j.TextEdit { return lsp4j.NewTextEdit(l.Range, newName) })
		})
	return rt.Some(lsp4j.NewWorkspaceEdit(edits))
}
