// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/Range.scala

package server

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type RangePosition struct {
	file *rt.Path
	start silver.HasLineColumn
	end_ silver.HasLineColumn
	modified bool
	line rt.Lazy[int]
	column rt.Lazy[int]
}
func NewRangePosition(file *rt.Path,start silver.HasLineColumn,end_ silver.HasLineColumn) *RangePosition {
	return &RangePosition{file:file,start:start,end_:end_,modified:false}
}
func (*RangePosition) Is_Position() {}
func (*RangePosition) Is_HasLineColumn() {}
func (*RangePosition) Is_AbstractSourcePosition() {}
func (p *RangePosition) File() *rt.Path { return p.file }
func (p *RangePosition) Start() silver.HasLineColumn { return p.start }
func (p *RangePosition) SetStart(start silver.HasLineColumn) { p.start=start }
func (p *RangePosition) End_() silver.HasLineColumn { return p.end_ }
func (p *RangePosition) SetEnd_(end_ silver.HasLineColumn) { p.end_=end_ }
func (p *RangePosition) Modified() bool { return p.modified }
func (p *RangePosition) SetModified(modified bool) { p.modified=modified }
func (p *RangePosition) End() rt.Option[silver.HasLineColumn] { return rt.Some(p.end_) }
func (p *RangePosition) Line() int { return p.line.Get(func() int { return p.start.Line() }) }
func (p *RangePosition) Column() int { return p.column.Get(func() int { return p.start.Column() }) }
func (p *RangePosition) Le(other silver.HasLineColumn) bool { return silver.HasLineColumn_Le(p,other) }
func (p *RangePosition) String() string {
	prefix:=""
	if p.file!=nil && p.file.GetFileName()!=nil {prefix=p.file.GetFileName().String()+"@"}
	return fmt.Sprintf("%s%d.%d--%d.%d",prefix,p.start.Line(),p.start.Column(),p.end_.Line(),p.end_.Column())
}
func (p *RangePosition) ShiftStart(deltaLine,deltaCol int) {
	p.start=silver.NewLineColumnPosition(p.start.Line()+deltaLine,p.start.Column()+deltaCol)
}
func (p *RangePosition) ShiftEnd(deltaLine,deltaCol int) {
	p.end_=silver.NewLineColumnPosition(p.end_.Line()+deltaLine,p.end_.Column()+deltaCol)
}
func (p *RangePosition) ShiftInLine(delta int) {
	p.ShiftStart(0,delta)
	p.ShiftEnd(0,delta)
}
func (p *RangePosition) DeltaColumn(delta int) silver.Position {
	p.ShiftInLine(delta)
	return p
}
func (*RangePosition) ProductPrefix() string { return "RangePosition" }
func (p *RangePosition) ProductElements() []any {
	var file any
	if p.file!=nil {file=p.file}
	return []any{file,p.start,p.end_}
}

type RangePositionObjT struct{ _ byte }
var RangePositionObj=&RangePositionObjT{}
func (*RangePositionObjT) Apply(pos silver.AbstractSourcePosition) *RangePosition {
	end,ok:=pos.End().Unpack()
	if !ok {end=pos.Start()}
	return NewRangePosition(pos.File(),pos.Start(),end)
}
func (*RangePositionObjT) Apply2(where silver.Where) rt.Option[*RangePosition] {
	pos:=where.Pos()
	fp1,ok1:=pos.F1.(*silver.FilePosition)
	fp2,ok2:=pos.F2.(*silver.FilePosition)
	if ok1&&ok2&&rt.Equal(fp1.File(),fp2.File()) {return rt.Some(NewRangePosition(fp1.File(),fp1,fp2))}
	return rt.None[*RangePosition]()
}
func (*RangePositionObjT) BetweenEnds(startAfter,endAfter silver.Where) rt.Option[*RangePosition] {
	fp1,ok1:=startAfter.Pos().F2.(*silver.FilePosition)
	fp2,ok2:=endAfter.Pos().F2.(*silver.FilePosition)
	if ok1&&ok2&&rt.Equal(fp1.File(),fp2.File()) {return rt.Some(NewRangePosition(fp1.File(),fp1,fp2))}
	return rt.None[*RangePosition]()
}

type BelongsToFile interface {
	Is_BelongsToFile()
	File() *rt.Path
}
type SelectableInBound interface {
	Is_SelectableInBound()
	Bound() SelectionBoundTrait
}
type SuggestableInBound interface {
	SelectableInBound
	Is_SuggestableInBound()
	SuggestionBound() *SuggestionBound
}
type HasRangePositions interface {
	Is_HasRangePositions()
	RangePositions() []*RangePosition
}

// A position over the keyword within the scope will match.
// A keyword of `None` implies that anything in the scope will match.
// A scope of `None` implies that anything with the keyword will match.
// If both are `None`, then *any* position will match!
type SelectionBoundTrait interface {
	HasRangePositions
	Is_SelectionBoundTrait()
}
type SelectionBoundT struct{ _ byte }
var SelectionBound=&SelectionBoundT{}
func (*SelectionBoundT) Is_HasRangePositions() {}
func (*SelectionBoundT) Is_SelectionBoundTrait() {}
func (*SelectionBoundT) RangePositions() []*RangePosition {return nil}
func (*SelectionBoundT) ProductPrefix() string {return "SelectionBound"}
func (*SelectionBoundT) ProductElements() []any {return nil}

type SelectionBoundKeywordTrait interface {
	SelectionBoundTrait
	Is_SelectionBoundKeywordTrait()
	Keyword() string
}
type SelectionBoundKeyword struct{ keyword string }
func NewSelectionBoundKeyword(keyword string) *SelectionBoundKeyword { return &SelectionBoundKeyword{keyword} }
func (*SelectionBoundKeyword) Is_HasRangePositions() {}
func (*SelectionBoundKeyword) Is_SelectionBoundTrait() {}
func (*SelectionBoundKeyword) Is_SelectionBoundKeywordTrait() {}
func (s *SelectionBoundKeyword) Keyword() string {return s.keyword}
func (*SelectionBoundKeyword) RangePositions() []*RangePosition {return nil}
func (*SelectionBoundKeyword) ProductPrefix() string {return "SelectionBoundKeyword"}
func (s *SelectionBoundKeyword) ProductElements() []any {return []any{s.keyword}}

type SelectionBoundScopeTrait interface {
	SelectionBoundTrait
	Is_SelectionBoundScopeTrait()
	Scope() *RangePosition
}
type SelectionBoundScope struct{ scope *RangePosition }
func NewSelectionBoundScope(scope *RangePosition) *SelectionBoundScope {return &SelectionBoundScope{scope}}
func (*SelectionBoundScope) Is_HasRangePositions() {}
func (*SelectionBoundScope) Is_SelectionBoundTrait() {}
func (*SelectionBoundScope) Is_SelectionBoundScopeTrait() {}
func (s *SelectionBoundScope) Scope() *RangePosition {return s.scope}
func (s *SelectionBoundScope) RangePositions() []*RangePosition {return []*RangePosition{s.scope}}
func (*SelectionBoundScope) ProductPrefix() string {return "SelectionBoundScope"}
func (s *SelectionBoundScope) ProductElements() []any {return []any{s.scope}}

type SelectionBoundBoth struct {
	keyword string
	scope *RangePosition
}
func NewSelectionBoundBoth(keyword string,scope *RangePosition) *SelectionBoundBoth {return &SelectionBoundBoth{keyword,scope}}
func (*SelectionBoundBoth) Is_HasRangePositions() {}
func (*SelectionBoundBoth) Is_SelectionBoundTrait() {}
func (*SelectionBoundBoth) Is_SelectionBoundScopeTrait() {}
func (*SelectionBoundBoth) Is_SelectionBoundKeywordTrait() {}
func (s *SelectionBoundBoth) Keyword() string {return s.keyword}
func (s *SelectionBoundBoth) Scope() *RangePosition {return s.scope}
func (s *SelectionBoundBoth) RangePositions() []*RangePosition {return []*RangePosition{s.scope}}
func (*SelectionBoundBoth) ProductPrefix() string {return "SelectionBoundBoth"}
func (s *SelectionBoundBoth) ProductElements() []any {return []any{s.keyword,s.scope}}
