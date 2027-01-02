// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/Position.scala

package silver

import (
	"fmt"
	"sort"

	"gobra-direct/viper/rt"
)

// Position is a trait describing the position of occurrence of an AST node.
type Position interface {
	Is_Position()
	DeltaColumn(delta int) Position
}

// NoPositionT describes "no location" for cases where a Position is expected, but not available.
type NoPositionT struct{ _ byte }

var NoPosition = &NoPositionT{}

func (*NoPositionT) Is_Position()               {}
func (p *NoPositionT) DeltaColumn(int) Position { return p }
func (*NoPositionT) String() string             { return "<no position>" }
func (*NoPositionT) ProductPrefix() string      { return "NoPosition" }
func (*NoPositionT) ProductElements() []any     { return nil }

// HasLineColumn is a position that references a line and a column.
type HasLineColumn interface {
	Position
	Is_HasLineColumn()
	Line() int
	Column() int
	Le(other HasLineColumn) bool
	String() string
}

func HasLineColumn_Le(self, other HasLineColumn) bool {
	if self.Line() < other.Line() {
		return true
	} else if self.Line() > other.Line() {
		return false
	}
	return self.Column() <= other.Column()
}

func HasLineColumn_String(self HasLineColumn) string {
	return fmt.Sprintf("%d.%d", self.Line(), self.Column())
}

// HasIdentifier is a position that references an identifier, intended to be used
// by frontends to identify the origin of a node.
type HasIdentifier interface {
	HasLineColumn
	Is_HasIdentifier()
	Id() string
}

type LineColumnPosition struct{ line, column int }

func NewLineColumnPosition(line, column int) *LineColumnPosition {
	return &LineColumnPosition{line, column}
}
func (*LineColumnPosition) Is_Position()                  {}
func (*LineColumnPosition) Is_HasLineColumn()             {}
func (p *LineColumnPosition) Line() int                   { return p.line }
func (p *LineColumnPosition) Column() int                 { return p.column }
func (p *LineColumnPosition) Le(other HasLineColumn) bool { return HasLineColumn_Le(p, other) }
func (p *LineColumnPosition) DeltaColumn(delta int) Position {
	return NewLineColumnPosition(p.line, p.column+delta)
}
func (p *LineColumnPosition) String() string         { return HasLineColumn_String(p) }
func (*LineColumnPosition) ProductPrefix() string    { return "LineColumnPosition" }
func (p *LineColumnPosition) ProductElements() []any { return []any{p.line, p.column} }

// AbstractSourcePosition represents a source code position by referencing a file, a line and a column.
// Optionally, an additional end position can be specified.
type AbstractSourcePosition interface {
	HasLineColumn
	Is_AbstractSourcePosition()
	File() *rt.Path
	Start() HasLineColumn
	End() rt.Option[HasLineColumn]
}

// AbstractSourcePositionBase holds the abstract vals shared by all implementations.
type AbstractSourcePositionBase struct {
	rt.SelfHolder
	file  *rt.Path
	start HasLineColumn
	end   rt.Option[HasLineColumn]
}

func (*AbstractSourcePositionBase) Is_Position()                    {}
func (*AbstractSourcePositionBase) Is_HasLineColumn()               {}
func (*AbstractSourcePositionBase) Is_AbstractSourcePosition()      {}
func (b *AbstractSourcePositionBase) File() *rt.Path                { return b.file }
func (b *AbstractSourcePositionBase) Start() HasLineColumn          { return b.start }
func (b *AbstractSourcePositionBase) End() rt.Option[HasLineColumn] { return b.end }
func (b *AbstractSourcePositionBase) Line() int {
 if p,ok:=b.Self().(*SourcePosition);ok&&p.sourceDiagnostic!=nil{
    o,known:=sourceDiagnosticPositionFields(p);if !known||&p.AbstractSourcePositionBase!=b{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic position line"})}
    return o.line.Get(func()int{return o.start.Line()})
 }
 return b.start.Line()
}
func (b *AbstractSourcePositionBase) Column() int {
 if p,ok:=b.Self().(*SourcePosition);ok&&p.sourceDiagnostic!=nil{
    o,known:=sourceDiagnosticPositionFields(p);if !known||&p.AbstractSourcePositionBase!=b{panic(SourceAnnotationInfoUnavailable{Stage:"actual source diagnostic position column"})}
    return o.column.Get(func()int{return o.start.Column()})
 }
 return b.start.Column()
}
func (b *AbstractSourcePositionBase) Le(other HasLineColumn) bool {
	return HasLineColumn_Le(b.Self().(HasLineColumn), other)
}

func (b *AbstractSourcePositionBase) fileComponent() string {
	if b.file == nil || b.file.GetFileName() == nil {
		return ""
	}
	return b.file.GetFileName().String() + "@"
}

func (b *AbstractSourcePositionBase) lineColComponent(lc_pos HasLineColumn) string {
	return fmt.Sprintf("%d.%d", lc_pos.Line(), lc_pos.Column())
}

func (b *AbstractSourcePositionBase) String() string {
 if p,k:=b.Self().(*SourcePosition);k&&p.sourceDiagnostic!=nil{v,k:=sourceDiagnosticPositionString(p);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source SourcePosition string"})};return v}
	end_pos, ok := b.end.Unpack()
	if !ok {
		return b.fileComponent() + b.lineColComponent(b.start)
	}
	return b.fileComponent() + b.lineColComponent(b.start) + "--" + b.lineColComponent(end_pos)
}

type AbstractSourcePositionObjT struct{ _ byte }

var AbstractSourcePositionObj = &AbstractSourcePositionObjT{}

func (*AbstractSourcePositionObjT) Unapply(pos AbstractSourcePosition) rt.Option[rt.Tuple2[int, int]] {
	return rt.Some(rt.T2(pos.Line(), pos.Column()))
}

// SourcePosition is an implementation of AbstractSourcePosition.
//
// file is the source file, start the start position in the source file and
// end the optional end position in the source file.
type SourcePosition struct{ AbstractSourcePositionBase;sourceDiagnostic *sourceDiagnosticPositionOwner }

func NewSourcePosition(file *rt.Path, start HasLineColumn, end rt.Option[HasLineColumn]) *SourcePosition {
	p := &SourcePosition{AbstractSourcePositionBase:AbstractSourcePositionBase{file: file, start: start, end: end}}
	p.InitSelf(p)
	return p
}

func deltaEnd(end rt.Option[HasLineColumn], delta int) rt.Option[HasLineColumn] {
	return end.Map(func(e HasLineColumn) HasLineColumn { return e.DeltaColumn(delta).(HasLineColumn) })
}

func (p *SourcePosition) DeltaColumn(delta int) Position {
	return NewSourcePosition(p.file, p.start.DeltaColumn(delta).(HasLineColumn), deltaEnd(p.end, delta))
}

// EqualityDefiningMembers drives StructuralEquality.
func (p *SourcePosition) EqualityDefiningMembers() []any {
	return []any{pathOrNull(p.file), p.start, p.end}
}
func (p *SourcePosition) Equals(other any) bool { return StructuralEquality_Equals(p, other) }
// Common.StructuralEquality has an eager val hashCode. Scala 2.13 §5
// initializes the trait before this class's body val equalityDefiningMembers;
// its accessor returns JVM null at that point (no early val or -Xcheckinit).
// generateHashCode receives that single null vararg and retains zero.
// Do not recompute the hash from the subsequently initialized members.
func (p *SourcePosition) HashCode() int32       { return 0 }

// pathOrNull keeps a null file an untyped nil when viewed as any.
func pathOrNull(p *rt.Path) any {
	if p == nil {
		return nil
	}
	return p
}

type IdentifierPosition struct {
	AbstractSourcePositionBase
	id string
}

func NewIdentifierPosition(file *rt.Path, start HasLineColumn, end rt.Option[HasLineColumn], id string) *IdentifierPosition {
	p := &IdentifierPosition{AbstractSourcePositionBase{file: file, start: start, end: end}, id}
	p.InitSelf(p)
	return p
}
func (*IdentifierPosition) Is_HasIdentifier() {}
func (p *IdentifierPosition) Id() string      { return p.id }
func (p *IdentifierPosition) DeltaColumn(delta int) Position {
	return NewIdentifierPosition(p.file, p.start.DeltaColumn(delta).(HasLineColumn), deltaEnd(p.end, delta), p.id)
}
func (p *IdentifierPosition) EqualityDefiningMembers() []any {
	return []any{pathOrNull(p.file), p.start, p.end, p.id}
}
func (p *IdentifierPosition) Equals(other any) bool { return StructuralEquality_Equals(p, other) }
// Same actual eager trait initialization as SourcePosition above.
func (p *IdentifierPosition) HashCode() int32       { return 0 }

type LineCol struct{ fp FastParserHost }

func NewLineCol(fp FastParserHost) *LineCol { return &LineCol{fp} }

func (l *LineCol) GetPos(index int) (int, int) {
	line_offset := l.fp.Line_offset_()
	if len(line_offset) == 0 {
		return 1, 1
	}
	// The first offset greater than index; its predecessor is the exact match
	// or the line that contains index.
	line := sort.SearchInts(line_offset, index+1) - 1
	return line + 1, index - line_offset[line] + 1
}

type SourcePositionObjT struct{ _ byte }

var SourcePositionObj = &SourcePositionObjT{}

func (*SourcePositionObjT) Apply(file *rt.Path, line int, column int) *SourcePosition {
	return NewSourcePosition(file, NewLineColumnPosition(line, column), rt.None[HasLineColumn]())
}
func (*SourcePositionObjT) Apply2(file *rt.Path, start HasLineColumn, end HasLineColumn) *SourcePosition {
	return NewSourcePosition(file, start, rt.Some(end))
}
func (*SourcePositionObjT) Unapply(sp *SourcePosition) rt.Option[rt.Tuple3[*rt.Path, HasLineColumn, rt.Option[HasLineColumn]]] {
	return rt.Some(rt.T3(sp.file, sp.start, sp.end))
}

// TranslatedPosition refers to a position in a source language that has been translated to Silver.
type TranslatedPosition struct {
	AbstractSourcePositionBase
	pos AbstractSourcePosition
}

func NewTranslatedPosition(pos AbstractSourcePosition) *TranslatedPosition {
	p := &TranslatedPosition{AbstractSourcePositionBase{file: pos.File(), start: pos.Start(), end: pos.End()}, pos}
	p.InitSelf(p)
	return p
}
func (p *TranslatedPosition) Pos() AbstractSourcePosition { return p.pos }
func (p *TranslatedPosition) DeltaColumn(delta int) Position {
	return NewTranslatedPosition(p.pos.DeltaColumn(delta).(AbstractSourcePosition))
}
func (*TranslatedPosition) ProductPrefix() string    { return "TranslatedPosition" }
func (p *TranslatedPosition) ProductElements() []any { return []any{p.pos} }

type FilePosition struct {
    file *rt.Path
    vline,col int
    sourceLine,sourceColumn rt.Lazy[int]
    sourceLineContents,sourceString rt.Lazy[string]
    sourceQualifiedString string
    sourceQualifiedStringKnown bool
}

func NewFilePosition(file *rt.Path, vline int, col int) *FilePosition {
	return &FilePosition{file:file,vline:vline,col:col}
}
func (*FilePosition) Is_Position()                  {}
func (*FilePosition) Is_HasLineColumn()             {}
func (p *FilePosition) File() *rt.Path              { return p.file }
func (p *FilePosition) Vline() int                  { return p.vline }
func (p *FilePosition) Col() int                    { return p.col }
func (p *FilePosition) Line() int { return p.sourceLine.Get(func()int{return p.vline}) }
func (p *FilePosition) Column() int { return p.sourceColumn.Get(func()int{return p.col}) }
func (p *FilePosition) Le(other HasLineColumn) bool { return HasLineColumn_Le(p, other) }
func (p *FilePosition) LineContents() string { return p.sourceLineContents.Get(p.String) }
func (p *FilePosition) String() string {
 if rt.SourceDefaultUnixPathMarkedKnown(p.file){v,k:=sourceDiagnosticPositionString(p);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FilePosition string"})};return v}
    return p.sourceString.Get(func()string{
        // Original FilePosition lazy toString: file.getFileName
        // then raw vline and col (not separate Line/Column getters).
        return fmt.Sprintf("%s@%d.%d",rt.Str(pathOrNull(p.file.GetFileName())),p.vline,p.col)
    })
}
func (p *FilePosition) DeltaColumn(delta int) Position {
	return NewFilePosition(p.file, p.vline, p.col+delta)
}
func (*FilePosition) ProductPrefix() string    { return "FilePosition" }
func (p *FilePosition) ProductElements() []any { return []any{pathOrNull(p.file), p.vline, p.col} }

type FilePositionObjT struct{ _ byte }

var FilePositionObj = &FilePositionObjT{}

func (*FilePositionObjT) Apply(pos rt.Tuple2[int, int], file *rt.Path) *FilePosition {
	return NewFilePosition(file, pos.F1, pos.F2)
}

// VirtualPosition is a virtual position that can be used for nodes that do not naturally have a
// position like, e.g., synthesized nodes. identifier is the string identifying the position.
type VirtualPosition struct{ identifier string }

func NewVirtualPosition(identifier string) *VirtualPosition { return &VirtualPosition{identifier} }
func (*VirtualPosition) Is_Position()                       {}
func (p *VirtualPosition) Identifier() string               { return p.identifier }
func (p *VirtualPosition) String() string                   { return p.identifier }
func (p *VirtualPosition) DeltaColumn(int) Position         { return p }
func (*VirtualPosition) ProductPrefix() string              { return "VirtualPosition" }
func (p *VirtualPosition) ProductElements() []any           { return []any{p.identifier} }
