// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/Position.scala at 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74.
package ast

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
)

// Position describes the position of occurrence of an AST node.
type Position interface {
	fmt.Stringer
	DeltaColumn(delta int32) Position
	position()
}

type noPosition struct{}

var NoPosition Position = noPosition{}

func (noPosition) position()                    {}
func (p noPosition) DeltaColumn(int32) Position { return p }
func (noPosition) String() string               { return "<no position>" }

// HasLineColumn references a numbered line and column.
type HasLineColumn interface {
	Position
	Line() int32
	Column() int32
}

func LineColumnLessOrEqual(pos, other HasLineColumn) bool {
	if pos.Line() < other.Line() {
		return true
	}
	if pos.Line() > other.Line() {
		return false
	}
	return pos.Column() <= other.Column()
}

type HasIdentifier interface {
	HasLineColumn
	ID() string
}

type LineColumnPosition struct{ line, column int32 }

func NewLineColumnPosition(line, column int32) LineColumnPosition {
	return LineColumnPosition{line: line, column: column}
}

func (LineColumnPosition) position()        {}
func (p LineColumnPosition) Line() int32    { return p.line }
func (p LineColumnPosition) Column() int32  { return p.column }
func (p LineColumnPosition) String() string { return lineColComponent(p) }
func (p LineColumnPosition) DeltaColumn(d int32) Position {
	return NewLineColumnPosition(p.line, p.column+d)
}

type AbstractSourcePosition interface {
	HasLineColumn
	File() *string
	Start() HasLineColumn
	End() HasLineColumn // nil translates None
}

func AbstractSourcePositionParts(p AbstractSourcePosition) (int32, int32) {
	return p.Line(), p.Column()
}

func fileName(file *string) (string, bool) {
	if file == nil {
		return "", false
	}
	if *file == "" {
		return "", true
	}
	s := strings.TrimRight(*file, string(os.PathSeparator))
	if s == filepath.VolumeName(s) {
		return "", false
	}
	return filepath.Base(s), true
}

func sourcePositionString(p AbstractSourcePosition) string {
	prefix := ""
	if name, ok := fileName(p.File()); ok {
		prefix = name + "@"
	}
	prefix += lineColComponent(p.Start())
	if e := p.End(); e != nil {
		return prefix + "--" + lineColComponent(e)
	}
	return prefix
}

func lineColComponent(p HasLineColumn) string {
	return fmt.Sprintf("%d.%d", p.Line(), p.Column())
}

func deltaSource(start, end HasLineColumn, d int32) (HasLineColumn, HasLineColumn) {
	start = start.DeltaColumn(d).(HasLineColumn)
	if end != nil {
		end = end.DeltaColumn(d).(HasLineColumn)
	}
	return start, end
}

type SourcePosition struct {
	file       *string
	start, end HasLineColumn
}

func NewSourcePosition(file *string, start, end HasLineColumn) SourcePosition {
	return SourcePosition{file: file, start: start, end: end}
}

func SourcePositionAt(file *string, line, column int32) SourcePosition {
	return NewSourcePosition(file, NewLineColumnPosition(line, column), nil)
}

func (SourcePosition) position()              {}
func (p SourcePosition) File() *string        { return p.file }
func (p SourcePosition) Start() HasLineColumn { return p.start }
func (p SourcePosition) End() HasLineColumn   { return p.end }
func (p SourcePosition) Line() int32          { return p.start.Line() }
func (p SourcePosition) Column() int32        { return p.start.Column() }
func (p SourcePosition) String() string       { return sourcePositionString(p) }
func (p SourcePosition) DeltaColumn(d int32) Position {
	start, end := deltaSource(p.start, p.end, d)
	return NewSourcePosition(p.file, start, end)
}
func (p SourcePosition) Equal(other Position) bool {
	v, ok := other.(SourcePosition)
	return ok && reflect.DeepEqual(p.file, v.file) && reflect.DeepEqual(p.start, v.start) && reflect.DeepEqual(p.end, v.end)
}

type IdentifierPosition struct {
	SourcePosition
	id string
}

func NewIdentifierPosition(file *string, start, end HasLineColumn, id string) IdentifierPosition {
	return IdentifierPosition{SourcePosition: NewSourcePosition(file, start, end), id: id}
}

func (p IdentifierPosition) ID() string { return p.id }
func (p IdentifierPosition) DeltaColumn(d int32) Position {
	start, end := deltaSource(p.Start(), p.End(), d)
	return NewIdentifierPosition(p.File(), start, end, p.id)
}

func (p IdentifierPosition) Equal(other Position) bool {
	v, ok := other.(IdentifierPosition)
	return ok && p.SourcePosition.Equal(v.SourcePosition) && p.id == v.id
}

// LineCol reads the FastParser's current line-offset array for every query.
type LineCol struct{ lineOffset func() []int32 }

func NewLineCol(lineOffset func() []int32) LineCol {
	return LineCol{lineOffset: lineOffset}
}

func (l LineCol) GetPos(index int32) (int32, int32) {
	offsets := l.lineOffset()
	if len(offsets) == 0 {
		return 1, 1
	}
	result := searchOffsets(offsets, index)
	if result >= 0 {
		return result + 1, index - offsets[result] + 1
	}
	line := -result - 2
	return line + 1, index - offsets[line] + 1
}

func searchOffsets(offsets []int32, index int32) int32 {
	low, high := int32(0), int32(len(offsets)-1)
	for low <= high {
		mid := int32(uint32(low+high) >> 1)
		switch {
		case offsets[mid] < index:
			low = mid + 1
		case offsets[mid] > index:
			high = mid - 1
		default:
			return mid
		}
	}
	return -(low + 1)
}

type TranslatedPosition struct{ pos AbstractSourcePosition }

func NewTranslatedPosition(pos AbstractSourcePosition) TranslatedPosition {
	return TranslatedPosition{pos: pos}
}
func (TranslatedPosition) position()              {}
func (p TranslatedPosition) File() *string        { return p.pos.File() }
func (p TranslatedPosition) Start() HasLineColumn { return p.pos.Start() }
func (p TranslatedPosition) End() HasLineColumn   { return p.pos.End() }
func (p TranslatedPosition) Line() int32          { return p.Start().Line() }
func (p TranslatedPosition) Column() int32        { return p.Start().Column() }
func (p TranslatedPosition) String() string       { return sourcePositionString(p) }
func (p TranslatedPosition) DeltaColumn(d int32) Position {
	return NewTranslatedPosition(p.pos.DeltaColumn(d).(AbstractSourcePosition))
}

type FilePosition struct {
	file      string
	line, col int32
}

func NewFilePosition(file string, line, col int32) FilePosition {
	return FilePosition{file: file, line: line, col: col}
}
func (FilePosition) position()              {}
func (p FilePosition) Line() int32          { return p.line }
func (p FilePosition) Column() int32        { return p.col }
func (p FilePosition) LineContents() string { return p.String() }
func (p FilePosition) String() string {
	name, ok := fileName(&p.file)
	if !ok {
		name = "null"
	}
	return fmt.Sprintf("%s@%d.%d", name, p.line, p.col)
}
func (p FilePosition) DeltaColumn(d int32) Position { return NewFilePosition(p.file, p.line, p.col+d) }

type VirtualPosition struct{ Identifier string }

func (VirtualPosition) position()                    {}
func (p VirtualPosition) String() string             { return p.Identifier }
func (p VirtualPosition) DeltaColumn(int32) Position { return p }
