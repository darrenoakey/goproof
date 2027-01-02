// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/dependencyAnalysis/DependencyAnalysisSourceInfo.scala

package silver

import (
	"strconv"
	"strings"
	"sync/atomic"

	"gobra-direct/viper/rt"
)

// DependencyAnalysisSourceInfoObjT is the object DependencyAnalysisSourceInfo.
type DependencyAnalysisSourceInfoObjT struct{ _ byte }

var DependencyAnalysisSourceInfoObj = &DependencyAnalysisSourceInfoObjT{}

// ExtractPositionString is DependencyAnalysisSourceInfo.extractPositionString.
func (*DependencyAnalysisSourceInfoObjT) ExtractPositionString(p Position) string {
	switch p := p.(type) {
	case *NoPositionT:
		return "???"
	case AbstractSourcePosition:
		return dependencyAnalysisFileName(p.File()) + " @ line " + strconv.Itoa(p.Line())
	case *FilePosition:
		return dependencyAnalysisFileName(p.File()) + " @ line " + strconv.Itoa(p.Line())
	case HasLineColumn:
		return "line " + strconv.Itoa(p.Line())
	case *VirtualPosition:
		return "label " + p.Identifier()
	}
	if p == nil {
		panic(&rt.MatchError{Throwable: rt.Throwable{Name: "scala.MatchError", Msg: "null"}})
	}
	panic(rt.NewMatchError(p))
}

func dependencyAnalysisFileName(file *rt.Path) string {
	if file == nil {
		panic(&rt.Throwable{Name: "java.lang.NullPointerException"})
	}
	name := file.GetFileName()
	if name == nil {
		panic(&rt.Throwable{Name: "java.lang.NullPointerException"})
	}
	return name.String()
}

// CreateAnalysisSourceInfo is DependencyAnalysisSourceInfo.createAnalysisSourceInfo(node).
func (*DependencyAnalysisSourceInfoObjT) CreateAnalysisSourceInfo(node Node) DependencyAnalysisSourceInfo {
	if i, ok := node.(Infoed); ok {
		if dependencyAnalysisInfo(i.Info()).IsDefined() {
			return dependencyAnalysisInfo(i.Info()).Get()
		}
	}
	switch n := node.(type) {
	case Stmt:
		return NewStmtDependencyAnalysisSourceInfo(n, n.Pos())
	case Exp:
		return NewExpDependencyAnalysisSourceInfo(n, n.Pos())
	default:
		return DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo2("Unknown", NoPosition)
	}
}

func dependencyAnalysisInfo(info Info) rt.Option[DependencyAnalysisSourceInfo] {
	if info == nil {
		panic(&rt.Throwable{Name: "java.lang.NullPointerException"})
	}
	return Info_GetUniqueInfo[DependencyAnalysisSourceInfo](info)
}

// CreateAnalysisSourceInfo2 is DependencyAnalysisSourceInfo.createAnalysisSourceInfo(description, pos).
func (*DependencyAnalysisSourceInfoObjT) CreateAnalysisSourceInfo2(description string, pos Position) DependencyAnalysisSourceInfo {
	return NewStringDependencyAnalysisSourceInfo(description, pos)
}

// The source info corresponds to the representation of dependency nodes on the user-level. That is, all lower level nodes
// with the same source info are ultimately presented to the user as one single node.
// Each Viper node should be associated with such a source info such that lifting the lower level graph to the user level works correctly.
type DependencyAnalysisSourceInfo interface {
	Info
	Is_DependencyAnalysisSourceInfo()
	// String: override def toString: String = getPositionString
	String() string
	GetDescription() string
	GetLineNumber() rt.Option[int]
	GetPositionString() string
	GetPosition() Position
}

// DependencyAnalysisSourceInfoBase holds the default members of the trait.
type DependencyAnalysisSourceInfoBase struct {
	rt.SelfHolder
}

func (*DependencyAnalysisSourceInfoBase) Is_DependencyAnalysisSourceInfo() {}

// GetLineNumber is DependencyAnalysisSourceInfo.getLineNumber.
func (b *DependencyAnalysisSourceInfoBase) GetLineNumber() rt.Option[int] {
	if column, ok := b.Self().(DependencyAnalysisSourceInfo).GetPosition().(HasLineColumn); ok {
		return rt.Some(column.Line())
	}
	return rt.None[int]()
}

// GetPositionString is DependencyAnalysisSourceInfo.getPositionString.
func (b *DependencyAnalysisSourceInfoBase) GetPositionString() string {
	return DependencyAnalysisSourceInfoObj.ExtractPositionString(b.Self().(DependencyAnalysisSourceInfo).GetPosition())
}

// String is the trait's override def toString: String = getPositionString.
func (b *DependencyAnalysisSourceInfoBase) String() string {
	return b.Self().(DependencyAnalysisSourceInfo).GetPositionString()
}

// Comment is the default info comment.
func (*DependencyAnalysisSourceInfoBase) Comment() []string { return nil }

// IsCached is the default info isCached.
func (*DependencyAnalysisSourceInfoBase) IsCached() bool { return false }

// Denotes the absence of a source info. Should only be used for internal nodes that are hidden from users anyways.
type NoDependencyAnalysisSourceInfo struct {
	DependencyAnalysisSourceInfoBase
	_ byte
}

func NewNoDependencyAnalysisSourceInfo() *NoDependencyAnalysisSourceInfo {
	x := &NoDependencyAnalysisSourceInfo{}
	x.InitSelf(x)
	return x
}

func (x *NoDependencyAnalysisSourceInfo) Is_Info()               {}
func (x *NoDependencyAnalysisSourceInfo) GetPosition() Position  { return NoPosition }
func (x *NoDependencyAnalysisSourceInfo) GetDescription() string { return "" }

// ExpDependencyAnalysisSourceInfo denotes a node that has a Viper-level expression as its source.
type ExpDependencyAnalysisSourceInfo struct {
	DependencyAnalysisSourceInfoBase
    sourceQuantifiedInfoOwner *ExpDependencyAnalysisSourceInfo
    sourceAnalysisExp *sourceSiliconExpDependencyOwner
	source Exp
	pos    Position
}

func NewExpDependencyAnalysisSourceInfo(source Exp, pos Position) *ExpDependencyAnalysisSourceInfo {
	x := &ExpDependencyAnalysisSourceInfo{source: source, pos: pos}
	x.InitSelf(x)
	return x
}

func (*ExpDependencyAnalysisSourceInfo) Is_Info()        {}
func (x *ExpDependencyAnalysisSourceInfo) Source() Exp { x.requireSourceSiliconExpDependency(); return x.source }
func (x *ExpDependencyAnalysisSourceInfo) Pos() Position { x.requireSourceSiliconExpDependency(); return x.pos }
func (x *ExpDependencyAnalysisSourceInfo) String() string {
    if x.sourceAnalysisExp!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExpDependencyAnalysisSourceInfo native formatter/product held"})}
	return x.GetDescription() + " (" + x.GetPositionString() + ")"
}
func (x *ExpDependencyAnalysisSourceInfo) GetPosition() Position { x.requireSourceSiliconExpDependency(); return x.pos }
func (x *ExpDependencyAnalysisSourceInfo) GetDescription() string {
    if x.sourceAnalysisExp!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExpDependencyAnalysisSourceInfo native formatter/product held"})}
	return strings.ReplaceAll(x.source.String(), "\n", "\t")
}
func (*ExpDependencyAnalysisSourceInfo) ProductPrefix() string {
	return "ExpDependencyAnalysisSourceInfo"
}
func (x *ExpDependencyAnalysisSourceInfo) ProductElements() []any {
    if x.sourceAnalysisExp!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source ExpDependencyAnalysisSourceInfo native formatter/product held"})}
	return []any{x.source, x.pos}
}

// StmtDependencyAnalysisSourceInfo denotes a node that has a Viper-level statement as its source.
type StmtDependencyAnalysisSourceInfo struct {
	DependencyAnalysisSourceInfoBase
	source Stmt
	pos    Position
}

func NewStmtDependencyAnalysisSourceInfo(source Stmt, pos Position) *StmtDependencyAnalysisSourceInfo {
	x := &StmtDependencyAnalysisSourceInfo{source: source, pos: pos}
	x.InitSelf(x)
	return x
}

func (*StmtDependencyAnalysisSourceInfo) Is_Info()        {}
func (x *StmtDependencyAnalysisSourceInfo) Source() Stmt  { return x.source }
func (x *StmtDependencyAnalysisSourceInfo) Pos() Position { return x.pos }
func (x *StmtDependencyAnalysisSourceInfo) String() string {
	return x.GetDescription() + " (" + x.GetPositionString() + ")"
}
func (x *StmtDependencyAnalysisSourceInfo) GetPosition() Position { return x.pos }
func (x *StmtDependencyAnalysisSourceInfo) GetDescription() string {
	return strings.ReplaceAll(x.source.String(), "\n", "\t")
}
func (*StmtDependencyAnalysisSourceInfo) ProductPrefix() string {
	return "StmtDependencyAnalysisSourceInfo"
}
func (x *StmtDependencyAnalysisSourceInfo) ProductElements() []any {
	return []any{x.source, x.pos}
}

// Can be used to create custom dependency nodes (with custom source info). We use this mainly for internal nodes to give them a
// description for debugging purposes.
type StringDependencyAnalysisSourceInfo struct {
	DependencyAnalysisSourceInfoBase
    sourceAssumeFalseOwner *StringDependencyAnalysisSourceInfo
    sourceAnalysisString *sourceAnalysisStringInfoOwner
	description string
	position    Position
}

func NewStringDependencyAnalysisSourceInfo(description string, position Position) *StringDependencyAnalysisSourceInfo {
	x := &StringDependencyAnalysisSourceInfo{description: description, position: position}
	x.InitSelf(x)
	return x
}

func (*StringDependencyAnalysisSourceInfo) Is_Info()              {}
func (x *StringDependencyAnalysisSourceInfo) Description() string { x.requireAnalysisStringInfo(); return x.description }
func (x *StringDependencyAnalysisSourceInfo) Position() Position { x.requireAnalysisStringInfo(); return x.position }
func (x *StringDependencyAnalysisSourceInfo) String() string {
    x.requireAnalysisStringInfo()
    if x.sourceAnalysisString!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source StringDependencyAnalysisSourceInfo formatter held"})}
	return x.GetDescription() + " (" + x.GetPositionString() + ")"
}
func (x *StringDependencyAnalysisSourceInfo) GetPosition() Position { x.requireAnalysisStringInfo(); return x.position }
func (x *StringDependencyAnalysisSourceInfo) GetDescription() string {
    x.requireAnalysisStringInfo()
    if x.sourceAnalysisString!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source StringDependencyAnalysisSourceInfo replaceAll held"})}
	return strings.ReplaceAll(x.description, "\n", "\t")
}
func (*StringDependencyAnalysisSourceInfo) ProductPrefix() string {
	return "StringDependencyAnalysisSourceInfo"
}
func (x *StringDependencyAnalysisSourceInfo) ProductElements() []any {
    if x.sourceAnalysisString!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source StringDependencyAnalysisSourceInfo raw product held"})}
	return []any{x.description, x.position}
}

// StringDependencyAnalysisSourceInfoObjT is the object StringDependencyAnalysisSourceInfo.
type StringDependencyAnalysisSourceInfoObjT struct {
	id atomic.Int32
    sourceAnalysisModule *sourceAnalysisStringInfoModule
    sourceAnalysisNativeAccessed bool
}

var StringDependencyAnalysisSourceInfoObj = &StringDependencyAnalysisSourceInfoObjT{}

// CreateUnique is StringDependencyAnalysisSourceInfo.createUnique.
func (o *StringDependencyAnalysisSourceInfoObjT) CreateUnique(description string, position Position) *StringDependencyAnalysisSourceInfo {
    if o.sourceAnalysisModule!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source dependency analysis createUnique held"})}
    o.sourceAnalysisNativeAccessed=true
	return NewStringDependencyAnalysisSourceInfo(description+"-"+strconv.Itoa(int(o.id.Add(1)-1)), position)
}

// CreateUniqueDefault applies createUnique's NoPosition default.
func (o *StringDependencyAnalysisSourceInfoObjT) CreateUniqueDefault(description string) *StringDependencyAnalysisSourceInfo {
    if o.sourceAnalysisModule!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source dependency analysis createUnique held"})}
    o.sourceAnalysisNativeAccessed=true
	return o.CreateUnique(description, NoPosition)
}
