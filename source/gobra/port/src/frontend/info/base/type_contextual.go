// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra frontend/info/base/Type.scala, contextual source and display.
package base

import (
	"strconv"

	ast "gobra-direct/ast/frontend"
	gobraantlr "gobra-direct/frontend/antlr"
)

// ContextualTypeContext is the `context: ExternalTypeInfo` field type of the contextual
// types below (DeclaredT, DomainT, AdtT, AdtClauseT, StructT, InterfaceT and
// Type.source). Scala names it ExternalTypeInfo; package base may only reference the
// members it calls (interfaceSymbType), so the Go interface with exactly that method set
// is ExternalTypeInfo in symbol_table.go and this alias keeps the field type name used
// throughout this file. The full trait is info.ExternalTypeInfo, which satisfies it.
type ContextualTypeContext = ExternalTypeInfo

// TypeIllegalArgumentException is the IllegalArgumentException from Scala require.
type TypeIllegalArgumentException struct { Message string }
func (e TypeIllegalArgumentException) Error() string { return e.Message }

type ContextualType interface {
	Type
	Context() ContextualTypeContext
}

type DeclaredT struct { *prettyType; decl ast.PTypeDecl; context ContextualTypeContext }
func NewDeclaredT(decl ast.PTypeDecl, context ContextualTypeContext) *DeclaredT {
	return &DeclaredT{newPrettyType(func() string { return typeDeclId(decl).Name }), decl, context}
}
func (t *DeclaredT) Decl() ast.PTypeDecl { return t.decl }
func (t *DeclaredT) Context() ContextualTypeContext { return t.context }

type DomainT struct { *prettyType; decl *ast.PDomainType; context ContextualTypeContext }
func NewDomainT(decl *ast.PDomainType, context ContextualTypeContext) *DomainT {
	return &DomainT{newPrettyType(func() string { return keyword(gobraantlr.GobraParserDOM) + "{...}" }), decl, context}
}
func (t *DomainT) Decl() *ast.PDomainType { return t.decl }
func (t *DomainT) Context() ContextualTypeContext { return t.context }

type AdtT struct {
	*prettyType
    sourceClauses *sourceAdtClauseTypeOwner
	clauses []*AdtClauseT
	decl *ast.PTypeDef
	context ContextualTypeContext
	adtDecl *ast.PAdtType
	declaredType *DeclaredT
}
func NewAdtT(clauses []*AdtClauseT, decl *ast.PTypeDef, context ContextualTypeContext) *AdtT {
	return &AdtT{prettyType:newPrettyType(func() string { return decl.Left.Name }),clauses:append([]*AdtClauseT(nil),clauses...),decl:decl,context:context,adtDecl:decl.Right.(*ast.PAdtType),declaredType:NewDeclaredT(decl,context)}
}
func (t *AdtT) Clauses() []*AdtClauseT { return append([]*AdtClauseT(nil), t.clauses...) }
func (t *AdtT) Decl() *ast.PTypeDef { return t.decl }
func (t *AdtT) Context() ContextualTypeContext { return t.context }
func (t *AdtT) AdtDecl() *ast.PAdtType { return t.adtDecl }
func (t *AdtT) DeclaredType() *DeclaredT { return t.declaredType }

type AdtFieldEntry struct { Name string; Type Type }
type AdtClauseT struct {
	*prettyType
    sourceFields *sourceAdtFieldsMap
	name string
	fields []AdtFieldEntry
	decl *ast.PAdtClause
	typeDecl *ast.PTypeDef
	context ContextualTypeContext
	adtDecl *ast.PAdtType
	typeMap map[string]Type
	declaredType *DeclaredT
}
func NewAdtClauseT(name string, fields []AdtFieldEntry, decl *ast.PAdtClause, typeDecl *ast.PTypeDef, context ContextualTypeContext) *AdtClauseT {
	owned := append([]AdtFieldEntry(nil), fields...)
	adtDecl, _ := typeDecl.Right.(*ast.PAdtType)
	if typeDecl.Right != nil { adtDecl = typeDecl.Right.(*ast.PAdtType) }
	typeMap := make(map[string]Type, len(fields))
	for _, field := range owned { typeMap[field.Name] = field.Type }
	return &AdtClauseT{prettyType:newPrettyType(func() string { return name }),name:name,fields:owned,decl:decl,typeDecl:typeDecl,context:context,adtDecl:adtDecl,typeMap:typeMap,declaredType:NewDeclaredT(typeDecl,context)}
}
func (t *AdtClauseT) Name() string { return t.name }
func (t *AdtClauseT) Fields() []AdtFieldEntry { return append([]AdtFieldEntry(nil), t.fields...) }
func (t *AdtClauseT) Decl() *ast.PAdtClause { return t.decl }
func (t *AdtClauseT) TypeDecl() *ast.PTypeDef { return t.typeDecl }
func (t *AdtClauseT) Context() ContextualTypeContext { return t.context }
func (t *AdtClauseT) AdtDecl() *ast.PAdtType { return t.adtDecl }
func (t *AdtClauseT) TypeMap() map[string]Type {
    if t.sourceFields!=nil{
        // The old public projection is native only. Actual source
        // keyed literal consumers use separate Contains/Apply.
        source:=t.ScopedSourceTypeMap()
        entries,known:=source.Entries()
        if !known{panic(sourceAdtFieldsUnavailable{})}
        out:=make(map[string]Type,len(entries))
        for _,entry:=range entries{out[entry.Key]=entry.Value}
        return out
    }
	out := make(map[string]Type, len(t.typeMap))
	for k, v := range t.typeMap { out[k] = v }
	return out
}
func (t *AdtClauseT) DeclaredType() *DeclaredT { return t.declaredType }
func (t *AdtClauseT) TypeAt(idx int) Type {
	if idx < 0 || idx >= len(t.fields) {
		panic(TypeIllegalArgumentException{Message:"requirement failed: index " + strconv.Itoa(idx) + " is not within range of ADT fields (size " + strconv.Itoa(len(t.fields)) + ")"})
	}
	return t.fields[idx].Type
}

type StructT struct { *prettyType; clauses StructClauseListMap; isGhost bool; decl *ast.PStructType; context ContextualTypeContext; sourceDerived *sourceStructDerivedTypeMaps }
func NewStructT(clauses StructClauseListMap, isGhost bool, decl *ast.PStructType, context ContextualTypeContext) *StructT {
	result:=&StructT{prettyType:newPrettyType(func() string { return clauses.pretty(isGhost) }),clauses:clauses,isGhost:isGhost,decl:decl,context:context}
    if clauses.sourceMarked{result.sourceDerived=&sourceStructDerivedTypeMaps{owner:result}}
    return result
}
func (t *StructT) Clauses() StructClauseListMap { return t.clauses }
func (t *StructT) IsGhost() bool { return t.isGhost }
func (t *StructT) Decl() *ast.PStructType { return t.decl }
func (t *StructT) Context() ContextualTypeContext { return t.context }
func (t *StructT) FieldsAndEmbedded() []StructTypeEntry { return t.clauses.fieldsAndEmbedded() }
func (t *StructT) Fields() []StructTypeEntry { return t.clauses.fields() }
func (t *StructT) Embedded() []StructTypeEntry { return t.clauses.embedded() }

type InterfaceT struct { *prettyType; decl *ast.PInterfaceType; context ContextualTypeContext }
func NewInterfaceT(decl *ast.PInterfaceType, context ContextualTypeContext) *InterfaceT {
	return &InterfaceT{newPrettyType(func() string { return interfacePretty(decl) }), decl, context}
}
func (t *InterfaceT) Decl() *ast.PInterfaceType { return t.decl }
func (t *InterfaceT) Context() ContextualTypeContext { return t.context }
func (t *InterfaceT) IsEmpty() bool { return interfaceIsEmpty(t.decl) }

// TypeSource follows the original tail-recursive cases verbatim. In particular,
// its two ghost branches tail-call source(t), not source(t.elem).
func TypeSource(t Type) (ast.PNode, ContextualTypeContext, bool) {
	for {
		switch value := t.(type) {
		case *DeclaredT: return value.decl, value.context, true
		case *ArrayT: t = value.elem
		case *SliceT: t = value.elem
		case *VariadicT: t = value.elem
		case *OptionT: t = value.elem
		case *DomainT: return value.decl, value.context, true
		case PointerT: t = value.Elem()
		case *ChannelT: t = value.elem
		case *StructT: return value.decl, value.context, true
		case *InterfaceT: return value.decl, value.context, true
		case *GhostSliceT: continue
		case GhostCollectionType: continue
		default: return nil, nil, false
		}
	}
}
