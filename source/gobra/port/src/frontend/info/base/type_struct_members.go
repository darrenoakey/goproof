// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra frontend/info/base/Type.scala, ordered struct clauses and declaration roles.
package base

import (
	"strings"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
	gobraantlr "gobra-direct/frontend/antlr"
)

type StructClauseT interface {
	Typ() Type
	IsGhost() bool
	String() string
}

type structClauseValue struct {
	*prettyType
	typ Type
	ghost bool
}
// newStructClauseValue renders `override lazy val toString: String = typ.toString`,
// i.e. the clause's own type, not its enclosing struct type.
func newStructClauseValue(typ Type, ghost bool) *structClauseValue {
	return &structClauseValue{newPrettyType(func() string { return mustPretty(typ) }), typ, ghost}
}
func (c *structClauseValue) Typ() Type { return c.typ }
func (c *structClauseValue) IsGhost() bool { return c.ghost }

type StructFieldT struct{ *structClauseValue }
type StructEmbeddedT struct{ *structClauseValue }
func NewStructFieldT(typ Type, ghost bool) *StructFieldT { return &StructFieldT{newStructClauseValue(typ, ghost)} }
func NewStructEmbeddedT(typ Type, ghost bool) *StructEmbeddedT { return &StructEmbeddedT{newStructClauseValue(typ, ghost)} }

type StructClauseEntry struct {
	Name string
	Clause StructClauseT
}

type StructTypeEntry struct {
	Name string
	Typ Type
}

// StructClauseListMap is the ordered immutable ListMap of the original. A ListMap
// keeps the first insertion position of a key and later put operations replace
// the value in place, which is what construction from a Vector of pairs does.
type StructClauseListMap struct{
    entries []StructClauseEntry
    sourceRoot *sourceStructClauseMapNode
    sourceMarked bool
}
func NewStructClauseListMap(entries []StructClauseEntry) StructClauseListMap {
	out := make([]StructClauseEntry, 0, len(entries))
	offsets := make(map[string]int, len(entries))
	for _, entry := range entries {
		if idx, found := offsets[entry.Name]; found {
			out[idx] = entry
			continue
		}
		offsets[entry.Name] = len(out)
		out = append(out, entry)
	}
	return StructClauseListMap{entries:out}
}
func (m StructClauseListMap) Entries() []StructClauseEntry {
    if m.sourceMarked{return sourceStructClauseMapEntries(m.sourceRoot)}
    return append([]StructClauseEntry(nil),m.entries...)
}

func (m StructClauseListMap) fieldsAndEmbedded() []StructTypeEntry { return m.extractTypes(nil) }
func (m StructClauseListMap) fields() []StructTypeEntry { return m.extractTypes(isStructField) }
func (m StructClauseListMap) embedded() []StructTypeEntry {
	return m.extractTypes(func(clause StructClauseT) bool { return !isStructField(clause) })
}
func isStructField(clause StructClauseT) bool {
	_, ok := clause.(*StructFieldT)
	return ok
}
func (m StructClauseListMap) extractTypes(predicate func(StructClauseT) bool) []StructTypeEntry {
    entries:=m.entries
    if m.sourceMarked{entries=m.Entries()}
	out := make([]StructTypeEntry, 0, len(entries))
	for _, clause := range entries {
		if predicate == nil || predicate(clause.Clause) {
			out = append(out, StructTypeEntry{clause.Name, clause.Clause.Typ()})
		}
	}
	return out
}
func (m StructClauseListMap) pretty(isGhost bool) string {
	ghostPrefix := keyword(gobraantlr.GobraParserGHOST) + " "
    entries:=m.entries
    if m.sourceMarked{entries=m.Entries()}
	fields := make([]string, 0, len(entries))
	for _, clause := range entries {
		prefix := ""
		if clause.Clause.IsGhost() { prefix = ghostPrefix }
		fields = append(fields, prefix + clause.Name + " " + clause.Clause.String())
	}
	prefix := ""
	if isGhost { prefix = ghostPrefix }
	return prefix + keyword(gobraantlr.GobraParserSTRUCT) + "{ " + strings.Join(fields, "; ") + " }"
}

// typeDeclId preserves the two concrete cases of sealed Ast.scala PTypeDecl.
func typeDeclId(decl ast.PTypeDecl) *ast.PIdnDef {
	switch decl := decl.(type) {
	case *ast.PTypeDef:
		return decl.Left
	case *ast.PTypeAlias:
		return decl.Left
	default:
		panic("not a PTypeDecl")
	}
}

func interfaceIsEmpty(decl *ast.PInterfaceType) bool {
	return decl.MethSpecs.Len() == 0 && decl.PredSpecs.Len() == 0 && decl.Embedded.Len() == 0
}

func interfacePretty(decl *ast.PInterfaceType) string {
	iface := keyword(gobraantlr.GobraParserINTERFACE)
	if interfaceIsEmpty(decl) { return iface + "{}" }
	methods := make([]string, decl.MethSpecs.Len())
	for i, method := range decl.MethSpecs.Values() { methods[i] = method.Id.Name }
	return iface + "{ " + strings.Join(methods, ", ") + " }"
}

// AbstractTypeTyping is the minimal Kiama partial-function surface needed by AbstractType.
// Keeping it local avoids the sourcebase <- translator/util <- ast/internal package cycle.
type AbstractTypeTyping interface {
	IsDefinedAt([]Type) bool
	Lift() func([]Type) (*FunctionT, bool)
}

// An allocation witness, not an evaluation scope or callback code address.
// Nonzero width gives distinct live allocations distinct identities.
type scopedAbstractTypingProduct struct{ witness byte }

type AbstractType struct {
	*prettyType
	messages func(ast.PNode, []Type) []sourcebase.Message
	typing AbstractTypeTyping
	scopedProduct *scopedAbstractTypingProduct
}

func NewAbstractType(messages func(ast.PNode, []Type) []sourcebase.Message, typing AbstractTypeTyping) *AbstractType {
	return &AbstractType{prettyType: newPrettyType(func() string { return "abstract" }), messages: messages, typing: typing}
}

// NewAbstractTypeWithFreshScopedTyping certifies the pinned constructor
// path: every call supplies a newly constructed typing partial function.
// It must not be used to rewrap an existing Scala callback product.
func NewAbstractTypeWithFreshScopedTyping(messages func(ast.PNode, []Type) []sourcebase.Message, typing AbstractTypeTyping) *AbstractType {
	t := NewAbstractType(messages, typing)
	t.scopedProduct = new(scopedAbstractTypingProduct)
	return t
}

// SameScopedCallbackProduct reports raw-product equality only when both
// values came from the certified constructor. Immutable native value
// copies retain both callbacks and the witness; ordinary constructors
// cannot acquire the witness by exporting or rebuilding callbacks.
func (t *AbstractType) SameScopedCallbackProduct(other *AbstractType) (same, known bool) {
	if t == nil || other == nil || t.scopedProduct == nil || other.scopedProduct == nil {
		return false, false
	}
	return t.scopedProduct == other.scopedProduct, true
}
func (t *AbstractType) Messages() func(ast.PNode, []Type) []sourcebase.Message { return t.messages }
func (t *AbstractType) Typing() AbstractTypeTyping { return t.typing }
