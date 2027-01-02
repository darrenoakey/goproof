// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra frontend/info/base/Type.scala, primitive and context-free values.
package base

import (
	"math/big"
	"strings"
	"sync"

	gobraantlr "gobra-direct/frontend/antlr"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type Type interface {
	isGobraType()
	AttributeNode() *sourcebase.AttributeNode
}

type prettyType struct {
	mu sync.Mutex
	ready bool
	text string
	pretty func() string
	attributeNode *sourcebase.AttributeNode
}

func (*prettyType) isGobraType() {}
func (p *prettyType) String() string {
	p.mu.Lock()
	defer p.mu.Unlock()
	if !p.ready {
		p.text = p.pretty()
		p.ready = true
	}
	return p.text
}

func (p *prettyType) AttributeNode() *sourcebase.AttributeNode { return p.attributeNode }
func newPrettyType(pretty func() string) *prettyType {
	return &prettyType{pretty: pretty, attributeNode: &sourcebase.AttributeNode{}}
}

func keyword(tokenType int) string {
	gobraantlr.GobraParserInit()
	data := &gobraantlr.GobraParserParserStaticData
	// Vocabulary.getLiteralName / getSymbolicName both yield null outside the
	// vocabulary; the port represents that null as the empty string.
	literal, symbolic := "", ""
	if tokenType >= 0 && tokenType < len(data.LiteralNames) { literal = data.LiteralNames[tokenType] }
	if tokenType >= 0 && tokenType < len(data.SymbolicNames) { symbolic = data.SymbolicNames[tokenType] }
	// `token ${getSymbolicName(tokenType)} has no literal name`: a null symbolic name
	// is rendered by string interpolation as the empty string, exactly as here.
	util.ViolationCondition(literal != "", func() string { return "token " + symbolic + " has no literal name" })
	return strings.TrimSuffix(strings.TrimPrefix(literal, "'"), "'")
}

type unknownType struct{ *prettyType }
type voidType struct{ *prettyType }
type nilType struct{ *prettyType }
type booleanType struct{ *prettyType }
type stringType struct{ *prettyType }
type sortType struct{ *prettyType }

var UnknownType Type = &unknownType{newPrettyType(func() string {return "unknown"})}
var VoidType Type = &voidType{newPrettyType(func() string {return "void"})}
var NilType Type = &nilType{newPrettyType(func() string {return keyword(gobraantlr.GobraParserNIL_LIT)})}
var BooleanT Type = &booleanType{newPrettyType(func() string {return "bool"})}
var StringT Type = &stringType{newPrettyType(func() string {return "string"})}

// IsStringT reports whether t is the StringT case object; see IsPermissionT.
func IsStringT(t Type) bool { _, ok := t.(*stringType); return ok }
var SortT Type = &sortType{newPrettyType(func() string {return "Type"})}

type IntT struct{ *prettyType; kind util.IntegerKind }
func NewIntT(kind util.IntegerKind) *IntT {
	return &IntT{newPrettyType(kind.Name), kind}
}
func (t *IntT) Kind() util.IntegerKind { return t.kind }

type FloatT interface{ Type; isFloatType() }
type TypedFloatT interface{ FloatT; isTypedFloatType() }
type unboundedFloatT struct{ *prettyType }
type float32T struct{ *prettyType }
type float64T struct{ *prettyType }
func (*unboundedFloatT) isFloatType() {}
func (*float32T) isFloatType() {}
func (*float64T) isFloatType() {}
func (*float32T) isTypedFloatType() {}
func (*float64T) isTypedFloatType() {}
var UnboundedFloatT FloatT = &unboundedFloatT{newPrettyType(func() string {return "unbounded float"})}
var Float32T TypedFloatT = &float32T{newPrettyType(func() string {return "float32"})}
var Float64T TypedFloatT = &float64T{newPrettyType(func() string {return "float64"})}

type ArrayT struct{ *prettyType; length *big.Int; elem Type }
func NewArrayT(length *big.Int, elem Type) *ArrayT {
	if length.Sign() < 0 { panic(TypeIllegalArgumentException{Message: "requirement failed: The length of an array must be non-negative"}) }
	owned := new(big.Int).Set(length)
	return &ArrayT{newPrettyType(func() string { return "[" + owned.String() + "]" + mustPretty(elem) }), owned, elem}
}
func (t *ArrayT) Length() *big.Int { return new(big.Int).Set(t.length) }
func (t *ArrayT) Elem() Type { return t.elem }

type SliceT struct{ *prettyType; elem Type }
func NewSliceT(elem Type) *SliceT {
	return &SliceT{newPrettyType(func() string {return "[]" + mustPretty(elem)}), elem}
}
func (t *SliceT) Elem() Type { return t.elem }

type VariadicT struct{ *prettyType; elem Type }
func NewVariadicT(elem Type) *VariadicT {
	return &VariadicT{newPrettyType(func() string {return "..." + mustPretty(elem)}), elem}
}
func (t *VariadicT) Elem() Type { return t.elem }

type OptionT struct{ *prettyType; elem Type }
func NewOptionT(elem Type) *OptionT {
	return &OptionT{newPrettyType(func() string {return keyword(gobraantlr.GobraParserOPT) + "[" + mustPretty(elem) + "]"}), elem}
}
func (t *OptionT) Elem() Type { return t.elem }

type MapT struct{ *prettyType; key, elem Type }
func NewMapT(key, elem Type) *MapT {
	return &MapT{newPrettyType(func() string {return keyword(gobraantlr.GobraParserMAP) + "[" + mustPretty(key) + "]" + mustPretty(elem)}), key, elem}
}
func (t *MapT) Key() Type { return t.key }
func (t *MapT) Elem() Type { return t.elem }

// mustPretty delegates explicit type string conversion. A case whose Scala
// class uses generated Product rendering must supply its own mapped String.
func mustPretty(t Type) string {
	if t == nil { return "null" }
	return t.(interface{ String() string }).String()
}
