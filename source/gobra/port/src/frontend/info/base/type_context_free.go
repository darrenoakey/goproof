// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra frontend/info/base/Type.scala, remaining context-free values.
package base

import (
	"strings"

	gobraantlr "gobra-direct/frontend/antlr"
	"gobra-direct/frontend/sourcebase"
)

type PointerT interface {
	Elem() Type
	isPointerT()
}

func UnapplyPointerT(pointer PointerT) (Type, bool) { return pointer.Elem(), true }

type ActualPointerT struct{ *prettyType; elem Type }
func NewActualPointerT(elem Type) *ActualPointerT {
	return &ActualPointerT{newPrettyType(func() string { return "*" + mustPretty(elem) }), elem}
}
func (t *ActualPointerT) Elem() Type { return t.elem }
func (*ActualPointerT) isPointerT() {}

type GhostPointerT struct{ *prettyType; elem Type }
func NewGhostPointerT(elem Type) *GhostPointerT {
	return &GhostPointerT{newPrettyType(func() string { return keyword(gobraantlr.GobraParserGPOINTER) + "[" + mustPretty(elem) + "]" }), elem}
}
func (t *GhostPointerT) Elem() Type { return t.elem }
func (*GhostPointerT) isPointerT() {}
func (*GhostPointerT) isGhostType() {}

type ChannelModus uint8
const (
	Bi ChannelModus = iota
	Recv
	Send
)

func (mode ChannelModus) String() string {
	switch mode {
	case Bi:
		return keyword(gobraantlr.GobraParserCHAN)
	case Recv:
		return keyword(gobraantlr.GobraParserRECEIVE) + keyword(gobraantlr.GobraParserCHAN)
	case Send:
		return keyword(gobraantlr.GobraParserCHAN) + keyword(gobraantlr.GobraParserRECEIVE)
	default:
		panic("not a ChannelModus")
	}
}

type ChannelT struct{ *prettyType; elem Type; mod ChannelModus }
func NewChannelT(elem Type, mod ChannelModus) *ChannelT {
	return &ChannelT{newPrettyType(func() string { return mod.String() + " " + mustPretty(elem) }), elem, mod}
}
func (t *ChannelT) Elem() Type { return t.elem }
func (t *ChannelT) Mod() ChannelModus { return t.mod }

type GhostType interface{ Type; isGhostType() }
type GhostCollectionType interface{ GhostType; Elem() Type; isGhostCollectionType() }
type GhostUnorderedCollectionType interface{ GhostCollectionType; isGhostUnorderedCollectionType() }

type assertionT struct{ *prettyType }
type permissionT struct{ *prettyType }
func (*assertionT) isGhostType() {}
func (*permissionT) isGhostType() {}
var AssertionT GhostType = &assertionT{newPrettyType(func() string { return "assertion" })}
var PermissionT GhostType = &permissionT{newPrettyType(func() string { return "perm" })}

// IsPermissionT reports whether t is the PermissionT case object. Scala matches case
// objects by pattern (`case PermissionT =>`); the singleton struct is unexported, so
// this predicate is the exported form of that pattern for other packages.
func IsPermissionT(t Type) bool { _, ok := t.(*permissionT); return ok }

type GhostSliceT struct{ *prettyType; elem Type }
func NewGhostSliceT(elem Type) *GhostSliceT {
	return &GhostSliceT{newPrettyType(func() string { return keyword(gobraantlr.GobraParserGHOST) + " []" + mustPretty(elem) }), elem}
}
func (t *GhostSliceT) Elem() Type { return t.elem }
func (*GhostSliceT) isGhostType() {}

type unaryGhostCollection struct{ *prettyType; elem Type }
func (t *unaryGhostCollection) Elem() Type { return t.elem }
func (*unaryGhostCollection) isGhostType() {}
func (*unaryGhostCollection) isGhostCollectionType() {}
func newUnaryGhostCollection(token int, elem Type) *unaryGhostCollection {
	return &unaryGhostCollection{newPrettyType(func() string { return keyword(token) + "[" + mustPretty(elem) + "]" }), elem}
}

type SequenceT struct{ *unaryGhostCollection }
type SetT struct{ *unaryGhostCollection }
type MultisetT struct{ *unaryGhostCollection }
func NewSequenceT(elem Type) *SequenceT { return &SequenceT{newUnaryGhostCollection(gobraantlr.GobraParserSEQ, elem)} }
func NewSetT(elem Type) *SetT { return &SetT{newUnaryGhostCollection(gobraantlr.GobraParserSET, elem)} }
func NewMultisetT(elem Type) *MultisetT { return &MultisetT{newUnaryGhostCollection(gobraantlr.GobraParserMSET, elem)} }
func (*SetT) isGhostUnorderedCollectionType() {}
func (*MultisetT) isGhostUnorderedCollectionType() {}

type MathMapT struct{ *prettyType; key, elem Type }
func NewMathMapT(key, elem Type) *MathMapT {
	return &MathMapT{newPrettyType(func() string { return keyword(gobraantlr.GobraParserDICT) + "[" + mustPretty(key) + "]" + mustPretty(elem) }), key, elem}
}
func (t *MathMapT) Key() Type { return t.key }
func (t *MathMapT) Elem() Type { return t.elem }
func (*MathMapT) isGhostType() {}
func (*MathMapT) isGhostCollectionType() {}
func (*MathMapT) isGhostUnorderedCollectionType() {}

type FunctionT struct{
    *prettyType
    args []Type
    result Type
    sourceVector ScopedSourceFrontendTypeVector
    sourceOwner *FunctionT
}
func NewFunctionT(args []Type, result Type) *FunctionT {
	owned := append([]Type(nil), args...)
	return &FunctionT{prettyType:newPrettyType(func() string { return keyword(gobraantlr.GobraParserFUNC) + "(" + commaTypes(owned) + ") " + mustPretty(result) }),args:owned,result:result}
}
func (t *FunctionT) Args() []Type { return append([]Type(nil), t.args...) }
func (t *FunctionT) Result() Type { return t.result }

type PredT struct{
    *prettyType
    args []Type
    sourceVector ScopedSourceFrontendTypeVector
    sourceOwner *PredT
}
func NewPredT(args []Type) *PredT {
	owned := append([]Type(nil), args...)
	return &PredT{prettyType:newPrettyType(func() string { return keyword(gobraantlr.GobraParserPRED) + "(" + commaTypes(owned) + ")" }),args:owned}
}
func (t *PredT) Args() []Type { return append([]Type(nil), t.args...) }

type InternalTupleT struct{
    *prettyType
    ts []Type
    sourceVector ScopedSourceFrontendTypeVector
    sourceOwner *InternalTupleT
}
func NewInternalTupleT(ts []Type) *InternalTupleT {
	owned := append([]Type(nil), ts...)
	return &InternalTupleT{prettyType:newPrettyType(func() string { return "(" + commaTypes(owned) + ")" }),ts:owned}
}
func (t *InternalTupleT) Ts() []Type { return append([]Type(nil), t.ts...) }

type InternalSingleMulti struct {
	sin Type
	mul *InternalTupleT
	attributeNode *sourcebase.AttributeNode
}
func NewInternalSingleMulti(sin Type, mul *InternalTupleT) *InternalSingleMulti {
	return &InternalSingleMulti{sin: sin, mul: mul, attributeNode: &sourcebase.AttributeNode{}}
}
func (t *InternalSingleMulti) AttributeNode() *sourcebase.AttributeNode { return t.attributeNode }
func (t *InternalSingleMulti) Sin() Type { return t.sin }
func (t *InternalSingleMulti) Mul() *InternalTupleT { return t.mul }
func (*InternalSingleMulti) isGobraType() {}
func (t *InternalSingleMulti) String() string {
	return "InternalSingleMulti(" + mustPretty(t.sin) + "," + mustPretty(t.mul) + ")"
}

func commaTypes(types []Type) string {
	parts := make([]string, len(types))
	for i, t := range types { parts[i] = mustPretty(t) }
	return strings.Join(parts, ",")
}

type TypeContext uint8
const (
	Argument TypeContext = iota
	Assign
	Single
)
func (context TypeContext) Unapply(arg Type) (Type, bool) {
	switch context {
	case Argument:
		switch t := arg.(type) {
		case *InternalSingleMulti:
			return t.sin, true
		case *unknownType:
			return nil, false
		default:
			return t, true
		}
	case Assign:
		switch t := arg.(type) {
		case *InternalSingleMulti:
			return t.mul, true
		case *unknownType:
			return nil, false
		default:
			return t, true
		}
	case Single:
		switch t := arg.(type) {
		case *InternalSingleMulti:
			return t.sin, true
		case *InternalTupleT, *unknownType:
			return nil, false
		default:
			return t, true
		}
	default:
		panic("not a TypeContext")
	}
}
