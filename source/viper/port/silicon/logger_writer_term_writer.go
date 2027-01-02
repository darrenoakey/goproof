// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/writer/TermWriter.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
)

// The spray-json JsValue family is translated as plain Go values: a JsObject is a
// map[string]any, a JsArray is a jsArrayValue, JsString/JsNumber/JsBoolean are represented by
// the corresponding Go value and JsNull is nil, so that encoding/json prints them as spray-json does. The helper constructors below mirror the
// spray-json names.

type jsObject = map[string]any
type jsArrayValue []any

// jsNull is JsNull.
var jsNull any

func jsString(s string) any      { return s }
func jsBoolean(b bool) any       { return b }
func jsNumber(n int) any         { return n }
func jsNumberLong(n int64) any   { return n }
func jsArray(xs []any) jsArrayValue {
	return jsArrayValue(xs)
}

// termWriterBinaryOp is the pattern `b: BinaryOp[Term@unchecked]`.
type termWriterBinaryOp interface {
	Term
	Is_BinaryOp()
	P0() Term
	P1() Term
}

// termWriterUnaryOp is the pattern `u: UnaryOp[Term@unchecked]`.
type termWriterUnaryOp interface {
	Term
	Is_UnaryOp()
	P() Term
}

// termWriterOp is `op` of BinaryOp and UnaryOp: the overriding val, or else the default of the trait, which is the simple
// class name followed by suffix.
func termWriterOp(t Term, suffix string) string {
	if o, ok := t.(interface{ Op() string }); ok {
		return o.Op()
	}
	name := fmt.Sprintf("%T", t)
	return name[strings.LastIndexByte(name, '.')+1:] + suffix
}

// TermWriterT is the object TermWriter.
type TermWriterT struct{ _ byte }

var TermWriter = &TermWriterT{}

func (*TermWriterT) binary(op string, lhs any, rhs any) any {
	return jsObject{
		"type": jsString("binary"),
		"op":   jsString(op),
		"lhs":  lhs,
		"rhs":  rhs,
	}
}

func (*TermWriterT) unary(op string, p any) any {
	return jsObject{
		"type": jsString("unary"),
		"op":   jsString(op),
		"p":    p,
	}
}

func (w *TermWriterT) variable(id Identifier, sort Sort, isWildcard bool) any {
	return jsObject{
		"type":       jsString("variable"),
		"id":         jsString(id.Name()),
		"sort":       w.ToJSON(sort),
		"isWildcard": jsBoolean(isWildcard),
	}
}

// ToJSON renders a Sort as a JsValue.
func (w *TermWriterT) ToJSON(sort Sort) any {
	s := func(name string, elementsSort Sort) any {
		return jsObject{
			"id":           jsString(name),
			"elementsSort": w.ToJSON(elementsSort),
		}
	}

	switch x := sort.(type) {
	case *UnitT:
		return jsObject{"id": jsString("Unit")}
	case *Seq:
		return s("Seq", x.ElementsSort())
	case *Set:
		return s("Set", x.ElementsSort())
	case *Multiset:
		return s("Multiset", x.ElementsSort())
	case *UserSort:
		return jsObject{"id": jsString("UserSort"), "name": jsString(x.Id().Name())}
	case *FieldValueFunction:
		return jsObject{"id": jsString("FVF"),
			"fieldName": jsString(x.FieldName()), "elementSort": w.ToJSON(x.CodomainSort())}
	case *PredicateSnapFunction:
		return jsObject{"id": jsString("PSF"),
			"predName": jsString(x.PredName()), "elementSort": w.ToJSON(x.CodomainSort())}
	default:
		return jsObject{"id": jsString(sort.Id().Name())}
	}
}

// ToJSON2 renders a Term as a JsValue.
func (w *TermWriterT) ToJSON2(term Term) any {
	switch t := term.(type) {
	case termWriterBinaryOp:
		return w.binary(termWriterOp(t, ""), w.ToJSON2(t.P0()), w.ToJSON2(t.P1()))
	case termWriterUnaryOp:
		return w.unary(termWriterOp(t, ":"), w.ToJSON2(t.P()))
	}

	switch t := term.(type) {
	// TODO: do we need triggers and isGlobal?
	case *Quantification:
		// The null name of Scala is the empty string.
		name := jsNull
		if t.Name() != "" {
			name = jsString(t.Name())
		}
		return jsObject{
			"type":       jsString("quantification"),
			"quantifier": jsString(rt.Str(t.Q())),
			"vars":       w.jsArrayVars(t.Vars()),
			"body":       w.ToJSON2(t.Body()),
			"name":       name,
		}
	case *App:
		return jsObject{
			"type":       jsString("application"),
			"applicable": jsString(t.Applicable().Id().Name()),
			"args":       w.jsArrayTerms(t.Args()),
			"sort":       w.ToJSON(t.Sort()),
		}
	case *Lookup:
		return jsObject{
			"type":               jsString("lookup"),
			"field":              jsString(t.Field()),
			"fieldValueFunction": w.ToJSON2(t.Fvf()),
			"receiver":           w.ToJSON2(t.At()),
		}
	case *PredicateLookup:
		return jsObject{
			"type":                  jsString("predicateLookup"),
			"predicate":             jsString(t.Predname()),
			"predicateSnapFunction": w.ToJSON2(t.Psf()),
			"args":                  w.jsArrayTerms(t.Args()),
		}
	case *And:
		return jsObject{"type": jsString("and"), "terms": w.jsArrayTerms(t.Ts())}
	case *Or:
		return jsObject{"type": jsString("or"), "terms": w.jsArrayTerms(t.Ts())}
	case *Distinct:
		syms := make([]any, 0, t.Symbols().Len())
		for _, s := range t.Symbols().ToSeq() {
			syms = append(syms, jsString(s.Id().Name()))
		}
		return jsObject{"type": jsString("distinct"), "symbols": jsArray(syms)}
	case *Ite:
		return jsObject{
			"type":       jsString("ite"),
			"cond":       w.ToJSON2(t.T0()),
			"thenBranch": w.ToJSON2(t.T1()),
			"elseBranch": w.ToJSON2(t.T2()),
		}
	case *Var:
		return w.variable(t.Id(), t.Sort(), t.IsWildcard())
	case *SortWrapper:
		return jsObject{
			"type": jsString("sortWrapper"),
			"term": w.ToJSON2(t.T()),
			"sort": w.ToJSON(t.To()),
		}
	case *Let:
		bs := make([]any, 0, t.Bindings().Len())
		for _, kv := range t.Bindings().Entries() {
			bs = append(bs, jsObject{"var": w.ToJSON2(kv.F1), "value": w.ToJSON2(kv.F2)})
		}
		return jsObject{
			"type":     jsString("let"),
			"bindings": jsArray(bs),
			"body":     w.ToJSON2(t.Body()),
		}
	}

	switch l := term.(type) {
	case Literal:
		return jsObject{
			"type":  jsString("literal"),
			"sort":  w.ToJSON(l.Sort()),
			"value": jsString(l.String()),
		}
	case PermLiteral:
		// PermLiteral is not actually a Literal. This case can actually be reached
		// and we map PermLiterals to normal literals.
		return jsObject{
			"type":  jsString("literal"),
			"sort":  w.ToJSON(Perm),
			"value": jsString(l.String()),
		}
	}

	switch t := term.(type) {
	case *SeqRanged:
		return jsObject{"type": jsString("seqRanged"), "lhs": w.ToJSON2(t.P0()), "rhs": w.ToJSON2(t.P1())}
	case *SeqSingleton:
		return jsObject{"type": jsString("seqSingleton"), "value": w.ToJSON2(t.P())}
	case *SeqUpdate:
		return jsObject{
			"type":  jsString("seqUpdate"),
			"seq":   w.ToJSON2(t.T0()),
			"index": w.ToJSON2(t.T1()),
			"value": w.ToJSON2(t.T2()),
		}
	case *SingletonSet:
		return jsObject{"type": jsString("singletonSet"), "value": w.ToJSON2(t.P())}
	case *SingletonMultiset:
		return jsObject{"type": jsString("singletonMultiset"), "value": w.ToJSON2(t.P())}

	// TODO: What about domains?

	default:
		return jsObject{
			"type":  jsString("unstructrured"),
			"value": jsString(rt.Str(term)),
		}
	}
}

func (w *TermWriterT) jsArrayVars(vars []*Var) jsArrayValue {
	out := make([]any, 0, len(vars))
	for _, v := range vars {
		out = append(out, w.ToJSON2(v))
	}
	return jsArray(out)
}

func (w *TermWriterT) jsArrayTerms(ts []Term) jsArrayValue {
	out := make([]any, 0, len(ts))
	for _, t := range ts {
		out = append(out, w.ToJSON2(t))
	}
	return jsArray(out)
}
