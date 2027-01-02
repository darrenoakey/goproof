// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/reporting/DomainInterpreter.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// AbstractInterpreter is the most generic form of interpreter.
//
// The type parameters are E (input type), I (info object type) and T (result type).
type AbstractInterpreter[E, I, T any] interface {
	Is_AbstractInterpreter()
	Interpret(entry E, info I) T
}

// ModelInterpreter is an AbstractInterpreter over ExtractedModelEntry.
type ModelInterpreter[T, I any] interface {
	AbstractInterpreter[ExtractedModelEntry, I, T]
	Is_ModelInterpreter()
}

// DomainInterpreter is an AbstractInterpreter over DomainValueEntry.
type DomainInterpreter[T, I any] interface {
	AbstractInterpreter[*DomainValueEntry, I, T]
	Is_DomainInterpreter()
}

// IdentityInterpreter is the identity interpreter.
type IdentityInterpreter struct{ _ byte }

// NewIdentityInterpreter constructs an IdentityInterpreter.
func NewIdentityInterpreter() *IdentityInterpreter { return &IdentityInterpreter{} }

func (*IdentityInterpreter) Is_AbstractInterpreter() {}
func (*IdentityInterpreter) Is_ModelInterpreter()    {}
func (*IdentityInterpreter) ProductPrefix() string { return "IdentityInterpreter" }
func (*IdentityInterpreter) ProductElements() []any { return nil }

// String is the toString of a case class with an empty parameter list, which prints the parentheses.
func (*IdentityInterpreter) String() string { return "IdentityInterpreter()" }

func (*IdentityInterpreter) Interpret(entry ExtractedModelEntry, anything any) ExtractedModelEntry {
	return entry
}

// GenericDomainInterpreter is a simple domain interpreter that resolves entries in domains recursively,
// otherwise it just returns the value of the entry. It does not resolve domain values stored in sequences or Refs.
type GenericDomainInterpreter struct {
	c         *Converter
	domains   []*DomainEntry
	functions []*ExtractedFunction
}

// NewGenericDomainInterpreter constructs a GenericDomainInterpreter for the converter c that has all
// necessary infos about the counterexample domains.
func NewGenericDomainInterpreter(c *Converter) *GenericDomainInterpreter {
	if c==nil{panic(&rt.Throwable{Name:"java.lang.NullPointerException"})}
 x := &GenericDomainInterpreter{c: c}
	x.domains = c.Domains()
	x.functions = c.NonDomainFunctions()
	return x
}

func (*GenericDomainInterpreter) Is_AbstractInterpreter() {}
func (*GenericDomainInterpreter) Is_ModelInterpreter()    {}
func (*GenericDomainInterpreter) ProductPrefix()string{return "GenericDomainInterpreter"}
func (g *GenericDomainInterpreter) ProductElements()[]any{return []any{g.c}}

func (g *GenericDomainInterpreter) C() *Converter { return g.c }

func (g *GenericDomainInterpreter) Interpret(entry ExtractedModelEntry, visited []ExtractedModelEntry) ExtractedModelEntry {
	if rt.Contains(visited, entry) {
		return entry
	}
	switch e := entry.(type) {
	case *DomainValueEntry:
		dom, v := e.Domain(), e.Id()
		relevantDomain := rt.Filter(g.domains, func(x *DomainEntry) bool { return x.ValueName() == dom })
		domainFunctions := make([]*ExtractedFunction, 0)
		for _, x := range relevantDomain {
			domainFunctions = append(domainFunctions, x.Functions()...)
		}
		allFunctions := rt.Append(g.functions, domainFunctions...)
		relevantFunctions := rt.Filter(allFunctions, func(x *ExtractedFunction) bool {
			return len(x.Argtypes()) == 1 && rt.Equal(x.Argtypes()[0], NewUserSort(IdentifierObj.Apply(dom)))
		})
		var pairs []rt.Tuple2[*ExtractedFunction, ExtractedModelEntry]
		for _, fn := range relevantFunctions {
			var res ExtractedModelEntry
			if r := fn.Apply([]ExtractedModelEntry{entry}); r.IsRight() {
				inner := r.RightGet()
				if d, ok := inner.(*DomainValueEntry); ok {
					res = g.Interpret(d, rt.Prepend(entry, visited))
				} else {
					res = g.Interpret(inner, rt.Prepend(entry, visited))
				}
			} else {
				res = NewOtherEntry(fn.Fname(), "not been able to resolve function")
			}
			pairs = append(pairs, rt.T2(fn, res))
		}
		return NewExtendedDomainValueEntry(NewDomainValueEntry(dom, v), SiliconPkg.ToMap(pairs))
	case *VarEntry:
		return g.Interpret(g.c.ExtractVal(e), rt.Prepend(entry, visited))
	case *RefEntry:
		return NewRefEntry(e.Name(), g.interpretRefFields(e, visited))
	default:
		return entry
	}
}

// interpretRefFields is the fields.map of the RefEntry case: interpret each field entry.
func (g *GenericDomainInterpreter) interpretRefFields(r *RefEntry, visited []ExtractedModelEntry) rt.Map[string, rt.Tuple2[ExtractedModelEntry, rt.Option[*silver.Common_Rational]]] {
	out := rt.EmptyMap[string, rt.Tuple2[ExtractedModelEntry, rt.Option[*silver.Common_Rational]]]()
	for _, kv := range r.Fields().Entries() {
		fieldName := kv.F1
		entry := kv.F2.F1
		optPerm := kv.F2.F2
		out = out.Updated(fieldName, rt.T2(g.Interpret(entry, rt.Prepend[ExtractedModelEntry](r, visited)), optPerm))
	}
	return out
}
