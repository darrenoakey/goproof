// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Types.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// TypesT holds utility methods for types.
type TypesT struct{ _ byte }

// Types is the object Types.
var Types = &TypesT{}

// TypeVariables returns all type variables that occur inside the given type, including the type itself if
// it is a type variable.
//
// typ: A type to extract type variables from.
// returns: The set of type variables that occur inside typ.
func (*TypesT) TypeVariables(typ Type) rt.Set[*TypeVar] {
	switch t := typ.(type) {
	case *TypeVar:
		return rt.SetOf(t)
	case *DomainType:
		acc := rt.EmptySet[*TypeVar]()
		for _, v := range t.PartialTypVarsMap().Values() {
			acc = acc.Union(Types.TypeVariables(v))
		}
		return acc
	case CollectionType:
		return Types.TypeVariables(t.ElementType())
	case *MapType:
		return Types.TypeVariables(t.KeyType()).Union(Types.TypeVariables(t.ValueType()))
	default:
		return rt.EmptySet[*TypeVar]()
	}
}

// TypeVariables2 lifts TypeVariables to a set of types.
func (*TypesT) TypeVariables2(types rt.Set[Type]) rt.Set[*TypeVar] {
	acc := rt.EmptySet[*TypeVar]()
	for _, t := range types.ToSeq() {
		acc = acc.Union(Types.TypeVariables(t))
	}
	return acc
}

// FreeTypeVariables returns all free type variables used in the signature of the given domain function.
//
// domainFunction: A domain functions whose free type variables are to be collected.
// returns: The set of free type variables used by the given domain function.
func (*TypesT) FreeTypeVariables(domainFunction *DomainFunc) rt.Set[*TypeVar] {
	argTypes := rt.EmptySet[Type]()
	for _, a := range domainFunction.FormalArgs() {
		argTypes = argTypes.Plus(a.Typ())
	}
	return Types.TypeVariables2(argTypes).Union(Types.TypeVariables(domainFunction.Typ()))
}

// FreeTypeVariables2 returns all free types variables used in the signature of the given domain axiom.
//
// domainAxiom: A domain axiom whose free type variables are to be collected.
// returns: The set of free type variables used by the given domain axiom.
func (*TypesT) FreeTypeVariables2(domainAxiom DomainAxiom) rt.Set[*TypeVar] {
	tvs := rt.EmptySet[*TypeVar]()

	Node_Visit[struct{}](domainAxiom.Exp(), func(n Node) (struct{}, bool) {
		if t, ok := n.(Typed); ok {
			tvs = tvs.Union(Types.TypeVariables(t.Typ()))
		}
		return struct{}{}, false
	})

	return tvs
}

// FreeTypeVariables3 lifts FreeTypeVariables to general domain members.
func (*TypesT) FreeTypeVariables3(domainMember DomainMember) rt.Set[*TypeVar] {
	switch m := domainMember.(type) {
	case *DomainFunc:
		return Types.FreeTypeVariables(m)
	case DomainAxiom:
		return Types.FreeTypeVariables2(m)
	}
	panic(rt.NewMatchError(domainMember))
}

// TypeConstituents returns a list of transitive "subtypes" of the given typ. For example, type
// constituents of Seq[Seq[Int]] are Seq[Int] and Int.
//
// typ: A type whose type constituents are to be returned.
// returns: The list of transitive type constituents of typ.
func (*TypesT) TypeConstituents(typ Type) []Type {
	switch t := typ.(type) {
	case *IntT, *BoolT, *PermT, *RefT, *InternalTypeObjT, *WandT, *TypeVar, *BackendType:
		return nil
	case *DomainType:
		var out []Type
		for _, p := range t.TypeParameters() {
			out = append(out, p.Substitute(t.TypVarsMap()))
		}
		return out
	case *SeqType:
		return append([]Type{t.ElementType()}, Types.TypeConstituents(t.ElementType())...)
	case *SetType:
		return append([]Type{t.ElementType()}, Types.TypeConstituents(t.ElementType())...)
	case *MultisetType:
		return append([]Type{t.ElementType()}, Types.TypeConstituents(t.ElementType())...)
	case *MapType:
		out := []Type{t.KeyType(), t.ValueType()}
		out = append(out, Types.TypeConstituents(t.KeyType())...)
		return append(out, Types.TypeConstituents(t.ValueType())...)
	}
	panic(rt.NewMatchError(typ))
}
