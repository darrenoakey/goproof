// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/ast/internal/transform/ConstantPropagation.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Dependencies:
//   - Node.transform (Scala Node.transform(pf), Viper StrategyBuilder) is in.Transform(n, isDefinedAt, apply).
//   - The LookupTable constructor maps are private to package internal. The new table is filled through
//     the maps that the Defined*, Direct* and ImplementationProofPredicateAliases accessors return.
package transform

import (
	"fmt"
	"maps"

	in "gobra-direct/ast/ast_internal"
	violation "gobra-direct/util"
)

// constantPropagation mirrors `object ConstantPropagation extends InternalTransform`.
type constantPropagation struct{}

// ConstantPropagation is the constant propagation transformation.
var ConstantPropagation InternalTransform = constantPropagation{}

// Name returns "constant_propagation".
func (constantPropagation) Name() string { return "constant_propagation" }

// Transform propagates global constants and removes their declarations.
func (constantPropagation) Transform(p *in.Program) *in.Program {
	var constDecls, noConstDecls []in.Member
	for _, m := range p.Members {
		if _, ok := m.(*in.GlobalConstDecl); ok {
			constDecls = append(constDecls, m)
		} else {
			noConstDecls = append(noConstDecls, m)
		}
	}

	// As in Scala, propagate is applied twice per member: once in the table and once in the member list.
	propagateNode := func(n in.Node) in.Node { return propagate(constDecls, n) }
	newTable := in.NewLookupTable()
	maps.Copy(newTable.DefinedTypes(), p.Table.DefinedTypes())
	maps.Copy(newTable.DefinedMethods(), mapValues(p.Table.DefinedMethods(), propagateNode))
	maps.Copy(newTable.DefinedFunctions(), mapValues(p.Table.DefinedFunctions(), propagateNode))
	maps.Copy(newTable.DefinedMPredicates(), mapValues(p.Table.DefinedMPredicates(), propagateNode))
	newTable.RecordMPredicateOrder(mPredicateNames(p.Table))
	maps.Copy(newTable.DefinedFPredicates(), mapValues(p.Table.DefinedFPredicates(), propagateNode))
	maps.Copy(newTable.DefinedFuncLiterals(), mapValues(p.Table.DefinedFuncLiterals(), propagateNode))
	maps.Copy(newTable.DirectMemberProxies(), p.Table.DirectMemberProxies())
	maps.Copy(newTable.DirectInterfaceImplementations(), p.Table.DirectInterfaceImplementations())
	maps.Copy(newTable.ImplementationProofPredicateAliases(), p.Table.ImplementationProofPredicateAliases())

	members := make([]in.Member, len(noConstDecls))
	for i, m := range noConstDecls {
		members[i] = propagateMember(constDecls, m)
	}
	// does not emit constant declarations
	return in.NewProgram(p.Types, members, newTable, p.Info)
}

// propagate replaces each GlobalConst inside n by the literal of its declaration.
// Scala: `def propagate[T <: in.Node](n: T): T = n.transform { case c: in.GlobalConst => ... }`.
func propagate(constDecls []in.Member, n in.Node) in.Node {
    return in.Transform(n,func(x in.Node)bool{
        _,ok:=x.(in.GlobalConst)
        return ok
    },func(x in.Node)in.Node{
        c:=x.(in.GlobalConst)
		for _, d := range constDecls {
			decl := d.(*in.GlobalConstDecl)
			if in.GlobalConstEqual(decl.Left, c) {
				// Scala: r.withInfo(c.info)
				return in.WithInfo(decl.Right, c.GetInfo())
			}
		}
		violation.Violation(fmt.Sprintf("Did not find declaration of constant %v", c))
		return nil
	})
}

// propagateMember is `propagate[Member]`, preserving the static type of the member.
func propagateMember(constDecls []in.Member, m in.Member) in.Member {
	return propagate(constDecls, m).(in.Member)
}

// mPredicateNames returns the uniqueNames of the table's mpredicates in the iteration order of the Scala
// Map, which is the insertion order of the map that `view.mapValues(propagate).toMap` builds.
func mPredicateNames(table *in.LookupTable) []string {
	predicates := table.GetMPredicates()
	names := make([]string, len(predicates))
	for i, m := range predicates {
		names[i] = m.GetName().UniqueName
	}
	return names
}

// mapValues applies f to every value of m, as Scala's `view.mapValues(f).toMap`.
func mapValues[K comparable, V in.Node](m map[K]V, f func(in.Node) in.Node) map[K]V {
	out := make(map[K]V, len(m))
	for k, v := range m {
		out[k] = f(v).(V)
	}
	return out
}
