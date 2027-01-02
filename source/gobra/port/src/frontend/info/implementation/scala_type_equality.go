// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/base/Type.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06:
// the `==` that Scala generates for its case classes and case objects.
package implementation

import (
	"slices"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/util"
)

// ScalaTypeEquals is `left == right`. It is distinct from IdenticalTypes, which is a semantic Go type relation.
// Contexts are ordinary classes and compared by reference; declarations are AST case classes.
func (t *TypeInfoImpl) ScalaTypeEquals(left, right st.Type) bool { return scalaTypeEquals(left, right) }

func scalaTypeEquals(left, right st.Type) bool {
	if left == right {
		return true // the same instance, in particular the same case object
	}
	switch l := left.(type) {
	case *st.DeclaredT:
		r, ok := right.(*st.DeclaredT)
		return ok && scalaDeclEquals(l.Decl(), r.Decl()) && l.Context() == r.Context()
	case *st.IntT:
		r, ok := right.(*st.IntT)
		return ok && util.EqualIntegerKinds(l.Kind(), r.Kind())
	case *st.ArrayT:
		r, ok := right.(*st.ArrayT)
		return ok && l.Length().Cmp(r.Length()) == 0 && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.SliceT:
		r, ok := right.(*st.SliceT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.VariadicT:
		r, ok := right.(*st.VariadicT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.OptionT:
		r, ok := right.(*st.OptionT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.DomainT:
		r, ok := right.(*st.DomainT)
		return ok && scalaDeclEquals(l.Decl(), r.Decl()) && l.Context() == r.Context()
	case *st.AdtT:
		r, ok := right.(*st.AdtT)
		return ok && l.Context() == r.Context() && scalaDeclEquals(l.Decl(), r.Decl()) &&
			slices.EqualFunc(l.Clauses(), r.Clauses(), func(a, b *st.AdtClauseT) bool { return scalaTypeEquals(a, b) })
	case *st.AdtClauseT:
		r, ok := right.(*st.AdtClauseT)
		return ok && l.Name() == r.Name() && l.Context() == r.Context() &&
			scalaDeclEquals(l.Decl(), r.Decl()) && scalaDeclEquals(l.TypeDecl(), r.TypeDecl()) &&
			slices.EqualFunc(l.Fields(), r.Fields(), func(a, b st.AdtFieldEntry) bool {
				return a.Name == b.Name && scalaTypeEquals(a.Type, b.Type)
			})
	case *st.MapT:
		r, ok := right.(*st.MapT)
		return ok && scalaTypeEquals(l.Key(), r.Key()) && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.ActualPointerT:
		r, ok := right.(*st.ActualPointerT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.GhostPointerT:
		r, ok := right.(*st.GhostPointerT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.ChannelT:
		r, ok := right.(*st.ChannelT)
		return ok && l.Mod() == r.Mod() && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.StructT:
		r, ok := right.(*st.StructT)
		return ok && l.IsGhost() == r.IsGhost() && l.Context() == r.Context() &&
			scalaDeclEquals(l.Decl(), r.Decl()) && scalaStructClausesEqual(l.Clauses(), r.Clauses())
	case *st.FunctionT:
		r, ok := right.(*st.FunctionT)
		return ok && slices.EqualFunc(l.Args(), r.Args(), scalaTypeEquals) && scalaTypeEquals(l.Result(), r.Result())
	case *st.PredT:
		r, ok := right.(*st.PredT)
		return ok && slices.EqualFunc(l.Args(), r.Args(), scalaTypeEquals)
	case *st.InterfaceT:
		r, ok := right.(*st.InterfaceT)
		return ok && scalaDeclEquals(l.Decl(), r.Decl()) && l.Context() == r.Context()
	case *st.InternalTupleT:
		r, ok := right.(*st.InternalTupleT)
		return ok && slices.EqualFunc(l.Ts(), r.Ts(), scalaTypeEquals)
	case *st.InternalSingleMulti:
		r, ok := right.(*st.InternalSingleMulti)
		return ok && scalaTypeEquals(l.Sin(), r.Sin()) && scalaTypeEquals(l.Mul(), r.Mul())
	case *st.ImportT:
		r, ok := right.(*st.ImportT)
		return ok && scalaDeclEquals(l.Decl(), r.Decl())
	case *st.GhostSliceT:
		r, ok := right.(*st.GhostSliceT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.SequenceT:
		r, ok := right.(*st.SequenceT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.SetT:
		r, ok := right.(*st.SetT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.MultisetT:
		r, ok := right.(*st.MultisetT)
		return ok && scalaTypeEquals(l.Elem(), r.Elem())
	case *st.MathMapT:
		r, ok := right.(*st.MathMapT)
		return ok && scalaTypeEquals(l.Key(), r.Key()) && scalaTypeEquals(l.Elem(), r.Elem())
	}
	// Distinct case objects, and AbstractType, whose two functions are compared by reference.
	return false
}

func scalaDeclEquals(left, right ast.PNode) bool { return left == right || stmtNodeEqual(left, right) }

// scalaStructClausesEqual is Map equality, which ignores the insertion order of a ListMap.
func scalaStructClausesEqual(left, right st.StructClauseListMap) bool {
	ls, rs := left.Entries(), right.Entries()
	if len(ls) != len(rs) {
		return false
	}
	clauses := make(map[string]st.StructClauseT, len(rs))
	for _, r := range rs {
		clauses[r.Name] = r.Clause
	}
	for _, l := range ls {
		r, ok := clauses[l.Name]
		if !ok || l.Clause.IsGhost() != r.IsGhost() || !scalaTypeEquals(l.Clause.Typ(), r.Typ()) {
			return false
		}
		_, leftField := l.Clause.(*st.StructFieldT)
		_, rightField := r.(*st.StructFieldT)
		if leftField != rightField {
			return false
		}
	}
	return true
}
