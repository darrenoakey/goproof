// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Statements.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// StatementsT holds utility methods for statements.
type StatementsT struct{ _ byte }

// Statements is the object Statements.
var Statements = &StatementsT{}

// statementsEmptyStmt is the val Statements.EmptyStmt, an empty statement.
var statementsEmptyStmt = NewSeqn([]Stmt{}, []Declaration{}, NoPosition, NoInfo, NoTrafos)

// Children returns a list of all actual statements contained in a given statement. That
// is, all statements except Seqn, including statements in the body of loops, etc.
func (*StatementsT) Children(s Stmt) []Stmt {
	switch x := s.(type) {
	case *While:
		return append([]Stmt{s}, Statements.Children(x.Body())...)
	case *If:
		out := append([]Stmt{s}, Statements.Children(x.Thn())...)
		return append(out, Statements.Children(x.Els())...)
	case *Seqn:
		var out []Stmt
		for _, c := range x.Ss() {
			out = append(out, Statements.Children(c)...)
		}
		return out
	}
	return []Stmt{s}
}

// UndeclLocalVars returns a list of all undeclared local variables used in this statement.
// If the same local variable is used with different
// types, an exception is thrown.
func (*StatementsT) UndeclLocalVars(s Stmt) []*LocalVar {
	extractLocal := func(n Node, decls []*LocalVarDecl) []*LocalVar {
		switch l := n.(type) {
		case *LocalVar:
			var found *LocalVarDecl
			for _, d := range decls {
				if d.Name() == l.Name() {
					found = d
					break
				}
			}
			if found == nil {
				return []*LocalVar{l}
			}
			if !rt.Equal(found.Typ(), l.Typ()) {
				panic(rt.NewRuntimeException(fmt.Sprintf("Local variable %s is declared with type %s but used with type %s.", l.Name(), rt.Str(found.Typ()), rt.Str(l.Typ()))))
			}
			return nil
		}
		return nil
	}

	combineLists := func(s1 []*LocalVar, s2 []*LocalVar) []*LocalVar {
		for _, l1 := range s1 {
			for _, l2 := range s2 {
				if l1.Name() == l2.Name() && !rt.Equal(l1.Typ(), l2.Typ()) {
					panic(rt.NewRuntimeException(fmt.Sprintf("Local variable %s is used with different types %s and %s.", l1.Name(), rt.Str(l1.Typ()), rt.Str(l2.Typ()))))
				}
			}
		}
		return rt.Distinct(rt.Concat(s1, s2))
	}

	addDecls := func(n Node, decls []*LocalVarDecl) []*LocalVarDecl {
		switch x := n.(type) {
		case QuantifiedExp:
			// add quantified variables
			return rt.Concat(decls, x.Variables())
		case *Seqn:
			// add variables defined in scope
			var scoped []*LocalVarDecl
			for _, v := range x.ScopedDecls() {
				if variable, ok := v.(*LocalVarDecl); ok {
					scoped = append(scoped, variable)
				}
			}
			return rt.Concat(decls, scoped)
		case *Let:
			// add defined variable
			return rt.Concat(decls, []*LocalVarDecl{x.Variable()})
		}
		return decls
	}

	combineResults := func(n Node, decls []*LocalVarDecl, locals [][]*LocalVar) []*LocalVar {
		result := extractLocal(n, decls)
		for _, l := range locals {
			result = combineLists(result, l)
		}
		return result
	}

	return Node_ReduceWithContext[[]*LocalVarDecl, []*LocalVar](s, nil, addDecls, combineResults)
}

// WrittenVars computes all local variables that are written to in the given statement and that are declared outside of it.
func (*StatementsT) WrittenVars(s Stmt) []*LocalVar {
	var writtenTo []*LocalVar

	Node_Visit[struct{}](s, func(n Node) (struct{}, bool) {
		switch x := n.(type) {
		case *LocalVarAssign:
			writtenTo = rt.Prepend(rt.As[*LocalVar](x.Lhs()), writtenTo)
		case *MethodCall:
			writtenTo = rt.Concat(writtenTo, x.Targets())
		case *NewStmt:
			writtenTo = rt.Prepend(x.Lhs(), writtenTo)
		case *While:
			written := Statements.WrittenVars(x.Body())
			undecl := Statements.UndeclLocalVars(s)
			var inBoth []*LocalVar
			for _, v := range written {
				for _, u := range undecl {
					if rt.Equal(v, u) {
						inBoth = append(inBoth, v)
						break
					}
				}
			}
			writtenTo = rt.Concat(writtenTo, inBoth)
		default:
			return struct{}{}, false
		}
		return struct{}{}, true
	})

	return rt.Distinct(writtenTo)
}

// EmptyStmt is an empty statement.
func (*StatementsT) EmptyStmt() *Seqn { return statementsEmptyStmt }
