// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/util/ViperUtil.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
// Violation is bound to the ported gobra-direct/util package (port/src/util/violation.go).
package util

import (
	"fmt"

	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	ast "gobra-direct/viper/silver"
)

// ToVarDecl corresponds to ViperUtil.toVarDecl.
func ToVarDecl(v *ast.LocalVar) *ast.LocalVarDecl {
	return ast.NewLocalVarDecl(v.Name(), v.Typ(), v.Pos(), v.Info(), v.ErrT())
}

// ToVar corresponds to ViperUtil.toVar.
func ToVar(d *ast.LocalVarDecl) *ast.LocalVar {
	return d.LocalVar()
}

// ToSeq corresponds to ViperUtil.toSeq: wraps a non-sequence statement in a singleton Seqn.
func ToSeq(s ast.Stmt) *ast.Seqn {
	if seqn, ok := s.(*ast.Seqn); ok {
		return seqn
	}
	return ast.NewSeqn([]ast.Stmt{s}, nil, s.Pos(), s.Info(), s.ErrT())
}

// BigAnd corresponds to ViperUtil.bigAnd: left-folds And over the elements, TrueLit when empty.
func BigAnd(it []ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.Exp {
	if len(it) == 0 {
		return ast.NewTrueLit(pos, info, errT)
	}
	accum := it[0]
	for _, elem := range it[1:] {
		accum = ast.NewAnd(accum, elem, pos, info, errT)
	}
	return accum
}

// BigOr corresponds to ViperUtil.bigOr: left-folds Or over the elements, FalseLit when empty.
func BigOr(it []ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.Exp {
	if len(it) == 0 {
		return ast.NewFalseLit(pos, info, errT)
	}
	accum := it[0]
	for _, elem := range it[1:] {
		accum = ast.NewOr(accum, elem, pos, info, errT)
	}
	return accum
}

// Seqn corresponds to ViperUtil.seqn.
func Seqn(ss []ast.Stmt, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) *ast.Seqn {
	return ast.NewSeqn(ss, nil, pos, info, errT)
}

// Nop corresponds to ViperUtil.nop: an empty Seqn.
func Nop(pos ast.Position, info ast.Info, errT ast.ErrorTrafo) *ast.Seqn {
	return ast.NewSeqn(nil, nil, pos, info, errT)
}

// ValueAssign corresponds to ViperUtil.valueAssign. The Scala default arguments are
// explicit Go parameters; callers pass ast.NoPosition, ast.NoInfo, ast.NoTrafos for defaults.
func ValueAssign(left ast.Exp, right ast.Exp, pos ast.Position, info ast.Info, errT ast.ErrorTrafo) ast.AbstractAssign {
	switch l := left.(type) {
	case *ast.LocalVar:
		return ast.NewLocalVarAssign(l, right, pos, info, errT)
	case *ast.FieldAccess:
		return ast.NewFieldAssign(l, right, pos, info, errT)
	default:
		gobrautil.Violation(fmt.Sprintf("expected vpr variable or field access, but got %v", left))
		panic("unreachable: Violation does not return")
	}
}

// UndeclLocalVarsGobraCopy corresponds to ViperUtil.undeclLocalVarsGobraCopy.
// Returns all undeclared local variables used in s. Panics (Scala sys.error) when the same
// local is used with different types.
//
// TODO-free note: the Scala code carries its own TODO referencing silver issue 610; that is
// preserved here as a comment, not as an unported stub.
func UndeclLocalVarsGobraCopy(s ast.Stmt) []*ast.LocalVar {
	extractLocal := func(n ast.Node, decls []*ast.LocalVarDecl) []*ast.LocalVar {
		l, ok := n.(*ast.LocalVar)
		if !ok {
			return nil
		}
		for _, d := range decls {
			if d.Name() == l.Name() {
				if !rt.Equal(d.Typ(), l.Typ()) {
					panic(rt.NewRuntimeException(fmt.Sprintf("Local variable %s is declared with type %v but used with type %v.", l.Name(), d.Typ(), l.Typ())))
				}
				return nil
			}
		}
		return []*ast.LocalVar{l}
	}

	combineLists := func(s1, s2 []*ast.LocalVar) []*ast.LocalVar {
		for _, l1 := range s1 {
			for _, l2 := range s2 {
				if l1.Name() == l2.Name() && !rt.Equal(l1.Typ(), l2.Typ()) {
					panic(rt.NewRuntimeException(fmt.Sprintf("Local variable %s is used with different types %v and %v.", l1.Name(), l1.Typ(), l2.Typ())))
				}
			}
		}
		return rt.Distinct(rt.Concat(s1, s2))
	}

	addDecls := func(n ast.Node, decls []*ast.LocalVarDecl) []*ast.LocalVarDecl {
		switch x := n.(type) {
		case ast.QuantifiedExp:
			// add quantified variables
			return append(append([]*ast.LocalVarDecl{}, decls...), x.Variables()...)
		case *ast.Seqn:
			// add variables defined in scope
			out := append([]*ast.LocalVarDecl{}, decls...)
			for _, v := range x.ScopedSeqnDeclarations() {
				if d, ok := v.(*ast.LocalVarDecl); ok {
					out = append(out, d)
				}
			}
			return out
		case *ast.Let:
			// add defined variable
			return append(append([]*ast.LocalVarDecl{}, decls...), x.Variable())
		default:
			return decls
		}
	}

	combineResults := func(n ast.Node, decls []*ast.LocalVarDecl, locals [][]*ast.LocalVar) []*ast.LocalVar {
		acc := extractLocal(n, decls)
		for _, l := range locals {
			acc = combineLists(acc, l)
		}
		return acc
	}

	// Silver's reduceWithContext(Nil, addDecls, combineResults) fold over the statement tree.
	return ast.Node_ReduceWithContext(s, nil, addDecls, combineResults)
}

// Synthesized corresponds to ViperUtil.synthesized: attaches simple (source) information to a
// node that has no source information.
func Synthesized[T any](node func(ast.Position, ast.Info, ast.ErrorTrafo) T, comment string) T {
	return node(ast.NoPosition, ast.NewSimpleInfo([]string{comment}), ast.NoTrafos)
}
