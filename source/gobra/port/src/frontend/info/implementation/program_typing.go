// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ProgramTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Translation of ProgramTyping; attribute installation and source-order caching are kept on TypeInfoImpl.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// wellDefProgram mirrors the safety check in ProgramTyping.wellDefProgram.
func (t *TypeInfoImpl) wellDefProgram(prog *ast.PProgram) []sourcebase.Message {
	if !t.configFriendClausesEnabled() && prog.Friends.Len() > 0 {
		return sourcebase.ErrorMessage(prog.Friends.At(0), "Usage of experimental 'friendPkg' clauses is disallowed by default. Pass the flag --experimentalFriendClauses to allow it. This feature may change in the future.", true)
	}
	decls := t.GlobalVarDeclsSortedByPos(prog)
	var idsOK []sourcebase.Message
	for _, d := range decls {
		for _, left := range d.Left.Values() {
			idsOK = append(idsOK, t.WellDefID(left).Out()...)
		}
	}
	if len(idsOK) != 0 {
		return idsOK
	}
	out := t.globalDeclSatisfiesDepOrder(decls)
	var pkgInvariants []ast.PExpression
	for _, inv := range prog.PkgInvariants.Values() {
		pkgInvariants = append(pkgInvariants, inv.Inv)
	}
	var friendAssertions []ast.PExpression
	for _, friend := range prog.Friends.Values() {
		friendAssertions = append(friendAssertions, friend.Assertion)
	}
	out = append(out, t.hasOldExpression(pkgInvariants)...)
	out = append(out, t.hasOldExpression(friendAssertions)...)
	return out
}

// GlobalVarDeclsSortedByPos mirrors the cached globalVarDeclsSortedByPos computation.
// Caching is essential because desugaring wildcard identifiers is stateful.
func (t *TypeInfoImpl) GlobalVarDeclsSortedByPos(prog *ast.PProgram) []*ast.PVarDecl {
	t.lazyMu.Lock()
	if t.globalVarDeclsSortedByPosAttr == nil {
		t.globalVarDeclsSortedByPosAttr = sourcebase.AttrWithName[*ast.PProgram]("globalVarDeclsSortedByPos", t.globalVarDeclsSortedByPos)
	}
	attr := t.globalVarDeclsSortedByPosAttr
	t.lazyMu.Unlock()
	return append([]*ast.PVarDecl(nil), attr.Apply(prog)...)
}

func (t *TypeInfoImpl) globalVarDeclsSortedByPos(prog *ast.PProgram) []*ast.PVarDecl {
	root, ok := t.tree.Root().(*ast.PPackage)
	if !ok {
		util.Violation("TypeInfoImpl tree root is not a PPackage")
	}
	found := false
	for _, candidate := range root.Programs.Values() {
		if candidate == prog {
			found = true
			break
		}
	}
	if !found {
		util.Violation("globalVarDeclsSortedByPos called for a program outside the package tree")
	}
	var decls []*ast.PVarDecl
	for _, member := range prog.Declarations.Values() {
		switch d := member.(type) {
		case *ast.PVarDecl:
			decls = append(decls, d)
		case *ast.PExplicitGhostMember:
			if v, ok := d.Actual.(*ast.PVarDecl); ok {
				decls = append(decls, v)
			}
		}
	}
	scopedSortGlobalDeclsByPosition(decls, func(decl *ast.PVarDecl) (int, int) {
		pos, ok := root.Positions.GetStart(decl)
		if !ok {
			util.Violation("Could not find the position information of node " + decl.String() + ".")
		}
		return pos.Line, pos.Column
	})
	return decls
}

// GlobalVarDeclsSortedByDeps mirrors ProgramTyping's public member. The source currently
// requires syntactic order to already satisfy dependency order.
func (t *TypeInfoImpl) GlobalVarDeclsSortedByDeps() func(*ast.PProgram) []*ast.PVarDecl {
	return func(prog *ast.PProgram) []*ast.PVarDecl {
		decls := t.GlobalVarDeclsSortedByPos(prog)
		if msgs := t.globalDeclSatisfiesDepOrder(decls); len(msgs) != 0 {
			util.Violation("global variable declarations are not in dependency order")
		}
		return decls
	}
}

func (t *TypeInfoImpl) globalDeclSatisfiesDepOrder(decls []*ast.PVarDecl) []sourcebase.Message {
	visited := make(map[st.Entity]struct{})
	var out []sourcebase.Message
	for _, decl := range decls {
		for idx, left := range decl.Left.Values() {
			visitedAllDeps := false
			switch entity := t.Regular(left).(type) {
			case *st.GlobalVariable:
				visitedAllDeps = true
				for _, dep := range t.SamePkgDepsOfGlobalVar(entity) {
					if _, ok := visited[dep]; !ok {
						visitedAllDeps = false
					}
				}
				visited[entity] = struct{}{}
			case *st.Wildcard:
				if decl.Right.Len() == 0 {
					visitedAllDeps = true
					break
				}
				var deps []*st.GlobalVariable
				switch property.StrictAssignMode(decl.Left.Len(), decl.Right.Len()) {
				case property.Single:
					if idx < decl.Right.Len() {
						var ok bool
						deps, _, ok = t.GlobalsExprDependsOn(decl.Right.At(idx))
						visitedAllDeps = !ok
					}
				case property.Multi:
					var ok bool
					deps, _, ok = t.GlobalsExprDependsOn(decl.Right.At(0))
					visitedAllDeps = !ok
				default:
					util.Violation("Expected this assignment mode to be unreachable")
				}
				if !visitedAllDeps {
					visitedAllDeps = true
					for _, dep := range deps {
						if _, ok := visited[dep]; !ok {
							visitedAllDeps = false
						}
					}
				}
			default:
				util.Violation("Expected identifier to resolve to global variable or wildcard, got " + left.String())
			}
			out = append(out, sourcebase.ErrorMessage(decl, "Currently, Gobra requires dependencies of a global variable to be declared before it.", !visitedAllDeps)...)
		}
	}
	return out
}

func (t *TypeInfoImpl) configFriendClausesEnabled() bool {
	value, defined := t.config.EnableExperimentalFriendClauses()
	return defined && value
}
