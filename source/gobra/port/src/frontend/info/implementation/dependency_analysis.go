// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/DependencyAnalysis.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. Either[String, Vector[GlobalVariable]] is returned as
// (deps, errMsg, ok): ok=false means Left(errMsg).
package implementation

import (
	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/util"
)

// AcyclicGlobalDeclaration mirrors `lazy val acyclicGlobalDeclaration: Property[PVarDecl]`.
func (t *TypeInfoImpl) AcyclicGlobalDeclaration() property.Property[*ast.PVarDecl] {
	return property.CreateProperty[*ast.PVarDecl](func(c *ast.PVarDecl) property.PropertyResult {
		var results []property.PropertyResult
		for _, l := range c.Left.Values() {
			switch g := t.Entity().Apply(l).(type) {
			case *st.GlobalVariable:
				deps, errMsg, ok := t.SamePackageDependenciesGlobals(g)
				switch {
				case ok && containsGlobal(deps, g):
					results = append(results, property.FailedProp(func() string { return "The declaration of " + l.String() + " is cyclical" }, true))
				case ok:
					results = append(results, property.SuccessProp())
				default:
					results = append(results, property.FailedProp(func() string { return errMsg }, true))
				}
			case *st.Wildcard:
				results = append(results, property.SuccessProp())
			default:
				util.Violation("Unexpected entity " + g.String() + " found")
			}
		}
		return property.BigAnd(results)
	})
}

func containsGlobal(xs []*st.GlobalVariable, g *st.GlobalVariable) bool {
	for _, x := range xs {
		if x == g {
			return true
		}
	}
	return false
}

// SamePackageDependenciesGlobals mirrors `protected def samePackageDependenciesGlobals:
// GlobalVariable => Either[String, Vector[GlobalVariable]]`: fold Right(Vector()) over the
// expOpt dependencies, concatenating; the first Left wins.
func (t *TypeInfoImpl) SamePackageDependenciesGlobals(g *st.GlobalVariable) ([]*st.GlobalVariable, string, bool) {
	acc := []*st.GlobalVariable{}
	if g.ExpOpt.IsDefined() {
		deps, errMsg, ok := t.GlobalsExprDependsOn(g.ExpOpt.Get())
		if !ok {
			return nil, errMsg, false
		}
		acc = append(acc, deps...)
	}
	return acc, "", true
}

// GlobalsExprDependsOn mirrors `def globalsExprDependsOn(exp): Either[String, Vector[GlobalVariable]]`.
func (t *TypeInfoImpl) GlobalsExprDependsOn(exp ast.PExpression) ([]*st.GlobalVariable, string, bool) {
	enclosingPkg, ok := t.TryEnclosingPackage().Apply(exp)()
	if !ok {
		util.Violation("GlobalsExprDependsOn: expected an enclosing package")
	}
	stack := []ast.PNode{exp}
	var visitedEntities []st.Regular
	var dependencies []*st.GlobalVariable
	foundError := ""
	currentPackageContext := st.ExternalTypeInfo(t)
	for len(stack) > 0 && foundError == "" {
		elem := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, n := range t.reflexiveAllChildren(elem) {
			switch node := n.(type) {
			case *ast.PNamedOperand:
				if p, ok := t.Resolve(node); ok {
					switch f := p.(type) {
					case *ap.GlobalVariable:
						if !t.IsEnclosingGhost().Apply(n) && f.Symb.Context() == currentPackageContext {
							if !containsRegular(visitedEntities, f.Symb) {
								dependencies = append(dependencies, f.Symb)
								visitedEntities = append(visitedEntities, f.Symb)
								stack = append(stack, f.Symb.Decl)
							}
						}
					case *ap.Function:
						if !t.IsEnclosingGhost().Apply(n) && f.Symb.Context() == currentPackageContext {
							if !containsRegular(visitedEntities, f.Symb) {
								visitedEntities = append(visitedEntities, f.Symb)
								stack = append(stack, f.Symb.Decl)
							}
						}
					}
				}
			case *ast.PDot:
				if p, ok := t.Resolve(node); ok {
					switch f := p.(type) {
					case *ap.ReceivedMethod:
						if !t.IsEnclosingGhost().Apply(n) {
							if _, isItf := t.UnderlyingType().Apply(t.TypOfExpr(f.Recv)).(*st.InterfaceT); isItf && f.Symb.Context() == currentPackageContext {
								foundError = "Calls to dynamically-bound non-ghost methods are not allowed in initialization code, but found " + node.String() + "."
								continue
							}
						}
						if !t.IsEnclosingGhost().Apply(n) {
							if pk, has := t.TryEnclosingPackage().Apply(n)(); has && pk == enclosingPkg && f.Symb.Context() == currentPackageContext {
								if !containsRegular(visitedEntities, f.Symb) {
									visitedEntities = append(visitedEntities, f.Symb)
									stack = append(stack, f.Symb.Rep())
								}
							}
						}
					case *ap.MethodExpr:
						if !t.IsEnclosingGhost().Apply(n) {
							if _, isItf := t.UnderlyingType().Apply(t.SymbType(f.Typ)).(*st.InterfaceT); isItf && f.Symb.Context() == currentPackageContext {
								foundError = "Calls to dynamically-bound non-ghost methods are not allowed in initialization code, but found " + node.String() + "."
								continue
							}
						}
						if !t.IsEnclosingGhost().Apply(n) {
							if pk, has := t.TryEnclosingPackage().Apply(n)(); has && pk == enclosingPkg && f.Symb.Context() == currentPackageContext {
								if !containsRegular(visitedEntities, f.Symb) {
									visitedEntities = append(visitedEntities, f.Symb)
									stack = append(stack, f.Symb.Rep())
								}
							}
						}
					}
				}
			}
		}
	}
	if foundError != "" {
		return nil, foundError, false
	}
	return dependencies, "", true
}

func containsRegular(xs []st.Regular, r st.Regular) bool {
	for _, x := range xs {
		if x == r {
			return true
		}
	}
	return false
}

// reflexiveAllChildren mirrors `private def reflexiveAllChildren(n) = n +: allChildren(n)`.
func (t *TypeInfoImpl) reflexiveAllChildren(n ast.PNode) []ast.PNode {
	return append([]ast.PNode{n}, t.allChildren(n)...)
}
