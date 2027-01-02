// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/resolution/Enclosing.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06,
// plus BaseTyping.allChildren which it uses. The Scala trait's self type is TypeInfoImpl;
// every member is a method on *TypeInfoImpl. A `lazy val x: T => U = down(...) {...}`
// becomes a lazily built CachedAttribute held in t.enclosing, exposed through an accessor.
// Scala's Option[T] attribute value is a func() (T, bool), so `x(n)` reads as x(n)().
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// allChildren mirrors BaseTyping.allChildren: `tree.child(n).flatMap(m => m +: allChildren(m))`.
func (t *TypeInfoImpl) allChildren(n ast.PNode) []ast.PNode {
	var out []ast.PNode
	for _, m := range t.tree.Child().Apply(n) {
		out = append(out, m)
		out = append(out, t.allChildren(m)...)
	}
	return out
}

// lazyDown builds a `down(default){cases}` attribute on first use under t.lazyMu, as a
// Scala lazy val is initialized under synchronization.
func lazyDown[U any](t *TypeInfoImpl, slot **sourcebase.CachedAttribute[ast.PNode, U], name string, defaultf func(ast.PNode) U, cases sourcebase.PartialFunc[ast.PNode, U]) *sourcebase.CachedAttribute[ast.PNode, U] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if *slot == nil {
		var attr *sourcebase.CachedAttribute[ast.PNode, U]
		attr = sourcebase.AttrWithName[ast.PNode, U](name, func(n ast.PNode) U {
			if u, defined := cases(n); defined {
				return u
			}
			if p := t.tree.Parent().Apply(n); len(p) > 0 {
				return attr.Apply(p[0])
			}
			return defaultf(n)
		})
		*slot = attr
	}
	return *slot
}

// lazyParamAttr builds a `paramAttr { ... }` on first use.
func lazyParamAttr[A comparable, U any](t *TypeInfoImpl, slot **sourcebase.CachedParamAttribute[A, ast.PNode, U], name string, f func(A) func(ast.PNode) U) *sourcebase.CachedParamAttribute[A, ast.PNode, U] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if *slot == nil {
		*slot = sourcebase.ParamAttrWithName[A, ast.PNode, U](name, f)
	}
	return *slot
}

// opt wraps a value as Scala's Some(x) attribute result.
func opt[T any](v T) func() (T, bool) { return func() (T, bool) { return v, true } }

// none is Scala's None as an attribute result.
func none[T any]() func() (T, bool) { return func() (T, bool) { var zero T; return zero, false } }

type enclosingAttrs struct {
	enclosingScope                          *sourcebase.CachedAttribute[ast.PNode, ast.PScope]
	enclosingLoopUntilOutline               *sourcebase.CachedAttribute[ast.PNode, loopOrOutline]
	tryEnclosingPackage                     *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PPackage, bool)]
	tryEnclosingUnorderedScope              *sourcebase.CachedAttribute[ast.PNode, func() (ast.PUnorderedScope, bool)]
	enclosingCodeRootWithResult             *sourcebase.CachedAttribute[ast.PNode, ast.PCodeRootWithResult]
	tryEnclosingCodeRootWithResult          *sourcebase.CachedAttribute[ast.PNode, func() (ast.PCodeRootWithResult, bool)]
	tryEnclosingFunction                    *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PFunctionDecl, bool)]
	tryEnclosingFunctionOrMethod            *sourcebase.CachedAttribute[ast.PNode, func() (ast.PFunctionOrMethodDecl, bool)]
	isEnclosingPureMember                   *sourcebase.CachedAttribute[ast.PNode, bool]
	isEnclosingCritical                     *sourcebase.CachedAttribute[ast.PNode, bool]
	tryEnclosingClosureImplementationProof *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PClosureImplProof, bool)]
	enclosingCodeRoot                       *sourcebase.CachedAttribute[ast.PNode, ast.PCodeRootWithScope]
	tryEnclosingOutline                     *sourcebase.CachedAttribute[ast.PNode, func() (*ast.POutline, bool)]
	tryEnclosingGlobalVarDeclaration        *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PVarDecl, bool)]
	isEnclosingGhost                        *sourcebase.CachedAttribute[ast.PNode, bool]
	tryEnclosingFunctionLit                 *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PFunctionLit, bool)]
	enclosingExpr                           *sourcebase.CachedAttribute[ast.PNode, func() (ast.PExpression, bool)]
	enclosingStruct                         *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PStructType, bool)]
	enclosingPConstBlock                    *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PConstDecl, bool)]
	enclosingPConstDecl                     *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PConstSpec, bool)]
	typeSwitchConstraintsLookup             *sourcebase.CachedParamAttribute[ast.PIdnNode, ast.PNode, ast.SourceTypeSwitchCaseLeftVector]
	contained                               *sourcebase.CachedParamAttribute[ast.PNode, ast.PNode, bool]
	freeVariablesAttr                       *sourcebase.CachedAttribute[ast.PNode, []ast.PIdnNode]
	freeDeclaredAttr                        *sourcebase.CachedAttribute[ast.PNode, []ast.PIdnNode]
	freeModifiedAttr                        *sourcebase.CachedAttribute[ast.PNode, []ast.PIdnNode]
	capturedVariablesAttr                   *sourcebase.CachedAttribute[*ast.PFunctionLit, []ast.PIdnNode]
}

// loopOrOutline is Scala's Either[Option[PNode], PGeneralForStmt].
type loopOrOutline struct {
	Outline    *ast.POutline // Left(Some(x))
	OutlineNil bool          // Left(None)
	Loop       ast.PGeneralForStmt // Right(x)
}

// EnclosingScope mirrors `lazy val enclosingScope = down(violation) { case s: PScope => s }`.
func (t *TypeInfoImpl) EnclosingScope() *sourcebase.CachedAttribute[ast.PNode, ast.PScope] {
	return lazyDown[ast.PScope](t, &t.enclosing.enclosingScope, "enclosingScope",
		func(ast.PNode) ast.PScope { util.Violation("node does not root in a scope"); return nil },
		func(n ast.PNode) (ast.PScope, bool) { s, ok := n.(ast.PScope); return s, ok })
}

// EnclosingIdScope mirrors `enclosingIdScope(id)`.
func (t *TypeInfoImpl) EnclosingIdScope(id ast.PIdnNode) ast.PScope {
	node := ast.PNode(id)
	if r, ok := t.Entity().Apply(id).(st.Regular); ok {
		node = r.Rep()
	}
	return t.EnclosingScope().Apply(node)
}

func (t *TypeInfoImpl) enclosingLoopUntilOutlineAttr() *sourcebase.CachedAttribute[ast.PNode, loopOrOutline] {
	return lazyDown[loopOrOutline](t, &t.enclosing.enclosingLoopUntilOutline, "enclosingLoopUntilOutline",
		func(ast.PNode) loopOrOutline { return loopOrOutline{OutlineNil: true} },
		func(x ast.PNode) (loopOrOutline, bool) {
			switch n := x.(type) {
			case *ast.POutline:
				return loopOrOutline{Outline: n}, true
			case ast.PGeneralForStmt:
				return loopOrOutline{Loop: n}, true
			}
			return loopOrOutline{}, false
		})
}

// EnclosingLoopUntilOutline mirrors `enclosingLoopUntilOutline(n).toOption`.
func (t *TypeInfoImpl) EnclosingLoopUntilOutline(n ast.PNode) (ast.PGeneralForStmt, bool) {
	r := t.enclosingLoopUntilOutlineAttr().Apply(n)
	return r.Loop, r.Loop != nil
}

// EnclosingLabeledLoop mirrors `enclosingLabeledLoop(label, node).toOption`.
func (t *TypeInfoImpl) EnclosingLabeledLoop(label *ast.PLabelUse, node ast.PNode) (ast.PGeneralForStmt, bool) {
	r := t.enclosingLoopUntilOutlineAttr().Apply(node)
	if r.Loop == nil {
		return nil, false
	}
	if parents := t.tree.Parent().Apply(r.Loop); len(parents) > 0 {
		if l, ok := parents[0].(*ast.PLabeledStmt); ok && l.Label.Name == label.Name {
			return r.Loop, true
		}
		return t.EnclosingLabeledLoop(label, parents[0])
	}
	return nil, false
}

// EnclosingInvariant mirrors `enclosingInvariant(n)`.
func (t *TypeInfoImpl) EnclosingInvariant(n ast.PExpression) ast.PExpression {
	if p := t.tree.Parent().Apply(n); len(p) > 0 {
		if e, defined := t.EnclosingExpr().Apply(p[0])(); defined {
			return e
		}
	}
	return n
}

// TryEnclosingPackage mirrors `lazy val tryEnclosingPackage = down[Option[PPackage]](None) { case x: PPackage => Some(x) }`.
func (t *TypeInfoImpl) TryEnclosingPackage() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PPackage, bool)] {
	return lazyDown[func() (*ast.PPackage, bool)](t, &t.enclosing.tryEnclosingPackage, "tryEnclosingPackage",
		func(ast.PNode) func() (*ast.PPackage, bool) { return none[*ast.PPackage]() },
		func(x ast.PNode) (func() (*ast.PPackage, bool), bool) {
			if p, ok := x.(*ast.PPackage); ok {
				return opt(p), true
			}
			return nil, false
		})
}

// TryEnclosingUnorderedScope mirrors `lazy val tryEnclosingUnorderedScope`.
func (t *TypeInfoImpl) TryEnclosingUnorderedScope() *sourcebase.CachedAttribute[ast.PNode, func() (ast.PUnorderedScope, bool)] {
	return lazyDown[func() (ast.PUnorderedScope, bool)](t, &t.enclosing.tryEnclosingUnorderedScope, "tryEnclosingUnorderedScope",
		func(ast.PNode) func() (ast.PUnorderedScope, bool) { return none[ast.PUnorderedScope]() },
		func(x ast.PNode) (func() (ast.PUnorderedScope, bool), bool) {
			if s, ok := x.(ast.PUnorderedScope); ok {
				return opt(s), true
			}
			return nil, false
		})
}

// EnclosingCodeRootWithResult mirrors `lazy val enclosingCodeRootWithResult: PStatement => PCodeRootWithResult`.
func (t *TypeInfoImpl) EnclosingCodeRootWithResult(s ast.PStatement) ast.PCodeRootWithResult {
	return lazyDown[ast.PCodeRootWithResult](t, &t.enclosing.enclosingCodeRootWithResult, "enclosingCodeRootWithResult",
		func(ast.PNode) ast.PCodeRootWithResult { util.Violation("Statement does not root in a CodeRoot"); return nil },
		func(n ast.PNode) (ast.PCodeRootWithResult, bool) { m, ok := n.(ast.PCodeRootWithResult); return m, ok }).Apply(s)
}

// TryEnclosingCodeRootWithResult mirrors `lazy val tryEnclosingCodeRootWithResult`.
func (t *TypeInfoImpl) TryEnclosingCodeRootWithResult() *sourcebase.CachedAttribute[ast.PNode, func() (ast.PCodeRootWithResult, bool)] {
	return lazyDown[func() (ast.PCodeRootWithResult, bool)](t, &t.enclosing.tryEnclosingCodeRootWithResult, "tryEnclosingCodeRootWithResult",
		func(ast.PNode) func() (ast.PCodeRootWithResult, bool) { return none[ast.PCodeRootWithResult]() },
		func(n ast.PNode) (func() (ast.PCodeRootWithResult, bool), bool) {
			if m, ok := n.(ast.PCodeRootWithResult); ok {
				return opt(m), true
			}
			return nil, false
		})
}

// TryEnclosingFunction mirrors `lazy val tryEnclosingFunction`.
func (t *TypeInfoImpl) TryEnclosingFunction() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PFunctionDecl, bool)] {
	return lazyDown[func() (*ast.PFunctionDecl, bool)](t, &t.enclosing.tryEnclosingFunction, "tryEnclosingFunction",
		func(ast.PNode) func() (*ast.PFunctionDecl, bool) { return none[*ast.PFunctionDecl]() },
		func(m ast.PNode) (func() (*ast.PFunctionDecl, bool), bool) {
			if f, ok := m.(*ast.PFunctionDecl); ok {
				return opt(f), true
			}
			return nil, false
		})
}

// TryEnclosingFunctionOrMethod mirrors `lazy val tryEnclosingFunctionOrMethod`.
func (t *TypeInfoImpl) TryEnclosingFunctionOrMethod() *sourcebase.CachedAttribute[ast.PNode, func() (ast.PFunctionOrMethodDecl, bool)] {
	return lazyDown[func() (ast.PFunctionOrMethodDecl, bool)](t, &t.enclosing.tryEnclosingFunctionOrMethod, "tryEnclosingFunctionOrMethod",
		func(ast.PNode) func() (ast.PFunctionOrMethodDecl, bool) { return none[ast.PFunctionOrMethodDecl]() },
		func(m ast.PNode) (func() (ast.PFunctionOrMethodDecl, bool), bool) {
			if f, ok := m.(ast.PFunctionOrMethodDecl); ok {
				return opt(f), true
			}
			return nil, false
		})
}

// IsEnclosingPureMember: whether the closest enclosing member (including closures and
// interface method signatures) is pure.
func (t *TypeInfoImpl) IsEnclosingPureMember() *sourcebase.CachedAttribute[ast.PNode, bool] {
	return lazyDown[bool](t, &t.enclosing.isEnclosingPureMember, "isEnclosingPureMember",
		func(ast.PNode) bool { return false },
		func(m ast.PNode) (bool, bool) {
			switch x := m.(type) {
			case ast.PCodeRootWithSpec:
				return x.GetSpec().IsPure, true
			case *ast.PMethodImplementationProof:
				return x.IsPure(), true
			}
			return false, false
		})
}

// IsEnclosingCritical mirrors `lazy val isEnclosingCritical = down(false){ case _: PCritical => true }`.
func (t *TypeInfoImpl) IsEnclosingCritical() *sourcebase.CachedAttribute[ast.PNode, bool] {
	return lazyDown[bool](t, &t.enclosing.isEnclosingCritical, "isEnclosingCritical",
		func(ast.PNode) bool { return false },
		func(n ast.PNode) (bool, bool) { _, ok := n.(*ast.PCritical); return ok, ok })
}

// TryEnclosingClosureImplementationProof mirrors the lazy val of the same name.
func (t *TypeInfoImpl) TryEnclosingClosureImplementationProof() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PClosureImplProof, bool)] {
	return lazyDown[func() (*ast.PClosureImplProof, bool)](t, &t.enclosing.tryEnclosingClosureImplementationProof, "tryEnclosingClosureImplementationProof",
		func(ast.PNode) func() (*ast.PClosureImplProof, bool) { return none[*ast.PClosureImplProof]() },
		func(m ast.PNode) (func() (*ast.PClosureImplProof, bool), bool) {
			if p, ok := m.(*ast.PClosureImplProof); ok {
				return opt(p), true
			}
			return nil, false
		})
}

// EnclosingCodeRoot mirrors `lazy val enclosingCodeRoot: PNode => PCodeRoot with PScope`.
func (t *TypeInfoImpl) EnclosingCodeRoot() *sourcebase.CachedAttribute[ast.PNode, ast.PCodeRootWithScope] {
	return lazyDown[ast.PCodeRootWithScope](t, &t.enclosing.enclosingCodeRoot, "enclosingCodeRoot",
		func(ast.PNode) ast.PCodeRootWithScope { util.Violation("Statement does not root in a CodeRoot"); return nil },
		func(n ast.PNode) (ast.PCodeRootWithScope, bool) { m, ok := n.(ast.PCodeRootWithScope); return m, ok })
}

// TryEnclosingOutline mirrors `lazy val tryEnclosingOutline`.
func (t *TypeInfoImpl) TryEnclosingOutline() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.POutline, bool)] {
	return lazyDown[func() (*ast.POutline, bool)](t, &t.enclosing.tryEnclosingOutline, "tryEnclosingOutline",
		func(ast.PNode) func() (*ast.POutline, bool) { return none[*ast.POutline]() },
		func(x ast.PNode) (func() (*ast.POutline, bool), bool) {
			if o, ok := x.(*ast.POutline); ok {
				return opt(o), true
			}
			return nil, false
		})
}

// TryEnclosingGlobalVarDeclaration mirrors `lazy val tryEnclosingGlobalVarDeclaration`.
func (t *TypeInfoImpl) TryEnclosingGlobalVarDeclaration() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PVarDecl, bool)] {
	return lazyDown[func() (*ast.PVarDecl, bool)](t, &t.enclosing.tryEnclosingGlobalVarDeclaration, "tryEnclosingGlobalVarDeclaration",
		func(ast.PNode) func() (*ast.PVarDecl, bool) { return none[*ast.PVarDecl]() },
		func(x ast.PNode) (func() (*ast.PVarDecl, bool), bool) {
			if v, ok := x.(*ast.PVarDecl); ok && t.IsGlobalVarDeclaration(v) {
				return opt(v), true
			}
			return nil, false
		})
}

// IsEnclosingGhost mirrors `lazy val isEnclosingGhost = down(false){ case _: PGhostifier[_] | _: PGhostNode => true }`.
func (t *TypeInfoImpl) IsEnclosingGhost() *sourcebase.CachedAttribute[ast.PNode, bool] {
	return lazyDown[bool](t, &t.enclosing.isEnclosingGhost, "isEnclosingGhost",
		func(ast.PNode) bool { return false },
		func(n ast.PNode) (bool, bool) {
			switch n.(type) {
			case ast.PGhostifier, ast.PGhostNode:
				return true, true
			}
			return false, false
		})
}

// IsEnclosingMayInit: true iff n occurs in an init() function, or a function marked with
// 'mayInit', or in the rhs of a global variable declaration.
func (t *TypeInfoImpl) IsEnclosingMayInit(n ast.PNode) bool {
	cond1 := false
	if f, ok := t.TryEnclosingFunctionOrMethod().Apply(n)(); ok {
		switch d := f.(type) {
		case *ast.PFunctionDecl:
			cond1 = d.Id.Name == "init" || d.Spec.MayBeUsedInInit
		case *ast.PMethodDecl:
			cond1 = d.Spec.MayBeUsedInInit
		}
	}
	_, cond2 := t.TryEnclosingGlobalVarDeclaration().Apply(n)()
	return cond1 || cond2
}

// IsGlobalVarDeclaration mirrors `isGlobalVarDeclaration(n) = enclosingCodeRoot(n).isInstanceOf[PPackage]`.
func (t *TypeInfoImpl) IsGlobalVarDeclaration(n *ast.PVarDecl) bool {
	_, ok := t.EnclosingCodeRoot().Apply(n).(*ast.PPackage)
	return ok
}

// TryEnclosingFunctionLit mirrors `lazy val tryEnclosingFunctionLit`.
func (t *TypeInfoImpl) TryEnclosingFunctionLit() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PFunctionLit, bool)] {
	return lazyDown[func() (*ast.PFunctionLit, bool)](t, &t.enclosing.tryEnclosingFunctionLit, "tryEnclosingFunctionLit",
		func(ast.PNode) func() (*ast.PFunctionLit, bool) { return none[*ast.PFunctionLit]() },
		func(x ast.PNode) (func() (*ast.PFunctionLit, bool), bool) {
			if f, ok := x.(*ast.PFunctionLit); ok {
				return opt(f), true
			}
			return nil, false
		})
}

// EnclosingExpr mirrors `lazy val enclosingExpr: PNode => Option[PExpression]`.
func (t *TypeInfoImpl) EnclosingExpr() *sourcebase.CachedAttribute[ast.PNode, func() (ast.PExpression, bool)] {
	return lazyDown[func() (ast.PExpression, bool)](t, &t.enclosing.enclosingExpr, "enclosingExpr",
		func(ast.PNode) func() (ast.PExpression, bool) { return none[ast.PExpression]() },
		func(x ast.PNode) (func() (ast.PExpression, bool), bool) {
			if e, ok := x.(ast.PExpression); ok {
				return opt(e), true
			}
			return nil, false
		})
}

// EnclosingStruct mirrors `lazy val enclosingStruct: PNode => Option[PStructType]`.
func (t *TypeInfoImpl) EnclosingStruct() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PStructType, bool)] {
	return lazyDown[func() (*ast.PStructType, bool)](t, &t.enclosing.enclosingStruct, "enclosingStruct",
		func(ast.PNode) func() (*ast.PStructType, bool) { return none[*ast.PStructType]() },
		func(x ast.PNode) (func() (*ast.PStructType, bool), bool) {
			if s, ok := x.(*ast.PStructType); ok {
				return opt(s), true
			}
			return nil, false
		})
}

// EnclosingPConstBlock mirrors `lazy val enclosingPConstBlock: PNode => Option[PConstDecl]`.
func (t *TypeInfoImpl) EnclosingPConstBlock() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PConstDecl, bool)] {
	return lazyDown[func() (*ast.PConstDecl, bool)](t, &t.enclosing.enclosingPConstBlock, "enclosingPConstBlock",
		func(ast.PNode) func() (*ast.PConstDecl, bool) { return none[*ast.PConstDecl]() },
		func(x ast.PNode) (func() (*ast.PConstDecl, bool), bool) {
			if c, ok := x.(*ast.PConstDecl); ok {
				return opt(c), true
			}
			return nil, false
		})
}

// EnclosingPConstDecl mirrors `lazy val enclosingPConstDecl: PNode => Option[PConstSpec] = down[Option[PConstSpec]](None) { case x: PConstSpec => Some(x) }`.
func (t *TypeInfoImpl) EnclosingPConstDecl() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PConstSpec, bool)] {
	return lazyDown[func() (*ast.PConstSpec, bool)](t, &t.enclosing.enclosingPConstDecl, "enclosingPConstDecl",
		func(ast.PNode) func() (*ast.PConstSpec, bool) { return none[*ast.PConstSpec]() },
		func(x ast.PNode) (func() (*ast.PConstSpec, bool), bool) {
			if c, ok := x.(*ast.PConstSpec); ok {
				return opt(c), true
			}
			return nil, false
		})
}
}

// TypeSwitchConstraints mirrors `typeSwitchConstraints(id) = typeSwitchConstraintsLookup(id)(id)`.
func (t *TypeInfoImpl) TypeSwitchConstraints(id ast.PIdnNode) ast.SourceTypeSwitchCaseLeftVector {
	return t.typeSwitchConstraintsLookup().Apply(id)(ast.PNode(id))
}

// typeSwitchConstraintsLookup mirrors `private lazy val typeSwitchConstraintsLookup = paramAttr { id => { ... } }`.
func (t *TypeInfoImpl) typeSwitchConstraintsLookup() *sourcebase.CachedParamAttribute[ast.PIdnNode, ast.PNode, ast.SourceTypeSwitchCaseLeftVector] {
	return lazyParamAttr[ast.PIdnNode](t, &t.enclosing.typeSwitchConstraintsLookup, "typeSwitchConstraintsLookup",
		func(id ast.PIdnNode) func(ast.PNode) ast.SourceTypeSwitchCaseLeftVector {
			var rec func(ast.PNode) ast.SourceTypeSwitchCaseLeftVector
			rec = func(n ast.PNode) ast.SourceTypeSwitchCaseLeftVector {
				if parents := t.tree.Parent().Apply(n); len(parents) > 0 {
					p := parents[0]
					// `case tree.parent.pair(PTypeSwitchCase(left, _), s: PTypeSwitchStmt) if s.binder.exists(_.name == id.name) => left`
					if c, isCase := n.(*ast.PTypeSwitchCase); isCase {
						if s, isStmt := p.(*ast.PTypeSwitchStmt); isStmt && s.Binder.IsDefined() && s.Binder.Get().Name == id.GetName() {
							return c.Left
						}
					}
				}
				if s, isStmt := n.(*ast.PTypeSwitchStmt); isStmt {
					// Default case
					if s.Binder.IsDefined() && s.Binder.Get().Name == id.GetName() {
						return ast.NewSourceTypeSwitchCaseLeftVectorFromBuilderResult(nil)
					}
				}
				if parents := t.tree.Parent().Apply(n); len(parents) > 0 {
					return rec(parents[0])
				}
				util.Violation("every node, except the root, must have a parent: " + n.String())
				return ast.SourceTypeSwitchCaseLeftVector{}
			}
			return rec
		})
}

// ContainedIn mirrors `containedIn(n, s) = contained(n)(s)`.
func (t *TypeInfoImpl) ContainedIn(n, s ast.PNode) bool { return t.contained().Apply(n)(s) }

// contained mirrors `private lazy val contained = paramAttr[PNode, PNode, Boolean] { l => r => l match { case `r` => true; case tree.parent(p) => contained(p)(r); case _ => false } }`.
func (t *TypeInfoImpl) contained() *sourcebase.CachedParamAttribute[ast.PNode, ast.PNode, bool] {
	return lazyParamAttr[ast.PNode](t, &t.enclosing.contained, "contained",
		func(l ast.PNode) func(ast.PNode) bool {
			return func(r ast.PNode) bool {
				if l == r {
					return true
				}
				if p := t.tree.Parent().Apply(l); len(p) > 0 {
					return t.contained().Apply(p[0])(r)
				}
				return false
			}
		})
}

func distinctByName(xs []ast.PIdnNode) []ast.PIdnNode {
	seen := make(map[string]struct{}, len(xs))
	out := make([]ast.PIdnNode, 0, len(xs))
	for _, x := range xs {
		if _, dup := seen[x.GetName()]; dup {
			continue
		}
		seen[x.GetName()] = struct{}{}
		out = append(out, x)
	}
	return out
}

// FreeVariables mirrors `override def freeVariables(n) = freeVariablesAttr(n)`.
func (t *TypeInfoImpl) FreeVariables(n ast.PNode) []ast.PIdnNode {
	t.lazyMu.Lock()
	if t.enclosing.freeVariablesAttr == nil {
		t.enclosing.freeVariablesAttr = sourcebase.AttrWithName[ast.PNode]("freeVariablesAttr", func(node ast.PNode) []ast.PIdnNode {
			free := func(x ast.PIdnNode) bool {
				switch r := t.Entity().Apply(x).(type) {
				case *st.SingleLocalVariable:
					return !t.ContainedIn(r.Rep(), node)
				case *st.MultiLocalVariable:
					return !t.ContainedIn(r.Rep(), node)
				case *st.InParameter, *st.ReceiverParameter, *st.OutParameter:
					return true
				}
				return false
			}
			var out []ast.PIdnNode
			for _, c := range t.allChildren(node) {
				if x, ok := c.(ast.PIdnNode); ok && free(x) {
					out = append(out, x)
				}
			}
			return distinctByName(out)
		})
	}
	t.lazyMu.Unlock()
	return t.enclosing.freeVariablesAttr.Apply(n)
}

// FreeDeclared mirrors `override def freeDeclared(n) = freeDeclaredAttr(n)`.
func (t *TypeInfoImpl) FreeDeclared(n ast.PNode) []ast.PIdnNode {
	t.lazyMu.Lock()
	if t.enclosing.freeDeclaredAttr == nil {
		t.enclosing.freeDeclaredAttr = sourcebase.AttrWithName[ast.PNode]("freeDeclaredAttr", func(node ast.PNode) []ast.PIdnNode {
			var allDeclared []ast.PIdnNode
			for _, c := range t.allChildren(node) {
				switch decl := c.(type) {
				case *ast.PVarDecl:
					for _, id := range decl.Left.Values() {
						if d, ok := id.(*ast.PIdnDef); ok {
							allDeclared = append(allDeclared, d)
						}
					}
				case *ast.PShortVarDecl:
					for _, id := range decl.Left.Values() {
						if u, ok := id.(*ast.PIdnUnk); ok && t.IsDef(u) {
							allDeclared = append(allDeclared, u)
						}
					}
				case *ast.PAssignSuchThat:
					allDeclared = append(allDeclared, decl.Left)
				}
			}
			allDeclared = distinctByName(allDeclared)
			return filterByNameIn(t.FreeVariables(node), allDeclared)
		})
	}
	t.lazyMu.Unlock()
	return t.enclosing.freeDeclaredAttr.Apply(n)
}

func filterByNameIn(xs, names []ast.PIdnNode) []ast.PIdnNode {
	var out []ast.PIdnNode
	for _, l := range xs {
		for _, r := range names {
			if l.GetName() == r.GetName() {
				out = append(out, l)
				break
			}
		}
	}
	return out
}

// FreeModified mirrors `override def freeModified(n) = freeModifiedAttr(n)`.
func (t *TypeInfoImpl) FreeModified(n ast.PNode) []ast.PIdnNode {
	t.lazyMu.Lock()
	if t.enclosing.freeModifiedAttr == nil {
		t.enclosing.freeModifiedAttr = sourcebase.AttrWithName[ast.PNode]("freeModifiedAttr", func(node ast.PNode) []ast.PIdnNode {
			modified := func(ass ast.PAssignee) *ast.PIdnNode {
				switch a := ass.(type) {
				case *ast.PNamedOperand:
					return &a.Id
				case *ast.PDot:
					return &a.Id
				}
				return nil
			}
			var allModified []ast.PIdnNode
			for _, c := range t.allChildren(node) {
				switch ass := c.(type) {
				case *ast.PAssignment:
					for _, l := range ass.Left.Values() {
						if id := modified(l); id != nil {
							allModified = append(allModified, *id)
						}
					}
				case *ast.PAssignmentWithOp:
					if id := modified(ass.Left); id != nil {
						allModified = append(allModified, *id)
					}
				case *ast.PShortVarDecl:
					for _, id := range ass.Left.Values() {
						if u, ok := id.(*ast.PIdnUnk); ok && !t.IsDef(u) {
							allModified = append(allModified, u)
						}
					}
				}
			}
			// free declarations also count as modifications
			allModified = distinctByName(append(allModified, t.FreeDeclared(node)...))
			return filterByNameIn(t.FreeVariables(node), allModified)
		})
	}
	t.lazyMu.Unlock()
	return t.enclosing.freeModifiedAttr.Apply(n)
}

// CapturedLocalVariables mirrors `override def capturedLocalVariables(decl) = capturedVariablesAttr(tree.parent(decl).head.asInstanceOf[PFunctionLit])`.
func (t *TypeInfoImpl) CapturedLocalVariables(decl *ast.PClosureDecl) []ast.PIdnNode {
	parents := t.tree.Parent().Apply(decl)
	lit := parents[0].(*ast.PFunctionLit)
	t.lazyMu.Lock()
	if t.enclosing.capturedVariablesAttr == nil {
		t.enclosing.capturedVariablesAttr = sourcebase.AttrWithName[*ast.PFunctionLit]("capturedVariablesAttr", func(l *ast.PFunctionLit) []ast.PIdnNode {
			capturedVar := func(x ast.PIdnNode) bool {
				switch r := t.Entity().Apply(x).(type) {
				case *st.GlobalVariable:
					return false
				case st.Variable:
					return !t.ContainedIn(r.Rep(), l)
				}
				return false
			}
			var out []ast.PIdnNode
			for _, c := range t.allChildren(l.Decl) {
				if x, ok := c.(ast.PIdnNode); ok && capturedVar(x) {
					out = append(out, x)
				}
			}
			return distinctByName(out)
		})
	}
	t.lazyMu.Unlock()
	return t.enclosing.capturedVariablesAttr.Apply(lit)
}
