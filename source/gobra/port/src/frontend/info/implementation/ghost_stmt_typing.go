// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/GhostStmtTyping.scala.
//
// Scala `trait GhostStmtTyping extends BaseTyping { this: TypeInfoImpl => }` is a mixin on TypeInfoImpl,
// so it is translated as methods on *TypeInfoImpl in this package (integration owner ruling, board 110455).
//
// Lazy attributes (Scala lazy val ... attr) are built on first use under t.lazyMu via sourcebase.AttrWithName,
// as in enclosing.go's lazyDown, and stored in the ghostTyping field block of TypeInfoImpl.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// ghostTypingAttrs holds the lazy attributes of the ghost typing traits.
// It is the value of the `// ghost typing (interfaces worker)` field block of TypeInfoImpl.
type ghostTypingAttrs struct {
	adtSymbType          *sourcebase.CachedAttribute[*ast.PAdtType, st.Type]
	adtClauseSymbType    *sourcebase.CachedAttribute[*ast.PAdtClause, *st.AdtClauseT]
	closureImplProofCall *sourcebase.CachedAttribute[*ast.PClosureImplProof, *ast.PInvoke]
	isPureExpr           *sourcebase.CachedAttribute[ast.PExpression, bool]
	isWeaklyPureExpr     *sourcebase.CachedAttribute[ast.PExpression, bool]
}

// lazyGhostAttr builds a ghost attribute on first use under t.lazyMu, as a Scala lazy val is initialized
// under synchronization.
func lazyGhostAttr[T, U any](t *TypeInfoImpl, slot **sourcebase.CachedAttribute[T, U], name string, f func(T) U) *sourcebase.CachedAttribute[T, U] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if *slot == nil {
		*slot = sourcebase.AttrWithName[T, U](name, f)
	}
	return *slot
}

// ghostAdtSymbType is the lazy val adtSymbType: attr { case a@tree.parent(decl: PTypeDef) => AdtT(...) }.
func (t *TypeInfoImpl) ghostAdtSymbType() *sourcebase.CachedAttribute[*ast.PAdtType, st.Type] {
	return lazyGhostAttr(t, &t.ghostTyping.adtSymbType, "adtSymbType", func(a *ast.PAdtType) st.Type {
		parent := t.tree.Parent().Apply(a)
		if len(parent) != 1 || !isTypeDefNode(parent[0]) {
			util.Violation(fmt.Sprintf("%v is not within a type declaration", a))
		}
		decl := parent[0].(*ast.PTypeDef)
		return st.NewAdtT(t.adtClauseSymbTypesOf(a), decl, t)
	})
}

// ghostAdtClauseSymbTypeAttr is the lazy val adtClauseSymbTypeAttr: the canonical AdtClauseT per clause.
func (t *TypeInfoImpl) ghostAdtClauseSymbTypeAttr() *sourcebase.CachedAttribute[*ast.PAdtClause, *st.AdtClauseT] {
	return lazyGhostAttr(t, &t.ghostTyping.adtClauseSymbType, "adtClauseSymbType", func(clause *ast.PAdtClause) *st.AdtClauseT {
		// Scala: case clause@tree.parent(tree.parent.pair(_: PAdtType, decl: PTypeDef)).
		var decl *ast.PTypeDef
		if parent := t.tree.Parent().Apply(clause); len(parent) == 1 {
			if adt, ok := parent[0].(*ast.PAdtType); ok {
				if grand := t.tree.Parent().Apply(adt); len(grand) == 1 {
					decl, _ = grand[0].(*ast.PTypeDef)
				}
			}
		}
		if decl == nil {
			util.Violation(fmt.Sprintf("%v is not within a type declaration", clause))
		}
		var fields []st.AdtFieldEntry
		for _, arg := range clause.Args.Values() {
			for _, f := range arg.Fields.Values() {
				fields = append(fields, st.AdtFieldEntry{Name: f.Id.Name, Type: t.typeSymbType(f.Typ)})
			}
		}
		return st.NewAdtClauseT(clause.Id.Name, fields, clause, decl, t)
	})
}

// closureImplProofCallAttr is the lazy val of the same name: the call nested in a closure implementation proof.
func (t *TypeInfoImpl) closureImplProofCallAttr() *sourcebase.CachedAttribute[*ast.PClosureImplProof, *ast.PInvoke] {
	return lazyGhostAttr(t, &t.ghostTyping.closureImplProofCall, "closureImplProofCallAttr", func(proof *ast.PClosureImplProof) *ast.PInvoke {
		call, ok := t.findCallDescendent(proof)
		if !ok {
			// Scala: findCallDescendent(proof).get
			panic(rt.NewNoSuchElementException("None.get"))
		}
		return call
	})
}

// findCallDescendent is Scala findCallDescendent(n: PNode): Option[PInvoke], returned as (PInvoke, bool).
func (t *TypeInfoImpl) findCallDescendent(n ast.PNode) (*ast.PInvoke, bool) {
	if call, ok := n.(*ast.PInvoke); ok {
		pattern, _ := t.Resolve(call)
		switch pattern.(type) {
		case *ap.FunctionCall, *ap.ClosureCall:
			return call, true
		default:
			return nil, false
		}
	}
	for _, c := range t.Children(n) {
		if r, ok := t.findCallDescendent(c); ok {
			return r, true
		}
	}
	return nil, false
}

// wellDefGhostStmt returns the well-definedness messages of a ghost statement.
// Scala: private[typing] def wellDefGhostStmt(stmt: PGhostStatement): Messages.
func (t *TypeInfoImpl) wellDefGhostStmt(stmt ast.PGhostStatement) []sourcebase.Message {
	switch n := stmt.(type) {
	case *ast.PExplicitGhostStatement:
		_, ghostifiable := n.Actual.(ast.PGhostifiableStatement)
		return sourcebase.ErrorMessage(n, "ghost error: expected ghostifiable statement", !ghostifiable)
	case *ast.PAssert:
		return t.assignableToSpec(n.Exp)
	case *ast.PRefute:
		return t.assignableToSpec(n.Exp)
	case *ast.PExhale:
		return t.assignableToSpec(n.Exp)
	case *ast.PAssume:
		return t.assignableToSpec(n.Exp)
	case *ast.PInhale:
		return t.assignableToSpec(n.Exp)
	case *ast.PFold:
		return t.wellDefFoldable(n.Exp)
	case *ast.PUnfold:
		return t.wellDefFoldable(n.Exp)
	case *ast.PAssertByProof:
		return sourcebase.ErrorMessage(n, "`assert P by { ... }` is currently not supported (cf. Gobra #1000). Use `assert P by contra { ... }` instead.", true)
	case ast.PAssertBy:
		exp := n.GetExp()
		return exprMessages(t.isExprOut(exp), t.isPureExpr(exp),
			t.ComparableTypes().Errors(typePair{t.exprType(exp), st.BooleanT}, exp))
	case *ast.POpenDupPkgInv:
		occursInInitMember := t.IsEnclosingMayInit(stmt)
		return sourcebase.ErrorMessage(stmt, "Opening the package invariant in a function that may execute during initialization is not allowed.", occursInInitMember)
	case *ast.PPackageWand:
		return exprMessages(t.assignableToSpec(n.Wand),
			sourcebase.ErrorMessage(n, "ghost error: expected ghostifiable statement", !isGhostifiableOptBlock(n.ProofScript)))
	case *ast.PApplyWand:
		return t.assignableToSpec(n.Wand)
	case *ast.PMatchStatement:
		mayInit := t.IsEnclosingMayInit(n)
		var out []sourcebase.Message
		for _, c := range n.Clauses.Values() {
			if p, ok := c.Pattern.(*ast.PMatchAdt); ok {
				out = append(out, t.AssignableTo().Errors(assignTriple{t.miscType(p), t.exprType(n.Exp), mayInit}, c)...)
			} else {
				out = append(out, t.ComparableTypes().Errors(typePair{t.miscType(c.Pattern), t.exprType(n.Exp)}, c)...)
			}
		}
		return append(out, t.isPureExpr(n.Exp)...)
	case *ast.PAssignSuchThat:
		// `var x T :| P` requires that `P` is a pure, boolean expression.
		return exprMessages(t.isExprOut(n.Cond),
			t.ComparableTypes().Errors(typePair{t.exprType(n.Cond), st.BooleanT}, n.Cond),
			t.isPureExpr(n.Cond))
	default:
		util.Violation("unmatched ghost statement")
		return nil
	}
}

// isGhostifiableOptBlock is Scala optBlock.forall(_.isInstanceOf[PGhostifiableStatement]), where optBlock is
// the Option[PBlock] proof script of a package statement: it holds if there is no block.
func isGhostifiableOptBlock(optBlock ast.SourceAstOption[*ast.PBlock]) bool {
	if optBlock.IsEmpty() {
		return true
	}
	block:=optBlock.Get()
	if block==nil { return false } // Scala null is not an instance.
	_, ok := any(block).(ast.PGhostifiableStatement)
	return ok
}

// wellDefFoldable returns the messages for a fold or unfold of a predicate access.
// Scala: private[typing] def wellDefFoldable(acc: PPredicateAccess): Messages.
func (t *TypeInfoImpl) wellDefFoldable(acc *ast.PPredicateAccess) []sourcebase.Message {
	// isAbstract: the Scala local function over symbol-table predicate kinds.
	isAbstract := func(p st.Predicate) bool {
		switch p := p.(type) {
		case *st.FPredicate:
			return !p.Decl.Body.IsDefined()
		case *st.MPredicateImpl:
			return !p.Decl.Body.IsDefined()
		case *st.MPredicateSpec:
			// While the predicate declaration in an interface has no body, folding its instances is
			// permitted: the fold resolves the body via the receiver's dynamic type. Folding fails at
			// verification time if the dynamic type cannot be resolved, e.g. for a nil receiver.
			return false
		default:
			util.Violation("unmatched predicate")
			return false
		}
	}

	// An unresolved predicate (Scala None) yields a nil pattern, which reaches the default case.
	resolved, _ := t.Resolve(acc.Pred)
	switch r := resolved.(type) {
	case *ap.PredExprInstance:
		return sourcebase.ErrorMessage(acc,
			fmt.Sprintf("expected a predicate constructor, but got %v", acc.Pred.Base),
			!isPredConstructorNode(acc.Pred.Base))
	case *ap.PredicateCall:
		switch pred := r.Predicate.(type) {
		case ap.SymbolicPredicateKind:
			return sourcebase.ErrorMessage(acc, "abstract predicates are not foldable", isAbstract(pred.GetSymb().(st.Predicate)))
		case ap.BuiltInPredicateKind:
			tag := pred.GetSymb().(st.BuiltInPredicate).Tag().(st.BuiltInPredicateTag)
			return sourcebase.ErrorMessage(acc, "abstract predicates are not foldable", tag.IsAbstract())
		case *ap.PredExprInstance:
			return sourcebase.ErrorMessage(acc, "predicate expression calls are not foldable", true)
		default:
			util.Violation("unmatched predicate kind")
			return nil
		}
	default:
		return sourcebase.ErrorMessage(acc, "unexpected predicate access", true)
	}
}

// isPredConstructorNode is Scala acc.pred.base.isInstanceOf[PPredConstructor].
func isPredConstructorNode(e any) bool {
	_, ok := e.(*ast.PPredConstructor)
	return ok
}
