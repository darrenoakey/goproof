// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/GhostTypeTyping.scala.
//
// Scala `trait GhostTypeTyping extends BaseTyping { this: TypeInfoImpl => }` is a mixin on TypeInfoImpl,
// so it is translated as methods on *TypeInfoImpl in this package (integration owner ruling, board 110455).
//
// Hub members referenced below that do not yet exist as Go methods on *TypeInfoImpl are PROVISIONAL
// bindings: isType, wellDefStructType, structSymbType, typeSymbType.
// The Scala `lazy val ... attr` members adtSymbType and adtClauseSymbTypeAttr are built lazily under
// t.lazyMu (see ghost_stmt_typing.go, ghostTypingAttrs).
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// wellDefGhostType returns the well-definedness messages for a ghost type node.
// Scala: private[typing] def wellDefGhostType(typ: PGhostType): Messages.
func (t *TypeInfoImpl) wellDefGhostType(typ ast.PGhostType) []sourcebase.Message {
	switch n := typ.(type) {
	case *ast.PPermissionType:
		return sourcebase.NoMessages()
	case *ast.PIntegerGhostType:
		return sourcebase.NoMessages()
	case *ast.PSequenceType:
		return t.isTypeOut(n.Elem)
	case *ast.PSetType:
		return t.isTypeOut(n.Elem)
	case *ast.PMultisetType:
		return t.isTypeOut(n.Elem)
	case *ast.PMathematicalMapType:
		return append(t.isTypeOut(n.Keys), t.isTypeOut(n.Values)...)
	case *ast.POptionType:
		return t.isTypeOut(n.Elem)
	case *ast.PGhostPointerType:
		return t.isTypeOut(n.Elem)
	case *ast.PExplicitGhostStructType:
		return t.wellDefStructType(n.Actual, true)
	case *ast.PGhostSliceType:
		return t.isTypeOut(n.Elem)
	case *ast.PMethodReceiveGhostPointer:
		return t.isTypeOut(n.Typ)
	case *ast.PDomainType:
		return sourcebase.NoMessages()
	case *ast.PAdtType:
		// Scala: tree.parent(_: PTypeDef) first; otherwise an error.
		if p := t.tree.Parent().Apply(n); len(p) != 1 || !isTypeDefNode(p[0]) {
			return sourcebase.ErrorMessage(n, "Adt types are only allowed within type declarations.", true)
		}
		adt := t.adtSymbTypeOf(n)
		return append(t.AdtConstructorSet().Apply(adt).Errors(n), t.AdtMemberSet().Apply(adt).Errors(n)...)
	case *ast.PPredType:
		// well definedness implied by well definedness of children
		return sourcebase.NoMessages()
	default:
		util.Violation("unmatched ghost type")
		return nil
	}
}

// ghostTypeSymbType returns the Gobra type denoted by a ghost type node.
// Scala: private[typing] def ghostTypeSymbType(typ: PGhostType): Type.
func (t *TypeInfoImpl) ghostTypeSymbType(typ ast.PGhostType) st.Type {
	switch n := typ.(type) {
	case *ast.PPermissionType:
		return st.PermissionT
	case *ast.PIntegerGhostType:
		return st.NewIntT(util.UnboundedInteger)
	case *ast.PSequenceType:
		return st.NewSequenceT(t.typeSymbType(n.Elem))
	case *ast.PSetType:
		return st.NewSetT(t.typeSymbType(n.Elem))
	case *ast.PMultisetType:
		return st.NewMultisetT(t.typeSymbType(n.Elem))
	case *ast.PMathematicalMapType:
		return st.NewMathMapT(t.typeSymbType(n.Keys), t.typeSymbType(n.Values))
	case *ast.POptionType:
		return st.NewOptionT(t.typeSymbType(n.Elem))
	case *ast.PGhostPointerType:
		return st.NewGhostPointerT(t.typeSymbType(n.Elem))
	case *ast.PExplicitGhostStructType:
		return t.structSymbType(n.Actual, true)
	case *ast.PGhostSliceType:
		return st.NewGhostSliceT(t.typeSymbType(n.Elem))
	case *ast.PMethodReceiveGhostPointer:
		return st.NewGhostPointerT(t.typeSymbType(n.Typ))
	case *ast.PDomainType:
		return st.NewDomainT(n, t)
	case *ast.PAdtType:
		return t.adtSymbTypeOf(n)
	case *ast.PPredType:
		args := make([]st.Type, n.Args.Len())
		for i, a := range n.Args.Values() {
			args[i] = t.typeSymbType(a)
		}
		return st.NewPredT(args)
	default:
		util.Violation("unmatched ghost type")
		return nil
	}
}

// isTypeDefNode is Scala tree.parent(_: PTypeDef).
func isTypeDefNode(n ast.PNode) bool {
	_, ok := n.(*ast.PTypeDef)
	return ok
}

// adtClauseSymbTypesOf maps each clause of an ADT to its canonical AdtClauseT (Scala a.clauses.map(adtClauseSymbType)).
func (t *TypeInfoImpl) adtClauseSymbTypesOf(a *ast.PAdtType) []*st.AdtClauseT {
	out := make([]*st.AdtClauseT, 0, a.Clauses.Len())
	for _, c := range a.Clauses.Values() {
		out = append(out, t.AdtClauseSymbType(c))
	}
	return out
}

// adtSymbTypeOf is the canonical AdtT per ADT declaration (Scala lazy val adtSymbType).
// It requires that the parent of the ADT node is a PTypeDef.
func (t *TypeInfoImpl) adtSymbTypeOf(a *ast.PAdtType) st.Type {
	return t.ghostAdtSymbType().Apply(a)
}

// AdtClauseSymbType implements ExternalTypeInfo: the canonical AdtClauseT per clause.
// Scala: override def adtClauseSymbType(clause: PAdtClause): AdtClauseT = adtClauseSymbTypeAttr(clause).
// The clause is passed by pointer because the attribute and the tree are keyed by node identity.
func (t *TypeInfoImpl) AdtClauseSymbType(clause *ast.PAdtClause) *st.AdtClauseT {
	return t.ghostAdtClauseSymbTypeAttr().Apply(clause)
}
