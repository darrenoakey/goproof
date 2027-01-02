// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GhostWellDef.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package separation

import (
	"fmt"
	"sync"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// GhostValidityMessages distinguishes local diagnostics from an invalid prerequisite,
// whose diagnostics are collected at their source rather than forwarded.
type GhostValidityMessages struct {
	messages []sourcebase.Message
	unsafe   bool
}

// Out returns only the diagnostics produced at this node.
func (m GhostValidityMessages) Out() []sourcebase.Message {
	if m.messages == nil {
		return sourcebase.NoMessages()
	}
	return m.messages
}

// Valid reports whether both the prerequisites and local checks passed.
func (m GhostValidityMessages) Valid() bool { return !m.unsafe && len(m.messages) == 0 }

// ghostWellDefAttrs holds the lazy vals of GhostWellDef. Scala mixes in Memoization after
// Safety, so the memoised computation includes the prerequisite check: it runs once per node,
// and a cyclic prerequisite is reported as an attribute cycle.
type ghostWellDefAttrs struct {
	once sync.Once
	node *sourcebase.CachedAttribute[ast.PNode, GhostValidityMessages]
	id   *sourcebase.CachedAttribute[ast.PIdnNode, GhostValidityMessages]
}

func (g *GhostSeparation) initGhostWellDef() {
	g.wellDef.once.Do(func() {
		g.wellDef.node = sourcebase.AttrWithName("wellGhostSeparated", g.computeWellGhostSeparated)
		g.wellDef.id = sourcebase.AttrWithName("idGhostSeparation", g.computeIDGhostSeparation)
	})
}

func (g *GhostSeparation) selfWellGhostSeparated(n ast.PNode) bool {
	if id, ok := n.(ast.PIdnNode); ok {
		return g.idGhostSeparation(id).Valid()
	}
	return g.WellGhostSeparated(n).Valid()
}

// WellGhostSeparated checks ordinary well-definedness and child ghost separation
// before running the node's own ghost-separation rule.
func (g *GhostSeparation) WellGhostSeparated(n ast.PNode) GhostValidityMessages {
	g.initGhostWellDef()
	return g.wellDef.node.Apply(n)
}

func (g *GhostSeparation) computeWellGhostSeparated(n ast.PNode) GhostValidityMessages {
	if !g.ctx.IsWellDefined(n) {
		return GhostValidityMessages{unsafe: true}
	}
	for _, child := range g.ctx.Children(n) {
		if !g.selfWellGhostSeparated(child) {
			return GhostValidityMessages{unsafe: true}
		}
	}
	var messages []sourcebase.Message
	switch n := n.(type) {
	case ast.PMember:
		messages = g.memberGhostSeparation(n)
	case ast.PStatement:
		messages = g.stmtGhostSeparation(n)
	case ast.PExpression:
		messages = g.exprGhostSeparation(n)
	case ast.PType:
		messages = g.typeGhostSeparation(n)
	case ast.PMisc:
		messages = g.miscGhostSeparation(n)
	}
	return GhostValidityMessages{messages: messages}
}

func (g *GhostSeparation) memberGhostSeparation(member ast.PMember) []sourcebase.Message {
	switch n := member.(type) {
	case *ast.PExplicitGhostMember, ast.PGhostMember:
		return nil
	case *ast.PVarDecl:
		if n.Typ.IsDefined() {
			typ := n.Typ.Get()
			return sourcebase.ErrorMessage(n, fmt.Sprintf("ghost error: expected an actual type but found %v", typ),
				g.IsTypeGhost(typ) && !g.isEnclosingGhost(n))
		}
		return nil
	case *ast.PTypeDef:
		return g.typeDeclGhostSeparation(n, n.Right)
	case *ast.PTypeAlias:
		return g.typeDeclGhostSeparation(n, n.Right)
	}
	if g.isEnclosingGhost(member) {
		return nil
	}
	if m, ok := member.(*ast.PMethodDecl); ok {
		var typ ast.PType
		switch receiver := m.Receiver.(type) {
		case *ast.PNamedReceiver:
			typ = receiver.Typ
		case *ast.PUnnamedReceiver:
			typ = receiver.Typ
		default:
			util.Violation(fmt.Sprintf("unexpected receiver: %T", receiver))
		}
		return sourcebase.ErrorMessage(m, "ghost error: expected an actual receiver type",
			g.IsTypeGhost(typ) && !g.isEnclosingGhost(m))
	}
	return nil
}

func (g *GhostSeparation) typeDeclGhostSeparation(decl ast.PTypeDecl, right ast.PType) []sourcebase.Message {
	// Require the declaration and RHS ghostness to agree so equality is unambiguous.
	out := sourcebase.ErrorMessage(decl, fmt.Sprintf("ghost error: expected an actual type but found %v", right),
		g.IsTypeGhost(right) && !g.isEnclosingGhost(decl))
	return append(out, sourcebase.ErrorMessage(decl, fmt.Sprintf("ghost error: expected a ghost type but found %v", right),
		!g.IsTypeGhost(right) && g.isEnclosingGhost(decl))...)
}

func (g *GhostSeparation) stmtGhostSeparation(stmt ast.PStatement) []sourcebase.Message {
	switch n := stmt.(type) {
	case *ast.PClosureImplProof:
		return g.provenSpecMatchesInGhostnessWithCall(n)
	case *ast.PAssignment:
		return g.ghostAssignableToAssignee(n.Right.Values(), n.Left.Values())
	case *ast.PAssignmentWithOp:
		return g.ghostAssignableToAssignee([]ast.PExpression{n.Right}, []ast.PAssignee{n.Left})
	case ast.PGhostStatement:
		return nil
	}
	if g.isEnclosingGhost(stmt) {
		return nil
	}
	switch n := stmt.(type) {
	case *ast.PForStmt:
		// The loop specification is allowed to contain ghost constructs.
		ghostChild := false
		if n.Pre.IsDefined() && !g.noGhostPropagationFromChildren(n.Pre.Get()) {
			ghostChild = true
		}
		if n.Post.IsDefined() && !g.noGhostPropagationFromChildren(n.Post.Get()) {
			ghostChild = true
		}
		if !g.noGhostPropagationFromChildren(n.Cond) {
			ghostChild = true
		}
		if !g.noGhostPropagationFromChildren(n.Body) {
			ghostChild = true
		}
		return sourcebase.ErrorMessage(n, "ghost error: Found ghost child expression but expected none", ghostChild)
	case ast.PMember:
		return g.memberGhostSeparation(n)
	case *ast.PLabeledStmt, *ast.PEmptyStmt, *ast.PBlock, *ast.PSeq, *ast.PExpressionStmt,
		*ast.POutline, *ast.PCritical, *ast.PShortForRange, *ast.PAssForRange:
		return nil
	case *ast.PSendStmt, *ast.PIfStmt, *ast.PExprSwitchStmt, *ast.PTypeSwitchStmt,
		*ast.PGoStmt, *ast.PSelectStmt, *ast.PBreak, *ast.PContinue, *ast.PGoto, *ast.PDeferStmt:
		return sourcebase.ErrorMessage(n, "ghost error: Found ghost child expression but expected none", !g.noGhostPropagationFromChildren(n))
	case *ast.PShortVarDecl:
		ids := make([]ast.PIdnNode, n.Left.Len())
		for i, id := range n.Left.Values() {
			ids[i] = id
		}
		return g.ghostAssignableToId(n.Right.Values(), ids)
	case *ast.PReturn:
		if n.Exps.Len() != 0 {
			if _, inProof := g.ctx.TryEnclosingClosureImplementationProof().Apply(n)(); !inProof {
				return g.ghostAssignableToParam(n.Exps.Values(), g.ctx.ReturnParameters(n))
			}
		}
		return nil
	default:
		util.Violation(fmt.Sprintf("unexpected statement in ghost separation: %T", n))
		return nil
	}
}

func (g *GhostSeparation) exprGhostSeparation(expr ast.PExpression) []sourcebase.Message {
	switch n := expr.(type) {
	case ast.PGhostExpression, *ast.PDot, *ast.PDeref, *ast.PIndexedExp, *ast.PSliceExp,
		*ast.PTypeAssertion, *ast.PNamedOperand, *ast.PNegation, *ast.PBitNegation, ast.PBinaryExp,
		*ast.PUnfolding, *ast.PAsserting, *ast.PLength, *ast.PCapacity, ast.PLiteral,
		*ast.PReference, *ast.PBlankIdentifier, *ast.PIota, *ast.PPredConstructor, *ast.PUnpackSlice:
		return nil
	case *ast.PCompositeLitOrPredConstructor:
		// Resolved into PCompositeLit/PPredConstructor before type-checking.
		util.Violation(fmt.Sprintf("unresolved literal/predicate-constructor ambiguity: %v", n))
	case *ast.PReceive:
		return sourcebase.ErrorMessage(n, "ghost error: Found ghost child expression, but expected none",
			!g.isEnclosingGhost(n) && !g.noGhostPropagationFromChildren(n))
	case *ast.PInvoke:
		return g.invokeGhostSeparation(n)
	case *ast.PNew:
		if g.isEnclosingGhost(n) {
			_, ok := g.ctx.ExprType(n).(*st.GhostPointerT)
			util.ViolationCondition(ok, func() string { return "Cannot allocate non-ghost memory in ghost code." })
		} else {
			_, ok := g.ctx.ExprType(n).(*st.ActualPointerT)
			util.ViolationCondition(ok, func() string { return "Cannot allocate ghost memory in non-ghost code." })
		}
	case *ast.PMake:
		if g.isEnclosingGhost(n) {
			_, ghostSlice := n.Typ.(*ast.PGhostSliceType)
			return sourcebase.ErrorMessage(n, "Allocating memory with make within ghost code is forbidden", !ghostSlice)
		}
		for _, arg := range n.Args.Values() {
			if !g.noGhostPropagationFromChildren(arg) {
				return sourcebase.ErrorMessage(n, "ghost error: make expressions may not contain ghost expressions", true)
			}
		}
	default:
		util.Violation(fmt.Sprintf("unexpected expression in ghost separation: %T", n))
	}
	return nil
}

func (g *GhostSeparation) invokeGhostSeparation(n *ast.PInvoke) []sourcebase.Message {
	expr, typ := g.ctx.ExprOrType(n.Base)
	resolved, _ := g.ctx.Resolve(n)
	if typ != nil {
		if _, conversion := resolved.(*ap.Conversion); conversion {
			return nil
		}
	}
	if expr != nil {
		switch call := resolved.(type) {
		case *ap.FunctionCall:
			out := sourcebase.ErrorMessage(n, "ghost error: Found call to non-ghost impure function in ghost code",
				g.isEnclosingGhost(n) && !g.calleeGhostTyping(call).IsGhost() && !g.ctx.IsPureExpression(n))
			return append(out, g.ghostAssignableToCallExpr(call)...)
		case *ap.ClosureCall:
			target := g.closureSpecTarget(call.Spec)
			out := sourcebase.ErrorMessage(n, fmt.Sprintf("ghost error: Found call to a closure with spec %v, which specifies neither ghost nor pure closures, in ghost code or with a ghost closure", call.Spec),
				(g.isEnclosingGhost(n) || g.IsExprGhost(call.Callee)) && !target.SpecifiesGhostClosures() && !target.IsPure())
			return append(out, g.ghostAssignableToClosureCall(call)...)
		case *ap.PredicateCall, *ap.PredExprInstance:
			return nil
		}
	}
	util.Violation("expected conversion, function call, or predicate call")
	return nil
}

func (g *GhostSeparation) typeGhostSeparation(typ ast.PType) []sourcebase.Message {
	switch n := typ.(type) {
	case ast.PGhostType, *ast.PInterfaceType:
		return nil
	case *ast.PStructType:
		var out []sourcebase.Message
		for _, field := range n.Fields().Values() {
			out = append(out, sourcebase.ErrorMessage(field, fmt.Sprintf("ghost error: expected an actual type but found %v", field.Typ),
				g.IsTypeGhost(field.Typ) && !g.isEnclosingGhost(field))...)
		}
		return out
	default:
		return sourcebase.ErrorMessage(n, "ghost error: Found ghost child expression, but expected none",
			!g.isEnclosingGhost(n) && !g.noGhostPropagationFromChildren(n))
	}
}

func (g *GhostSeparation) idGhostSeparation(id ast.PIdnNode) GhostValidityMessages {
	g.initGhostWellDef()
	return g.wellDef.id.Apply(id)
}

func (g *GhostSeparation) computeIDGhostSeparation(id ast.PIdnNode) GhostValidityMessages {
	if !g.ctx.ChildrenWellDefined(id) {
		return GhostValidityMessages{unsafe: true}
	}
	entity := g.ctx.Entity().Apply(id)
	if regular, ok := entity.(st.Regular); ok && regular.Context() != st.ExternalTypeInfo(g.ctx) {
		// Imported entities are assumed to be well-formed.
		return GhostValidityMessages{}
	}
	switch e := entity.(type) {
	case *st.SingleLocalVariable:
		// Ghost typing needs the initializer even when a type is supplied.
		exp := e.Exp()
		return GhostValidityMessages{unsafe: exp.IsDefined() && !g.WellGhostSeparated(exp.Get()).Valid()}
	case *st.Function:
		return g.checkSignatureGhostSeparation(e.Decl.Args.Values(), e.Decl.Result)
	case *st.Closure:
		return g.checkSignatureGhostSeparation(e.Lit.Decl.Args.Values(), e.Lit.Decl.Result)
	default:
		return GhostValidityMessages{}
	}
}

func (g *GhostSeparation) checkSignatureGhostSeparation(args []ast.PParameter, result *ast.PResult) GhostValidityMessages {
	for _, arg := range args {
		if !g.WellGhostSeparated(arg).Valid() {
			return GhostValidityMessages{unsafe: true}
		}
	}
	return GhostValidityMessages{unsafe: !g.WellGhostSeparated(result).Valid()}
}

func (g *GhostSeparation) miscGhostSeparation(misc ast.PMisc) []sourcebase.Message {
	switch p := misc.(type) {
	case ast.PGhostMisc:
		return nil
	case ast.PActualParameter:
		return sourcebase.ErrorMessage(p, fmt.Sprintf("ghost error: expected an actual type but found %v", p.GetType()),
			g.IsTypeGhost(p.GetType()) && !g.isEnclosingGhost(p))
	default:
		return nil
	}
}
