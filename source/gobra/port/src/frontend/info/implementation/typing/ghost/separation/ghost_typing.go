// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GhostTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// Scala's `trait GhostTyping extends GhostClassifier { this: TypeInfoImpl => }` is mixed into
// TypeInfoImpl. Package frontend/info imports this package (for GhostClassifier) and package
// implementation imports frontend/info, so this file can import neither. The ghost separation
// traits are therefore methods on *GhostSeparation, and the members they reach through the
// self type are declared by GhostTypingContext, with the signatures *TypeInfoImpl already has.
//
// The Scala lazy vals are attributes created together on first use. An unmatched Scala
// pattern (MatchError) is a panic naming the dynamic type.
package separation

import (
	"fmt"
	"sync"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// GhostTypingContext is the part of the self type TypeInfoImpl that GhostTyping uses.
type GhostTypingContext interface {
	// ExprOrType returns Left as (expr, nil) and Right as (nil, typ).
	ExprOrType(n ast.PExpressionOrType) (ast.PExpression, ast.PType)
	Resolve(n ast.PExpressionOrType) (ap.Pattern, bool)
	ExprType(expr ast.PExpression) st.Type
	Entity() *sourcebase.CachedAttribute[ast.PIdnNode, st.Entity]
	UnderlyingType() *sourcebase.CachedAttribute[st.Type, st.Type]
	IsEnclosingGhost() *sourcebase.CachedAttribute[ast.PNode, bool]
	TryEnclosingClosureImplementationProof() *sourcebase.CachedAttribute[ast.PNode, func() (*ast.PClosureImplProof, bool)]
	EnclosingCodeRootWithResult(s ast.PStatement) ast.PCodeRootWithResult
	// Children is `tree.child(n)`.
	Children(n ast.PNode) []ast.PNode
	// IsPureExpression is `isPureExpr(expr).isEmpty`.
	IsPureExpression(expr ast.PExpression) bool
}

// ghostTypingAttrs holds the lazy vals of GhostTyping.
type ghostTypingAttrs struct {
	once sync.Once

	member                    *sourcebase.CachedAttribute[ast.PMember, bool]
	stmt                      *sourcebase.CachedAttribute[ast.PStatement, bool]
	expr                      ghostInference[ast.PExpression, bool]
	exprTyping                ghostInference[ast.PExpression, GhostType]
	exprResult                ghostInference[ast.PExpression, bool]
	exprResultTyping          ghostInference[ast.PExpression, GhostType]
	location                  ghostInference[ast.PExpression, bool]
	locationTyping            ghostInference[ast.PExpression, GhostType]
	typ                       ghostInference[ast.PType, bool]
	id                        ghostInference[ast.PIdnNode, bool]
	parameter                 ghostInference[ast.PParameter, bool]
	noPropagationFromChildren *sourcebase.CachedAttribute[ast.PNode, bool]
}

func (g *GhostSeparation) typingAttrs() *ghostTypingAttrs {
	a := &g.typing
	a.once.Do(func() {
		a.member = sourcebase.AttrWithName[ast.PMember]("ghostMemberClassification", g.computeGhostMember)
		a.stmt = sourcebase.AttrWithName[ast.PStatement]("ghostStmtClassification", g.computeGhostStmt)
		a.expr = createGhostClassification(g, "ghostExprClassification", func(e ast.PExpression) bool {
			return g.ghostExprTyping(e).IsGhost()
		})
		a.exprTyping = createGhostTyping(g, "ghostExprTyping", g.computeGhostExprTyping)
		a.exprResult = createGhostClassification(g, "ghostExprResultClassification", func(e ast.PExpression) bool {
			return g.ghostExprResultTyping(e).IsGhost()
		})
		a.exprResultTyping = createGhostTyping(g, "ghostExprResultTyping", g.computeGhostExprResultTyping)
		a.location = createGhostClassification(g, "ghostLocationClassification", func(e ast.PExpression) bool {
			return g.ghostLocationTyping(e).IsGhost()
		})
		a.locationTyping = createGhostTyping(g, "ghostLocationTyping", g.computeGhostLocationTyping)
		a.typ = createGhostClassification(g, "ghostTypeClassification", g.computeGhostType)
		a.id = createGhostClassification(g, "ghostIdClassification", g.computeGhostId)
		a.parameter = createGhostClassification(g, "ghostParameterClassification", computeGhostParameter)
		a.noPropagationFromChildren = sourcebase.AttrWithName[ast.PNode]("noGhostPropagationFromChildren", g.computeNoGhostPropagationFromChildren)
	})
	return a
}

// ghostInference is the function returned by createGhostTyping and createGhostClassification:
// `createWellDefInference(wellGhostSeparated.valid)(inference).andThen(_.getOrElse(violation(...)))`.
type ghostInference[X ast.PNode, Z any] struct {
	memo   *sourcebase.CachedAttribute[X, ghostInferenceResult[Z]]
	unsafe string
}

// ghostInferenceResult is Option[Z].
type ghostInferenceResult[Z any] struct {
	value   Z
	defined bool
}

func (i ghostInference[X, Z]) apply(n X) Z {
	res := i.memo.Apply(n)
	if !res.defined {
		util.Violation(i.unsafe)
	}
	return res.value
}

func createGhostInference[X ast.PNode, Z any](g *GhostSeparation, name string, unsafe string, inference func(X) Z) ghostInference[X, Z] {
	return ghostInference[X, Z]{
		unsafe: unsafe,
		memo: sourcebase.AttrWithName[X](name, func(n X) ghostInferenceResult[Z] {
			if !g.WellGhostSeparated(n).Valid() {
				return ghostInferenceResult[Z]{}
			}
			return ghostInferenceResult[Z]{value: inference(n), defined: true}
		}),
	}
}

func createGhostTyping[X ast.PNode](g *GhostSeparation, name string, typing func(X) GhostType) ghostInference[X, GhostType] {
	return createGhostInference(g, name, "ghost typing on unsafe node", typing)
}

func createGhostClassification[X ast.PNode](g *GhostSeparation, name string, classification func(X) bool) ghostInference[X, bool] {
	return createGhostInference(g, name, "ghost classification on unsafe node", classification)
}

func (g *GhostSeparation) isEnclosingGhost(n ast.PNode) bool {
	return g.ctx.IsEnclosingGhost().Apply(n)
}

func (g *GhostSeparation) inClosureImplementationProof(n ast.PNode) bool {
	_, ok := g.ctx.TryEnclosingClosureImplementationProof().Apply(n)()
	return ok
}

// ghostMemberClassification returns true iff member is classified as ghost.
func (g *GhostSeparation) ghostMemberClassification(member ast.PMember) bool {
	return g.typingAttrs().member.Apply(member)
}

func (g *GhostSeparation) computeGhostMember(member ast.PMember) bool {
	if _, ok := member.(ast.PGhostMember); ok {
		return true
	}
	return g.isEnclosingGhost(member)
}

// ghostStmtClassification returns true iff statement is classified as ghost.
func (g *GhostSeparation) ghostStmtClassification(stmt ast.PStatement) bool {
	return g.typingAttrs().stmt.Apply(stmt)
}

func (g *GhostSeparation) computeGhostStmt(stmt ast.PStatement) bool {
	if _, ok := stmt.(ast.PGhostStatement); ok {
		return true
	}
	if c, ok := stmt.(*ast.PCritical); ok {
		for _, s := range c.Stmts.Values() {
			if !g.ghostStmtClassification(s) {
				return false
			}
		}
		return true
	}
	if g.isEnclosingGhost(stmt) {
		return true
	}
	switch s := stmt.(type) {
	case *ast.PAssignment:
		for _, l := range s.Left.Values() {
			if !g.ghostExprClassification(l) {
				return false
			}
		}
		return true
	case *ast.PAssignmentWithOp:
		return g.ghostExprClassification(s.Left)
	case *ast.PShortVarDecl:
		return ghostVarDeclClassification(g, s.Left.Values(), s.Right.Values())
	case *ast.PVarDecl:
		return ghostVarDeclClassification(g, s.Left.Values(), s.Right.Values())
	case *ast.PExpressionStmt:
		return g.ghostExprClassification(s.Exp)
	}
	return false
}

// ghostVarDeclClassification is the local varDeclClassification of ghostStmtClassification.
func ghostVarDeclClassification[L ast.PIdnNode](g *GhostSeparation, left []L, right []ast.PExpression) bool {
	switch mode := property.StrictAssignMode(len(left), len(right)); {
	case mode == property.Single:
		// both sides have the same length in this mode
		for i, l := range left {
			if !(g.ghostIdClassification(l) || g.ghostExprResultClassification(right[i])) {
				return false
			}
		}
		return true

	case mode == property.Multi:
		// right should be a singleton vector
		isRightResultGhost := false
		for _, r := range right {
			if g.ghostExprResultClassification(r) {
				isRightResultGhost = true
				break
			}
		}
		for _, l := range left {
			if !(isRightResultGhost || g.ghostIdClassification(l)) {
				return false
			}
		}
		return true

	case mode == property.Error && len(right) == 0:
		for _, l := range left {
			if !g.ghostIdClassification(l) {
				return false
			}
		}
		return true
	}
	util.Violation("expected single or multi assignment mode")
	return false
}

// ghostExprClassification returns true iff expression is classified as ghost, i.e. whether ghost
// erasure should remove an expression. Note the difference to ghostExprResultClassification, in
// particular for function calls: ghostExprClassification returns true iff the callee is ghost.
// On the other hand, ghostExprResultClassification returns true iff the callee's result is ghost.
func (g *GhostSeparation) ghostExprClassification(expr ast.PExpression) bool {
	return g.typingAttrs().expr.apply(expr)
}

// ghostExprTyping returns the ghost typing of expression, i.e. whether ghost erasure should remove
// an expression. Note the difference to ghostExprResultTyping, in particular for function calls:
// ghostExprTyping returns the ghost typing of the callee. On the other hand, ghostExprResultTyping
// returns the ghost typing of the callee's results.
func (g *GhostSeparation) ghostExprTyping(expr ast.PExpression) GhostType {
	return g.typingAttrs().exprTyping.apply(expr)
}

func (g *GhostSeparation) computeGhostExprTyping(expr ast.PExpression) GhostType {
	if _, ok := expr.(ast.PGhostExpression); ok {
		return IsGhostType()
	}
	if _, ok := g.ctx.ExprType(expr).(st.GhostType); ok {
		return IsGhostType()
	}

	switch n := expr.(type) {
	case *ast.PNamedOperand:
		return Ghost(g.ghostIdClassification(n.Id))

	case *ast.PFunctionLit:
		return NotGhostType()

	case *ast.PCompositeLit:
		// struct literals occurring in ghost code are treated as ghost no matter whether the type is ghost or not
		if g.isEnclosingGhost(n) {
			return IsGhostType()
		}

	case *ast.PInvoke:
		base, _ := g.ctx.ExprOrType(n.Base)
		pattern, _ := g.ctx.Resolve(n)
		if base == nil {
			if _, ok := pattern.(*ap.Conversion); ok {
				return NotGhostType() // conversions cannot be ghost (for now)
			}
		} else {
			switch call := pattern.(type) {
			case *ap.FunctionCall:
				if g.inClosureImplementationProof(n) {
					return NotGhostType()
				}
				return g.calleeGhostTyping(call)
			case *ap.ClosureCall:
				if g.inClosureImplementationProof(n) {
					return NotGhostType()
				}
				// calls with a spec that specifies ghost closures are ghost
				if target, ok := g.resolveClosureSpecTarget(call.Spec); ok && target.SpecifiesGhostClosures() {
					return IsGhostType()
				}
				return g.ghostExprTyping(n.Base.(ast.PExpression))
			case *ap.PredicateCall:
				return IsGhostType()
			}
		}
		util.Violation("expected conversion, function call, or predicate call")
	}

	// catches ghost field reads, method calls, function calls since their id is ghost
	return Ghost(!g.noGhostPropagationFromChildren(expr))
}

// ghostExprResultClassification returns true iff expression is classified as ghost.
func (g *GhostSeparation) ghostExprResultClassification(expr ast.PExpression) bool {
	return g.typingAttrs().exprResult.apply(expr)
}

// ghostExprResultTyping returns ghost typing of expression.
func (g *GhostSeparation) ghostExprResultTyping(expr ast.PExpression) GhostType {
	return g.typingAttrs().exprResultTyping.apply(expr)
}

func (g *GhostSeparation) computeGhostExprResultTyping(expr ast.PExpression) GhostType {
	n, ok := expr.(*ast.PInvoke)
	if !ok {
		return g.ghostExprTyping(expr)
	}
	base, _ := g.ctx.ExprOrType(n.Base)
	pattern, _ := g.ctx.Resolve(n)
	if base == nil {
		if _, ok := pattern.(*ap.Conversion); ok {
			return NotGhostType() // conversions cannot be ghost (for now)
		}
	} else {
		switch call := pattern.(type) {
		case *ap.FunctionCall:
			return g.calleeReturnGhostTyping(call)
		case *ap.ClosureCall:
			return g.closureCallReturnGhostTyping(n)
		case *ap.PredicateCall:
			return IsGhostType()
		}
	}
	util.Violation("expected conversion, function call, or predicate call")
	return nil
}

// ghostLocationClassification returns true iff expression refers to a ghost location
// (ghost heap or local ghost variable).
func (g *GhostSeparation) ghostLocationClassification(expr ast.PExpression) bool {
	return g.typingAttrs().location.apply(expr)
}

// ghostLocationTyping returns ghost typing of the location that expression represents.
func (g *GhostSeparation) ghostLocationTyping(expr ast.PExpression) GhostType {
	return g.typingAttrs().locationTyping.apply(expr)
}

func (g *GhostSeparation) computeGhostLocationTyping(expr ast.PExpression) GhostType {
	underlyingExprType := func(e ast.PExpression) st.Type {
		return g.ctx.UnderlyingType().Apply(g.ctx.ExprType(e))
	}

	switch e := expr.(type) {
	case *ast.PNamedOperand:
		return Ghost(g.ghostIdClassification(e.Id))

	case *ast.PDeref:
		pattern, _ := g.ctx.Resolve(e)
		deref, ok := pattern.(*ap.Deref)
		if !ok {
			util.Violation("type-checker should only permit PDeref assignees that have the Deref pattern")
		}
		_, isGhostPointer := underlyingExprType(deref.Base).(*st.GhostPointerT)
		return Ghost(isGhostPointer)

	case *ast.PDot:
		pattern, _ := g.ctx.Resolve(e)
		switch s := pattern.(type) {
		case *ap.FieldSelection:
			isGhostField := g.ghostIdClassification(s.Id)
			isGhostEmbedding := false
			for _, p := range s.Path {
				if next, ok := p.(*resolution.Next); ok && next.Decl.Ghost() {
					isGhostEmbedding = true
					break
				}
			}
			baseType := underlyingExprType(s.Base)
			if isGhostField || isGhostEmbedding {
				return IsGhostType() // ghost fields and ghost embeddings are always ghost memory
			}
			if pointer, ok := baseType.(st.PointerT); ok {
				// (implicitly) dereferencing a field of a ghost pointer leads to a ghost heap location
				_, isGhostPointer := pointer.(*st.GhostPointerT)
				return Ghost(isGhostPointer)
			}
			return g.ghostLocationTyping(s.Base) // assignee is on the stack, recurse to find out if it's a ghost or actual variable
		case *ap.GlobalVariable:
			return Ghost(s.Symb.Ghost())
		}
		util.Violation("type-checker should only permit PDot assignees that are either field or global variable accesses")

	case *ast.PIndexedExp:
		t := underlyingExprType(e.Base)
		if !g.isPointerType(t) {
			return g.ghostLocationTyping(e.Base) // assignee is on the stack, recurse to find out if it's a ghost or actual variable
		}
		switch t.(type) {
		case *st.GhostPointerT, *st.GhostSliceT:
			return IsGhostType() // (implicitly) dereferencing a ghost pointer leads to a ghost heap location
		}
		return NotGhostType()
	}
	return g.ghostExprTyping(expr)
}

// isPointerType is UnderlyingType.scala's property isPointerType.
func (g *GhostSeparation) isPointerType(t st.Type) bool {
	underlying := g.ctx.UnderlyingType().Apply(t)
	if underlying == st.NilType {
		return true
	}
	switch underlying.(type) {
	case st.PointerT, *st.SliceT, *st.GhostSliceT, *st.MapT, *st.ChannelT, *st.FunctionT, *st.InterfaceT:
		return true
	}
	return false
}

// ghostTypeClassification returns true iff type is classified as ghost.
func (g *GhostSeparation) ghostTypeClassification(typ ast.PType) bool {
	return g.typingAttrs().typ.apply(typ)
}

func (g *GhostSeparation) computeGhostType(typ ast.PType) bool {
	switch t := typ.(type) {
	case ast.PGhostType:
		return true
	case *ast.PBoolType, ast.PIntegerType, ast.PFloatType, *ast.PStringType, *ast.PFunctionType, *ast.PInterfaceType:
		return false
	case *ast.PArrayType:
		return g.IsTypeGhost(t.Elem)
	case *ast.PSliceType:
		return g.IsTypeGhost(t.Elem)
	case *ast.PMapType:
		return g.IsTypeGhost(t.Key) || g.IsTypeGhost(t.Elem)
	// the members of the sealed trait PChannelType
	case *ast.PBiChannelType:
		return g.IsTypeGhost(t.Elem)
	case *ast.PSendChannelType:
		return g.IsTypeGhost(t.Elem)
	case *ast.PRecvChannelType:
		return g.IsTypeGhost(t.Elem)
	// the members of the sealed trait PMethodRecvType; PMethodReceiveGhostPointer is a PGhostType
	case *ast.PMethodReceiveName:
		return g.IsTypeGhost(t.Typ)
	case *ast.PMethodReceiveActualPointer:
		return g.IsTypeGhost(t.Typ)
	case *ast.PStructType:
		return false // `PExplicitGhostStructType` is already captured by the `PGhostType` case above
	case *ast.PVariadicType:
		return g.IsTypeGhost(t.Elem)
	case *ast.PNamedOperand, *ast.PDeref, *ast.PDot:
		pattern, _ := g.ctx.Resolve(typ)
		tp, ok := pattern.(ap.Type)
		if !ok {
			return false
		}
		switch p := tp.(type) {
		case ap.Symbolic:
			return p.GetSymb().Ghost()
		case *ap.PointerType:
			return g.IsTypeGhost(p.Base)
		}
		panic(fmt.Sprintf("scala.MatchError: %T", tp))
	}
	panic(fmt.Sprintf("scala.MatchError: %T", typ))
}

// ghostIdClassification returns true iff identifier is classified as ghost.
func (g *GhostSeparation) ghostIdClassification(id ast.PIdnNode) bool {
	return g.typingAttrs().id.apply(id)
}

func (g *GhostSeparation) computeGhostId(id ast.PIdnNode) bool {
	switch r := g.ctx.Entity().Apply(id).(type) {
	case *st.SingleLocalVariable:
		return r.Ghost() || (r.Exp().IsDefined() && g.ghostExprResultClassification(r.Exp().Get()))
	case *st.MultiLocalVariable:
		return r.Ghost() || g.ghostExprResultTyping(r.Exp).IsIdxGhost(r.Idx)
	case *st.Closure:
		return true
	case st.Regular:
		return r.Ghost()
	}
	util.Violation("expected Regular Entity")
	return false
}

// ghostParameterClassification returns true iff parameter is classified as ghost.
func (g *GhostSeparation) ghostParameterClassification(param ast.PParameter) bool {
	return g.typingAttrs().parameter.apply(param)
}

func computeGhostParameter(param ast.PParameter) bool {
	switch param.(type) {
	case ast.PActualParameter:
		return false
	case *ast.PExplicitGhostParameter:
		return true
	}
	panic(fmt.Sprintf("scala.MatchError: %T", param))
}

// noGhostPropagationFromChildren returns true iff node does not contain ghost expression or id
// that is not contained in another statement.
func (g *GhostSeparation) noGhostPropagationFromChildren(node ast.PNode) bool {
	return g.typingAttrs().noPropagationFromChildren.Apply(node)
}

func (g *GhostSeparation) computeNoGhostPropagationFromChildren(node ast.PNode) bool {
	noGhostPropagationFromSelfAndChildren := func(n ast.PNode) bool {
		switch x := n.(type) {
		case ast.PIdnNode:
			return !g.ghostIdClassification(x)
		case ast.PExpression:
			return !g.ghostExprClassification(x)
		case ast.PStatement, ast.PParameter, *ast.PResult:
			return true
		}
		return g.noGhostPropagationFromChildren(n)
	}

	var childrenToVisit []ast.PNode
	if p, ok := node.(ast.PProofAnnotation); ok {
		childrenToVisit = p.NonGhostChildren()
	} else {
		childrenToVisit = g.ctx.Children(node)
	}
	for _, c := range childrenToVisit {
		if !noGhostPropagationFromSelfAndChildren(c) {
			return false
		}
	}
	return true
}

// GhostClassifier interface

func (g *GhostSeparation) IsMemberGhost(member ast.PMember) bool {
	return g.ghostMemberClassification(member)
}

func (g *GhostSeparation) IsStmtGhost(stmt ast.PStatement) bool {
	return g.ghostStmtClassification(stmt)
}

// IsExprGhost is the default body of GhostClassifier.isExprGhost.
func (g *GhostSeparation) IsExprGhost(expr ast.PExpression) bool {
	return g.ExprGhostTyping(expr).IsGhost()
}

func (g *GhostSeparation) ExprGhostTyping(expr ast.PExpression) GhostType {
	return g.ghostExprTyping(expr)
}

func (g *GhostSeparation) IsTypeGhost(typ ast.PType) bool {
	return g.ghostTypeClassification(typ)
}

func (g *GhostSeparation) IsIdGhost(id ast.PIdnNode) bool {
	return g.ghostIdClassification(id)
}

func (g *GhostSeparation) IsParamGhost(param ast.PParameter) bool {
	return g.ghostParameterClassification(param)
}

func (g *GhostSeparation) IsGhostLocation(expr ast.PExpression) bool {
	return g.ghostLocationClassification(expr)
}

func (g *GhostSeparation) IsStructClauseGhost(clause ast.PStructClause) bool {
	switch clause.(type) {
	case ast.PActualStructClause:
		return false
	case *ast.PExplicitGhostStructClause:
		return true
	}
	panic(fmt.Sprintf("scala.MatchError: %T", clause))
}

func (g *GhostSeparation) IsInterfaceClauseGhost(clause ast.PInterfaceClause) bool {
	switch m := clause.(type) {
	case *ast.PInterfaceName:
		return false
	case *ast.PMethodSig:
		return m.IsGhost
	case *ast.PMPredicateSig:
		return true
	}
	panic(fmt.Sprintf("scala.MatchError: %T", clause))
}

func (g *GhostSeparation) ExpectedReturnGhostTyping(ret *ast.PReturn) GhostType {
	outs := g.ctx.EnclosingCodeRootWithResult(ret).GetResult().Outs.Values()
	ghosts := make([]bool, len(outs))
	for i, out := range outs {
		ghosts[i] = g.IsParamGhost(out)
	}
	return GhostTuple(ghosts)
}

func (g *GhostSeparation) ExpectedArgGhostTyping(n *ast.PInvoke) GhostType {
	base, typ := g.ctx.ExprOrType(n.Base)
	pattern, _ := g.ctx.Resolve(n)
	if base == nil {
		if _, ok := pattern.(*ap.Conversion); ok {
			return NotGhostType()
		}
	} else {
		switch call := pattern.(type) {
		case *ap.FunctionCall:
			return g.calleeArgGhostTyping(call)
		case *ap.ClosureCall:
			return g.ExpectedClosureSpecArgGhostTyping(call.MaybeSpec().Get())
		case *ap.PredicateCall:
			return IsGhostType()
		}
	}
	// Scala interpolates the (Either, Option[Pattern]) pair. Patterns have no String method in
	// this port, so the pattern is named by its type.
	side := fmt.Sprintf("Left(%v)", base)
	if base == nil {
		side = fmt.Sprintf("Right(%v)", typ)
	}
	resolved := "None"
	if pattern != nil {
		resolved = fmt.Sprintf("Some(%T)", pattern)
	}
	util.Violation(fmt.Sprintf("expected conversion, function call, or predicate call, but got (%s,%s)", side, resolved))
	return nil
}

// ExpectedClosureSpecArgGhostTyping is the overload expectedArgGhostTyping(spec: PClosureSpecInstance).
func (g *GhostSeparation) ExpectedClosureSpecArgGhostTyping(spec *ast.PClosureSpecInstance) GhostType {
	args, _ := g.closureSpecArgsAndResGhostTyping(spec)
	return args
}

func (g *GhostSeparation) IsExprPure(expr ast.PExpression) bool {
	return g.ctx.IsPureExpression(expr)
}
