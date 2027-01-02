// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GhostAssignability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// The trait's members are methods on *GhostSeparation; see ghost_typing.go for why.
package separation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// GhostAssignabilityContext is the part of the self type TypeInfoImpl that GhostAssignability uses.
type GhostAssignabilityContext interface {
	ExprOrType(n ast.PExpressionOrType) (ast.PExpression, ast.PType)
	Resolve(n ast.PExpressionOrType) (ap.Pattern, bool)
	ExprType(expr ast.PExpression) st.Type
	TypeSymbType(typ ast.PType) st.Type
	ArgGhostTyping(tag st.BuiltInMemberTag, args []st.Type) GhostType
	ReturnGhostTyping(tag st.BuiltInMemberTag, args []st.Type) GhostType
	// ClosureImplProofCall is `closureImplProofCallAttr(p)`.
	ClosureImplProofCall(p *ast.PClosureImplProof) *ast.PInvoke
}

// paramGhostContext is the member of viper.gobra.frontend.info.ExternalTypeInfo used on the
// context of a symbol. base.ExternalTypeInfo does not declare it, because package base cannot
// import package info; every context is an info.ExternalTypeInfo, which has it.
type paramGhostContext interface {
	IsParamGhost(param ast.PParameter) bool
}

// paramsGhostTyping is the body shared by the local argTyping, resultTyping and paramTyping
// functions of the Scala source: `ghostTuple(params.map(p => allGhost || context.isParamGhost(p)))`.
func paramsGhostTyping(params []ast.PParameter, allGhost bool, context st.ExternalTypeInfo) GhostType {
	ghosts := make([]bool, len(params))
	for i, p := range params {
		ghosts[i] = allGhost || context.(paramGhostContext).IsParamGhost(p)
	}
	return GhostTuple(ghosts)
}

// ghostAssignableToCallExpr checks that ghost arguments are not assigned to non-ghost arguments.
func (g *GhostSeparation) ghostAssignableToCallExpr(call *ap.FunctionCall) []sourcebase.Message {
	return g.argsAssignable(call, g.calleeArgGhostTyping(call).ToTuple())
}

func (g *GhostSeparation) argsAssignable(call *ap.FunctionCall, argTyping []bool) []sourcebase.Message {
	return generalGhostAssignableTo(g.ghostExprResultTyping, func(isRightGhost bool, isLeftGhost bool) []sourcebase.Message {
		return sourcebase.ErrorMessage(call.Callee.CalleeID(), "ghost error: ghost cannot be assigned to non-ghost", isRightGhost && !isLeftGhost)
	}, call.Args(), argTyping)
}

// ghostAssignableToClosureCall checks that ghost arguments are not assigned to non-ghost
// arguments in a call with spec.
func (g *GhostSeparation) ghostAssignableToClosureCall(call *ap.ClosureCall) []sourcebase.Message {
	target := g.closureSpecTarget(call.Spec)

	// If the closure variable being called is ghost or the spec specifies ghost or pure closures,
	// ghost is assignable to all parameters.
	if target.IsPure() || target.SpecifiesGhostClosures() || g.IsExprGhost(call.Callee) {
		return sourcebase.NoMessages()
	}

	specArgs, _ := g.closureSpecArgsAndResGhostTyping(call.MaybeSpec().Get())
	argTyping := specArgs.ToTuple()
	args := call.Args()
	msgs := sourcebase.NoMessages()
	for i := 0; i < min(len(args), len(argTyping)); i++ {
		msgs = append(msgs, sourcebase.ErrorMessage(args[i], "ghost error: ghost cannot be assigned to non-ghost", g.IsExprGhost(args[i]) && !argTyping[i])...)
	}
	return msgs
}

// resolveClosureSpecTarget is `resolve(spec.func) match { case Some(t: ap.ClosureSpecTarget) => t.symb }`.
func (g *GhostSeparation) resolveClosureSpecTarget(spec *ast.PClosureSpecInstance) (st.ClosureSpecTarget, bool) {
	pattern, _ := g.ctx.Resolve(spec.Func)
	t, ok := pattern.(ap.ClosureSpecTarget)
	if !ok {
		return nil, false
	}
	return t.GetSymb().(st.ClosureSpecTarget), true
}

// closureSpecTarget is the closure spec declaration or function literal referenced by spec.
func (g *GhostSeparation) closureSpecTarget(spec *ast.PClosureSpecInstance) st.ClosureSpecTarget {
	target, ok := g.resolveClosureSpecTarget(spec)
	if !ok {
		util.Violation(fmt.Sprintf("expected a closure spec or function literal, but got %v", spec.Func))
	}
	return target
}

// closureSpecArgsAndResGhostTyping returns the ghost types of the call arguments and results of a
// closure spec instance. The ghost type depends on that of the corresponding argument in the spec
// declaration or function literal and on whether the spec specifies ghost closures, but not on the
// ghostness of the closure spec declaration itself.
func (g *GhostSeparation) closureSpecArgsAndResGhostTyping(spec *ast.PClosureSpecInstance) (GhostType, GhostType) {
	target := g.closureSpecTarget(spec)
	// all arguments and results of closures specified by a ghost closure spec are ghost
	paramTyping := func(params []ast.PParameter) GhostType {
		return paramsGhostTyping(params, target.SpecifiesGhostClosures(), target.Context())
	}

	fArgs, fRes := target.Args(), target.Result().Outs.Values()

	noKeys := true
	for _, p := range spec.Params.Values() {
		if p.Key.IsDefined() {
			noKeys = false
			break
		}
	}

	var remaining []ast.PParameter
	if noKeys {
		remaining = fArgs[min(spec.Params.Len(), len(fArgs)):]
	} else {
		pSet := make(map[string]struct{})
		for _, key := range spec.ParamKeys().Values() {
			pSet[key] = struct{}{}
		}
		for _, arg := range fArgs {
			actual := arg
			if ghostParam, ok := arg.(*ast.PExplicitGhostParameter); ok {
				actual = ghostParam.Actual
			}
			if named, ok := actual.(*ast.PNamedParameter); ok {
				if _, isSet := pSet[named.Id.Name]; isSet {
					continue
				}
			}
			remaining = append(remaining, arg)
		}
	}
	return paramTyping(remaining), paramTyping(fRes)
}

// ghostAssignableToAssignee is the conservative ghost separation assignment check for assignment
// in actual and ghost code.
func (g *GhostSeparation) ghostAssignableToAssignee(exprs []ast.PExpression, lefts []ast.PAssignee) []sourcebase.Message {
	return generalGhostAssignableTo(g.ghostExprResultTyping, g.ghostAssigneeAssignmentMsg, exprs, lefts)
}

func (g *GhostSeparation) ghostAssigneeAssignmentMsg(isRightGhost bool, left ast.PAssignee) []sourcebase.Message {
	if g.isEnclosingGhost(left) {
		return g.ghostAssigneeAssignmentMsgInGhostCode(left)
	}
	return g.ghostAssigneeAssignmentMsgInActualCode(isRightGhost, left)
}

// ghostAssigneeAssignmentMsgInActualCode handles the case of assignments in actual code.
func (g *GhostSeparation) ghostAssigneeAssignmentMsgInActualCode(isRightGhost bool, left ast.PAssignee) []sourcebase.Message {
	switch n := left.(type) {
	case *ast.PDeref: // *x := e ~ !ghost(e)
		return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to pointer", isRightGhost)

	case *ast.PIndexedExp: // a[i] := e ~ !ghost(i) && !ghost(e)
		return append(
			sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to index expressions", isRightGhost),
			sourcebase.ErrorMessage(left, "ghost error: ghost index are not permitted in index expressions", g.ghostExprResultClassification(n.Index))...)

	case *ast.PNamedOperand: // x := e ~ ghost(e) ==> ghost(x)
		return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to non-ghost", isRightGhost && !g.ghostIdClassification(n.Id))

	case *ast.PDot:
		if base, _ := g.ctx.ExprOrType(n.Base); base != nil { // x.f := e ~ ghost(e) ==> ghostassignee(x.f)
			return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to non-ghost location", isRightGhost && !g.ghostLocationClassification(left))
		}
		pattern, _ := g.ctx.Resolve(n)
		if _, ok := pattern.(*ap.GlobalVariable); ok {
			return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to a global variable", isRightGhost)
		}
		return sourcebase.ErrorMessage(left, "ghost error: selections on types are not assignable", true)

	case *ast.PBlankIdentifier:
		return sourcebase.NoMessages()
	}
	panic(fmt.Sprintf("scala.MatchError: %T", left))
}

// ghostAssigneeAssignmentMsgInGhostCode handles the case of assignments in ghost code.
func (g *GhostSeparation) ghostAssigneeAssignmentMsgInGhostCode(left ast.PAssignee) []sourcebase.Message {
	return sourcebase.ErrorMessage(left, "ghost error: only ghost locations can be assigned to in ghost code", !g.ghostLocationClassification(left))
}

// ghostAssignableToId is the conservative ghost separation assignment check.
func (g *GhostSeparation) ghostAssignableToId(exprs []ast.PExpression, lefts []ast.PIdnNode) []sourcebase.Message {
	return generalGhostAssignableTo(g.ghostExprResultTyping, dfltGhostAssignableMsg(g, g.ghostIdClassification), exprs, lefts)
}

// ghostAssignableToParam is the conservative ghost separation assignment check.
func (g *GhostSeparation) ghostAssignableToParam(exprs []ast.PExpression, lefts []ast.PParameter) []sourcebase.Message {
	return generalGhostAssignableTo(g.ghostExprResultTyping, dfltGhostAssignableMsg(g, g.ghostParameterClassification), exprs, lefts)
}

// dfltGhostAssignableMsg is the default factory for producing messages that a ghost right-hand
// side cannot be assigned to a non-ghost left-hand side. The Scala parameter `pre`, the
// well-definedness condition for a left-hand side that must hold before `ghost` might be invoked,
// is wellGhostSeparated at every use. `ghost` classifies whether a left-hand side is ghost.
func dfltGhostAssignableMsg[L ast.PNode](g *GhostSeparation, ghost func(L) bool) func(bool, L) []sourcebase.Message {
	return func(isRightGhost bool, left L) []sourcebase.Message {
		if g.WellGhostSeparated(left).Valid() {
			// left is well-defined
			return sourcebase.ErrorMessage(left, "ghost error: ghost cannot be assigned to non-ghost", isRightGhost && !ghost(left))
		}
		// we skip all dependent checks as left is not well-defined.
		// we assume that the corresponding messages about left's non-well-definedness are reported when visiting left in the AST.
		return sourcebase.NoMessages()
	}
}

func generalGhostAssignableTo[R, L any](typing func(R) GhostType, msg func(bool, L) []sourcebase.Message, rights []R, lefts []L) []sourcebase.Message {
	msgs := sourcebase.NoMessages()
	switch property.NonStrictAssignMode(len(lefts), len(rights)) {
	case property.Single:
		for i, r := range rights {
			msgs = append(msgs, msg(typing(r).IsGhost(), lefts[i])...)
		}
		return msgs

	case property.Multi:
		gt := typing(rights[0])
		for idx, l := range lefts {
			msgs = append(msgs, msg(gt.IsIdxGhost(idx), l)...)
		}
		return msgs

	case property.Variadic:
		if len(lefts)-1 == len(rights) {
			// if the variadic argument is not passed
			for i, r := range rights {
				msgs = append(msgs, msg(typing(r).IsGhost(), lefts[i])...)
			}
			return msgs
		} else if len(rights) >= len(lefts) {
			// the last left-hand side is the variadic parameter and takes all remaining arguments
			for i, r := range rights {
				msgs = append(msgs, msg(typing(r).IsGhost(), lefts[min(i, len(lefts)-1)])...)
			}
			return msgs
		}
	}
	util.Violation("assignment mismatch")
	return nil
}

// calleeArgGhostTyping is the ghost type of the arguments of a callee.
func (g *GhostSeparation) calleeArgGhostTyping(call *ap.FunctionCall) GhostType {
	explicitGhostType := g.explicitCalleeArgGhostTyping(call)
	if !g.isCallImplicitlyGhost(call) {
		return explicitGhostType
	}
	// preserve the amount of entries in explicitGhostType but set all to true
	// if the call is implicitly ghost. In case there are no entries (i.e., it's not ghost),
	// simply return IsGhostType:
	if explicitGhostType.Length() == 0 {
		return IsGhostType()
	}
	ghosts := make([]bool, explicitGhostType.Length())
	for i := range ghosts {
		ghosts[i] = true
	}
	return GhostTuple(ghosts)
}

// explicitCalleeArgGhostTyping is the ghost type of the arguments of a callee based on explicit
// annotations of the parameter or callee. A parameter of a ghost member is ghost (even if such an
// explicit declaration is missing).
func (g *GhostSeparation) explicitCalleeArgGhostTyping(call *ap.FunctionCall) GhostType {
	switch p := call.Callee.(type) {
	case *ap.Function:
		return paramsGhostTyping(p.Symb.Args(), p.Symb.Ghost(), p.Symb.Context())
	case *ap.Closure:
		return paramsGhostTyping(p.Symb.Args(), p.Symb.Ghost(), p.Symb.Context())
	case *ap.ReceivedMethod:
		return paramsGhostTyping(p.Symb.Args(), p.Symb.Ghost(), p.Symb.Context())
	case *ap.MethodExpr:
		// first argument is the receiver which inherits its ghostness from the method's ghostness
		return prependGhost(p.Symb.Ghost(), paramsGhostTyping(p.Symb.Args(), p.Symb.Ghost(), p.Symb.Context()))
	case *ap.DomainFunction:
		return IsGhostType()
	case *ap.BuiltInFunction:
		return g.ctx.ArgGhostTyping(p.Symb.Tag(), g.exprTypes(call.Args()))
	case *ap.BuiltInReceivedMethod:
		return g.ctx.ArgGhostTyping(p.Symb.Tag(), []st.Type{g.ctx.ExprType(p.Recv)})
	case *ap.BuiltInMethodExpr:
		// first argument is the receiver which inherits its ghostness from the method's ghostness
		return prependGhost(p.Symb.Ghost(), g.ctx.ArgGhostTyping(p.Symb.Tag(), []st.Type{g.ctx.TypeSymbType(p.Typ)}))
	case *ap.ImplicitlyReceivedInterfaceMethod:
		return paramsGhostTyping(p.Symb.Args(), p.Symb.Ghost(), p.Symb.Context())
	}
	return NotGhostType() // conservative choice
}

func prependGhost(head bool, tail GhostType) GhostType {
	return GhostTuple(append([]bool{head}, tail.ToTuple()...))
}

func (g *GhostSeparation) exprTypes(exprs []ast.PExpression) []st.Type {
	types := make([]st.Type, len(exprs))
	for i, e := range exprs {
		types[i] = g.ctx.ExprType(e)
	}
	return types
}

// calleeGhostTyping is the ghost type of the callee itself (not considering its arguments or results).
func (g *GhostSeparation) calleeGhostTyping(call *ap.FunctionCall) GhostType {
	isExplicitlyGhost := call.Callee.Ghost()
	return Ghost(isExplicitlyGhost || g.isCallImplicitlyGhost(call))
}

// calleeReturnGhostTyping is the ghost type of the result of a callee.
func (g *GhostSeparation) calleeReturnGhostTyping(call *ap.FunctionCall) GhostType {
	// a result of a ghost member is ghost (even if such an explicit declaration is missing)
	resultTyping := func(result *ast.PResult, isMemberGhost bool, context st.ExternalTypeInfo) GhostType {
		ghosts := make([]bool, result.Outs.Len())
		for i, p := range result.Outs.Values() {
			ghosts[i] = isMemberGhost || context.(paramGhostContext).IsParamGhost(p) || g.isCallImplicitlyGhost(call)
		}
		return GhostTuple(ghosts)
	}

	switch p := call.Callee.(type) {
	case *ap.Function:
		return resultTyping(p.Symb.Result(), p.Symb.Ghost(), p.Symb.Context())
	case *ap.ReceivedMethod:
		return resultTyping(p.Symb.Result(), p.Symb.Ghost(), p.Symb.Context())
	case *ap.MethodExpr:
		return resultTyping(p.Symb.Result(), p.Symb.Ghost(), p.Symb.Context())
	case *ap.DomainFunction:
		return IsGhostType()
	case *ap.BuiltInFunction:
		return g.ctx.ReturnGhostTyping(p.Symb.Tag(), g.exprTypes(call.Args()))
	case *ap.BuiltInReceivedMethod:
		return g.ctx.ReturnGhostTyping(p.Symb.Tag(), []st.Type{g.ctx.ExprType(p.Recv)})
	case *ap.BuiltInMethodExpr:
		return g.ctx.ReturnGhostTyping(p.Symb.Tag(), []st.Type{g.ctx.TypeSymbType(p.Typ)})
	case *ap.ImplicitlyReceivedInterfaceMethod:
		return resultTyping(p.Symb.Result(), p.Symb.Ghost(), p.Symb.Context())
	}
	return IsGhostType() // conservative choice
}

// isCallImplicitlyGhost returns true if call should be treated as being ghost because it is not
// explicitly annotated as being ghost _and_ one of the arguments is ghost even though the
// corresponding parameter is not explicitly annotated as being ghost.
func (g *GhostSeparation) isCallImplicitlyGhost(call *ap.FunctionCall) bool {
	// we only do this special treatment for calls to pure functions as the call
	// can be erased without losing any side-effects. Furthermore, we have to do
	// this implicit treatment only if assignability of arguments to parameters
	// would otherwise fail:
	argTyping := g.explicitCalleeArgGhostTyping(call).ToTuple()
	assignable := g.argsAssignable(call, argTyping)
	return call.Callee.IsPure() && len(assignable) != 0
}

// provenSpecMatchesInGhostnessWithCall: if a closure is not ghost, the arguments and results of all
// the specs it can be called with must have the same ghostness, so that removing ghost arguments
// yields a consistent result. To ensure this, we make sure, for all spec implementation proofs, that
// the ghostness of the arguments and result of the spec matches that of the call inside.
func (g *GhostSeparation) provenSpecMatchesInGhostnessWithCall(p *ast.PClosureImplProof) []sourcebase.Message {
	target := g.closureSpecTarget(p.Impl.Spec)
	specArgs, specRes := g.closureSpecArgsAndResGhostTyping(p.Impl.Spec)

	if target.SpecifiesGhostClosures() {
		// Calls with a ghost spec are ghost. Thus, the implementing closure must not have any side effects on actual
		// state, which is the case if it is pure or if it is ghost itself.
		return sourcebase.ErrorMessage(p.Impl.Closure,
			fmt.Sprintf("only ghost or pure closures can implement the ghost closure spec %v, but %v is neither", p.Impl.Spec, p.Impl.Closure),
			!target.IsPure() && !g.IsExprGhost(p.Impl.Closure))
	}

	c := g.ctx.ClosureImplProofCall(p)
	// If the callee is ghost, we don't care about the ghostness of the arguments.
	if g.IsExprGhost(c.Base.(ast.PExpression)) {
		return sourcebase.NoMessages()
	}
	pattern, _ := g.ctx.Resolve(c)
	switch call := pattern.(type) {
	case *ap.FunctionCall:
		message := fmt.Sprintf("the ghostness of arguments and results of %v and %v does not match", p.Impl.Spec, c.Base)
		// Scala constructs both components of the tuple before comparing it.
		callArgs, callRes := g.calleeArgGhostTyping(call), g.calleeReturnGhostTyping(call)
		return sourcebase.ErrorMessage(c, message,
			!(ghostTypesEqual(specArgs, callArgs) && ghostTypesEqual(specRes, callRes)))
	case *ap.ClosureCall:
		// Scala interpolates the Option c.spec, which renders as Some(...); a closure call has a spec.
		message := fmt.Sprintf("the ghostness of arguments and results of %v and Some(%v) does not match", p.Impl.Spec, c.Spec.Get())
		callArgs, callRes := g.closureSpecArgsAndResGhostTyping(call.Spec)
		return sourcebase.ErrorMessage(c, message,
			!(ghostTypesEqual(specArgs, callArgs) && ghostTypesEqual(specRes, callRes)))
	}
	util.Violation("expected function call")
	return nil
}

// ghostTypesEqual is case-class equality of TupleGhostType, the only GhostType.
func ghostTypesEqual(left, right GhostType) bool {
	return left.(*TupleGhostType).Equal(right.(*TupleGhostType))
}

func (g *GhostSeparation) closureCallReturnGhostTyping(call *ast.PInvoke) GhostType {
	target, ok := g.resolveClosureSpecTarget(call.Spec.Get())
	if !ok {
		return IsGhostType() // conservative choice
	}
	// a result is ghost if the closure is ghost (even if such an explicit declaration is missing)
	isCallGhost := target.SpecifiesGhostClosures() || g.IsExprGhost(call.Base.(ast.PExpression))
	return paramsGhostTyping(target.Result().Outs.Values(), isCallGhost, target.Context())
}
