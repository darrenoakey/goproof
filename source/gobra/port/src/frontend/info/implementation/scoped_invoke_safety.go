// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ExprTyping.scala:243-366,1183-1202; Enclosing.scala:75-86.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
    "gobra-direct/frontend/info/implementation/property"
)

func (t *scopedExprSafety) invokeIn(s *sourcebase.AttributeScope,n *ast.PInvoke) []sourcebase.Message {
	mayInit := t.owner.mayInit.MayInitIn(s,n)
	inCritical := t.critical.ApplyIn(s,n)
	enc := t.functionOrMethod.ApplyIn(s,n)
	inGhostFunc := enc.Defined && t.owner.def.EnclosingGhostIn(s,enc.Value)
    var encOpensInvs bool
    // Original independent second enclosingFunctionOrMethod.exists.
    opensOwner:=t.functionOrMethod.ApplyIn(s,n)
    if opensOwner.Defined{
        switch f:=opensOwner.Value.(type){
        case *ast.PFunctionDecl:encOpensInvs=f.Spec.OpensInvs
        case *ast.PMethodDecl:encOpensInvs=f.Spec.OpensInvs
        }
    }
	base:=t.owner.ambiguity.exprOrTypeSourceIn(s,n.Base)
    resolved:=t.owner.ambiguity.resolveSourceIn(s,n)
    // Original outer tuple is built after both source expressions.
    pair:=&struct{base scopedSourceExprOrType;result ast.SourceAstOption[ap.Pattern]}{base,resolved}
    var callee ast.PExpression
    right:=false
    switch b:=pair.base.(type){
    case *scopedSourceExprLeft:callee=b.value
    case *scopedSourceExprRight:right=true
    default:panic(scopedReceiverCollectionUnavailable{stage:"actual invoke Either"})
    }
    var r ap.Pattern
    if !pair.result.IsEmpty(){r=pair.result.Get()}
    if p,ok:=r.(*ap.Conversion);right&&ok {
		ty := t.owner.SymbTypeIn(s,p.Typ)
		var bounds []sourcebase.Message
		if u:=t.owner.underlying.UnderlyingSourcePIn(s,p.Typ);!u.IsEmpty(){
            if _,integer:=u.Get().(ast.PIntegerType);integer{
				bounds = t.owner.intWithinBoundsIn(s,p.Arg, ty)
			}
		}
		return exprMessages(
			sourceGhostError(n,"Only calls to pure functions and pure methods can be revealed: Cannot reveal a conversion.",n.Reveal).values(),
			sourceAssignmentPropertyMessages(n,t.owner.sourceConvertibleResultIn(s,t.owner.ExprTypeIn(s,p.Arg),ty,mayInit)).values(), t.owner.typeSafety.isExpr.OutIn(s,p.Arg), bounds)
	}
	if callee != nil {
		switch p := r.(type) {
		case *ap.FunctionCall:
			isOpaque, isMayInit, isImported, isPure, isGhost, opensInvs := false, true, false, false, false, true
			switch f := p.Callee.GetSymb().(type) {
			case *st.Function:
				isOpaque, isMayInit, isImported, isPure, isGhost, opensInvs = f.IsOpaque(), f.Decl.Spec.MayBeUsedInInit, f.Context() != t.owner.assignability.local, f.IsPure(), f.Ghost(), f.Decl.Spec.OpensInvs
			case *st.MethodImpl:
				isOpaque, isMayInit, isImported, isPure, isGhost, opensInvs = f.IsOpaque(), f.Decl.Spec.MayBeUsedInInit, f.Context() != t.owner.assignability.local, f.IsPure(), f.Ghost(), f.Decl.Spec.OpensInvs
			}
			inCriticalMsgs := sourceGhostError(n, "Call to ghost method annotated with 'opensInvariants' in critical region is not allowed", isGhost && inCritical && opensInvs).values()
			outsideOpenMsgs := sourceGhostError(n, "Ghost function not annotated with `opensInvariants` calls ghost function annotated with `opensInvariants`.",
				inGhostFunc && !encOpensInvs && isGhost && !inCritical && opensInvs).values()
			var interfaceMsgs []sourcebase.Message
			if m, ok := p.Callee.(*ap.ReceivedMethod); ok {
				recv := t.owner.ExprTypeIn(s,m.Recv)
				if ctx,ok:=scopedTypeContext(recv); ok && ctx==t.owner.assignability.local {
                    _,isInterface:=t.owner.underlying.UnderlyingTypeIn(s,recv).(*st.InterfaceT)
                    // Actual UnderlyingType.isInterfaceType creates its
                    // PropertyResult (and by-name label on false) before
                    // .holds; only locally defined receiver paths demand it.
                    holds:=property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not an interface type",recv)},!isInterface).Holds()
                    if holds&&mayInit{
                        interfaceMsgs=sourceGhostError(n,"Call to interface method whose receiver is of an interface type defined in this package is disallowed within code that may run during the initialization of this package.",true).values()
                    }
				}
			}
			revealMsgs := sourceGhostError(n, "Cannot reveal call to non-opaque function.", n.Reveal && !isOpaque).values()
			_, isFunction := p.Callee.(*ap.Function)
			initMsgs := sourceGhostError(n, fmt.Sprintf("%s function is not callable", util.InitFuncName), isFunction && p.Callee.CalleeID().Name == util.InitFuncName).values()
			argsMsgs := t.functionLikeArgsIn(s,n, callee, mayInit, true)
			// Pure functions cannot assume the package invariant, so mayInit may always call them.
			mayInitMsgs := sourceGhostError(n, "Function called from 'mayInit' context is not 'mayInit'.", !isImported && t.owner.mayInit.MayInitIn(s,n) && !(isMayInit || isPure)).values()
			return exprMessages(outsideOpenMsgs, inCriticalMsgs, interfaceMsgs, revealMsgs, initMsgs, argsMsgs, mayInitMsgs)
		case *ap.ClosureCall:
			return exprMessages(
				sourceGhostError(n, "Only calls to pure functions and pure methods can be revealed: Cannot reveal a closure call.", n.Reveal).values(),
				t.callWithSpecIn(s,n),
				sourceGhostError(n, "Closures may not be called from code that may be executed during initialization", mayInit).values())
		case *ap.PredicateCall:
			var recvMsgs []sourcebase.Message
			switch pred := p.Predicate.(type) {
			case *ap.Predicate, *ap.PredicateExpr, *ap.BuiltInPredicate, *ap.BuiltInPredicateExpr, *ap.ImplicitlyReceivedInterfacePredicate:
			case *ap.PredExprInstance:
                args,known:=pred.ScopedSourceArgs()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate receiver expression args Vector"})}
				for _, arg := range args.Values() {
					recvMsgs = append(recvMsgs, t.owner.IsPureExprIn(s,arg)...)
				}
			case *ap.ReceivedPredicate:
				recvMsgs = exprMessages(t.owner.IsPureExprIn(s,pred.Recv))
			case *ap.BuiltInReceivedPredicate:
				recvMsgs = exprMessages(t.owner.IsPureExprIn(s,pred.Recv))
			default:
				util.Violation(fmt.Sprintf("unexpected predicate call target %v", pred))
			}
			var pureArgs []sourcebase.Message
            predicateArgs,known:=p.ScopedSourceArgs()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate call args Vector"})}
			for _, arg := range predicateArgs.Values() {
				pureArgs = append(pureArgs, t.owner.IsPureExprIn(s,arg)...)
			}
			argsMsgs:=t.functionLikeArgsIn(s,n,callee,mayInit,false)
			return exprMessages(sourceGhostError(n, "Only calls to pure functions and pure methods can be revealed: Cannot reveal a predicate instance.", n.Reveal).values(),recvMsgs,pureArgs,argsMsgs)
		case *ap.PredExprInstance:
			ty := t.owner.ExprTypeIn(s,callee)
			pred, ok := ty.(*st.PredT)
			if !ok {
				util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", ty))
			}
			var argsMsgs []sourcebase.Message
            if pred.ScopedSourcePredVectorMarked(){
                args,known:=pred.ScopedSourcePredVector()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual predicate invocation Type Vector"})}
                argsMsgs=t.sourceInvocationArgsIn(s,n,args,mayInit)
            }else{
                argsMsgs=t.invocationArgsIn(s,n,pred.Args(),mayInit)
            }
			return exprMessages(sourceGhostError(n,"Only calls to pure functions and pure methods can be revealed: Cannot reveal a predicate expression instance.",n.Reveal).values(),argsMsgs)
		default:
			if !n.Spec.IsDefined() {
				base, _ := t.owner.ambiguity.ResolveIn(s,callee)
				if _, spec := base.(*ap.ClosureSpec); !spec {
					if _, fn := t.owner.underlying.UnderlyingTypeIn(s,t.owner.ExprTypeIn(s,callee)).(*st.FunctionT); fn {
						return sourceGhostError(n, fmt.Sprintf("closures can only be called with a closure spec, e.g., '%v as spec', where 'spec' is a closure spec declaration or a named function literal", n), true).values()
					}
				}
			}
		}
	}
	return sourceGhostError(n, fmt.Sprintf("expected a call to a conversion, function, or predicate, but got %v", n), true).values()
}

func (t *scopedExprSafety) argTypesIn(s *sourcebase.AttributeScope,args []ast.PExpression) []st.Type {
	ty := make([]st.Type, len(args))
	for i, arg := range args {
		ty[i] = t.owner.ExprTypeIn(s,arg)
	}
	return ty
}

func (t *scopedExprSafety) argsMessagesIn(s *sourcebase.AttributeScope,args []ast.PExpression) []sourcebase.Message {
	var out []sourcebase.Message
	for _, arg := range args {
		out = append(out, t.owner.typeSafety.isExpr.OutIn(s,arg)...)
	}
	return out
}

func (t *scopedExprSafety) functionLikeArgsIn(s *sourcebase.AttributeScope,n *ast.PInvoke, callee ast.PExpression, mayInit, allowSpec bool) []sourcebase.Message {
	switch ty := t.owner.ExprTypeIn(s,callee).(type) {
	case *st.FunctionT:
		if ty.ScopedSourceFunctionVectorMarked(){
            // FunctionT(args,_) binds the actual retained holder at the
            // extractor before the independent spec guard.
            args,known:=ty.ScopedSourceFunctionVector()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual function invocation Type Vector"})}
            if allowSpec&&n.Spec.IsDefined(){return t.callWithSpecIn(s,n)}
            return t.sourceInvocationArgsIn(s,n,args,mayInit)
        }
        // Genuine unmarked legacy projection remains explicitly unqualified.
        if allowSpec&&n.Spec.IsDefined(){return t.callWithSpecIn(s,n)}
        return t.invocationArgsIn(s,n,ty.Args(),mayInit)
	case *st.AbstractType:
		args:=st.ScopedSourceMapInvocationTypes(n.Args,func(e ast.PExpression)st.Type{return t.owner.ExprTypeIn(s,e)})
        return t.owner.BuiltinSourceMessagesIn(s,ty,n,args)
	default:
		return sourceGhostError(n.Base, fmt.Sprintf("type error: got %v but expected function type or AbstractType", ty), true).values()
	}
}

// Original n.args map exprType then multiAssignableTo.errors and
// subsequent independent n.args.flatMap(isExpr.out). Source parameters
// must be retained by their actual FunctionT/PredT owner.
func(t *scopedExprSafety)sourceInvocationArgsIn(s *sourcebase.AttributeScope,n *ast.PInvoke,params st.ScopedSourceFrontendTypeVector,mayInit bool)[]sourcebase.Message{
    if n.Args.Len()==0{
        size,known:=params.ScopedSourceSize()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual invocation parameter Vector size"})}
        if size==0{return sourceGhostEmptyMessages().values()}
    }
    args:=st.ScopedSourceMapInvocationTypes(n.Args,func(e ast.PExpression)st.Type{return t.owner.ExprTypeIn(s,e)})
    result:=t.owner.assignability.SourceMultiResultIn(s,args,params,mayInit)
    return exprMessages(sourceAssignmentPropertyMessages(n,result).values(),t.argsMessagesIn(s,n.Args.Values()))
}

func (t *scopedExprSafety) invocationArgsIn(s *sourcebase.AttributeScope,n *ast.PInvoke, params []st.Type, mayInit bool) []sourcebase.Message {
	if n.Args.Len() == 0 && len(params) == 0 {
		return nil
	}
	return exprMessages(t.owner.assignability.MultiResultIn(s,t.argTypesIn(s,n.Args.Values()),params,mayInit).AsError(n), t.argsMessagesIn(s,n.Args.Values()))
}


func (t *scopedExprSafety) callWithSpecIn(s *sourcebase.AttributeScope,n *ast.PInvoke) []sourcebase.Message {
    o:=t.owner
    mayInit:=o.mayInit.MayInitIn(s,n)
    base:=rt.As[ast.PExpression](n.Base)
    spec:=n.Spec.Get()
    matches:=t.closureMatchesIn(s,base,spec)
    closure,typ:=o.ExprTypeIn(s,base),o.MiscTypeIn(s,n.Spec.Get())
    f,isFn:=closure.(*st.FunctionT)
    _,specIsFn:=typ.(*st.FunctionT)
    if !isFn || !specIsFn {
        return scopedAppendMessages(matches,sourceGhostError(base,fmt.Sprintf("expected function type, but got %v",closure),true).values())
    }
    msgs:=t.argsMessagesIn(s,n.Args.Values())
    if f.ScopedSourceFunctionVectorMarked(){
        // Original closure call first visits all args. The empty
        // guard demands tC.args only when n.args is empty; a failing
        // guard maps all RHS arg types before the distinct tC.args demand.
        empty:=false
        if n.Args.Len()==0{
            params,known:=f.ScopedSourceFunctionVector()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual closure call parameter Vector for empty guard"})}
            size,ok:=params.ScopedSourceSize()
            if !ok{panic(scopedReceiverCollectionUnavailable{stage:"actual closure call parameter size"})}
            empty=size==0
        }
        if !empty{
            args:=st.ScopedSourceMapInvocationTypes(n.Args,func(e ast.PExpression)st.Type{return o.ExprTypeIn(s,e)})
            params,known:=f.ScopedSourceFunctionVector()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual closure call parameter Vector"})}
            result:=o.assignability.SourceMultiResultIn(s,args,params,mayInit)
            msgs=scopedAppendMessages(msgs,sourceAssignmentPropertyMessages(base,result).values())
        }
    }else if n.Args.Len()!=0 || len(f.Args())!=0 {
        msgs=scopedAppendMessages(msgs,o.assignability.MultiResultIn(s,t.argTypesIn(s,n.Args.Values()),f.Args(),mayInit).AsError(base))
    }
    return scopedAppendMessages(matches,msgs)
}

func (t *scopedExprSafety) closureMatchesIn(s *sourcebase.AttributeScope,closure ast.PExpression,spec *ast.PClosureSpecInstance) []sourcebase.Message {
    o:=t.owner
    out:=o.typeSafety.isExpr.OutIn(s,closure)
    c,styp:=o.ExprTypeIn(s,closure),o.MiscTypeIn(s,spec)
    _,cFn:=c.(*st.FunctionT)
    _,sFn:=styp.(*st.FunctionT)
    if cFn && sFn {
        return scopedAppendMessages(out,sourceGhostError(spec,fmt.Sprintf("expected type %v, got %v of type %v",c,spec,styp),!o.identity.IdenticalIn(s,c,styp)).values())
    }
    return scopedAppendMessages(out,sourceGhostError(closure,fmt.Sprintf("expected function type, but got %v",c),true).values())
}
