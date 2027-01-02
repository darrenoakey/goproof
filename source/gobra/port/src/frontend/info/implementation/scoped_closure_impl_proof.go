// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06, StmtTyping.scala.
package implementation

import (
	"fmt"
	"strings"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/viper/rt"
	"gobra-direct/util"
)

type scopedClosureImplProofRule struct {
	o *scopedLocalTypingOwner
	call *sourcebase.ScopedCachedAttribute[*ast.PClosureImplProof,*ast.PInvoke]
}

type scopedClosureProofOutcome struct {
	messages []sourcebase.Message
	known bool
}

// Constructing a rule only creates its scoped call attribute.
func newScopedClosureImplProofRule(o *scopedLocalTypingOwner) *scopedClosureImplProofRule {
	return &scopedClosureImplProofRule{o:o, call:newScopedClosureProofCall(o)}
}

// checkIn is an opt-in typed donor, not a bool partial: unknown means this rule
// cannot decide. It must never be admitted, dropped, or reported as a mismatch.
func (t *scopedClosureImplProofRule) checkIn(s *sourcebase.AttributeScope, p *ast.PClosureImplProof) scopedClosureProofOutcome {
	o:=t.o
	impl,spec,body:=p.Impl,p.Impl.Spec,p.Block
	fn:=t.specTargetIn(s,spec)
	var specArgs ast.SourceParameterVector
	keyed:=false
	for _,entry:=range spec.Params.Values() { if entry.Key.IsDefined() { keyed=true; break } }
	if !keyed {
        specArgs=sourceClosureSpecTargetArgs(fn).ScopedSourceDrop(spec.Params.Len())
	} else {
        keys:=sourceClosureSpecKeysSet(spec.ParamKeys())
        args:=sourceClosureSpecTargetArgs(fn)
        specArgs=args.Filter(func(arg ast.PParameter)bool{
            name:=scopedClosureParamName(arg)
            return name.IsEmpty()||!sourceClosureSpecKeyContains(keys,name.Get())
        })
	}
	isPure:=fn.IsPure()
    // Original expectedCallArgs and expectedCallString are independent lazy
    // vals. A false base comparison never demands the argument builder.
    var callArgs rt.Lazy[ast.SourceMeasureTupleVector]
    expectedArgs:=func()ast.SourceMeasureTupleVector{return callArgs.Get(func()ast.SourceMeasureTupleVector{
        names:=scopedClosureParamNames(specArgs)
        out:=make([]ast.PExpression,0,len(names))
        for _,name:=range names{out=append(out,ast.NewPNamedOperand(ast.Init(&ast.PIdnUse{Name:name})))}
        return ast.NewSourceMeasureTupleVectorFromMapped(out)
    })}
    var callString rt.Lazy[string]
    expectedString:=func()string{return callString.Get(func()string{
        pattern,_:=o.ambiguity.ResolveIn(s,impl.Closure)
        closureText:=fmt.Sprintf("%v",impl.Closure)
        names:=scopedClosureParamNames(specArgs)
        suffix:=" [as _]"
        if _,local:=pattern.(*ap.LocalVariable);local{suffix=" as _"}
        return closureText+"("+strings.Join(names,",")+")"+suffix
    })}
    matches:=func(call *ast.PInvoke)(bool,bool){
        equal,known:=ast.ScopedAstExactProductEqual(call.Base,impl.Closure)
        if !known||!equal{return equal,known}
        args:=call.Args;expected:=expectedArgs()
        if args.Len()!=expected.Len(){return false,true}
        for i:=0;i<args.Len();i++{
            equal,known=ast.ScopedAstExactProductEqual(args.At(i),expected.At(i))
            if !known||!equal{return equal,known}
        }
        return true,true
    }
    namesLabel:=fmt.Sprintf("cannot find a name for all arguments or results required by %v",spec)
    unnamed:=false
    for _,arg:=range specArgs.Values(){
        switch x:=arg.(type){
        case *ast.PUnnamedParameter:unnamed=true
        case *ast.PExplicitGhostParameter:_,unnamed=x.Actual.(*ast.PUnnamedParameter)
        }
        if unnamed{break}
    }
    names:=sourceGhostError(spec,namesLabel,unnamed).values()
	shadow:=t.shadowingIn(s,impl,spec,fn)
	var pureBody,pureShape,bodyShape,termination []sourcebase.Message
	known:=true
    if isPure {
        // Original isPureBlock and pureWellDefIfRightShape each demand
        // nonEmptyStmts independently; the first runs to completion first.
        stmts:=body.NonEmptyStmts()
        var ret *ast.PReturn
        if stmts.Len()==1{ret,_=stmts.At(0).(*ast.PReturn)}
        if ret==nil||ret.Exps.Len()!=1{
            parts:=make([]string,stmts.Len())
            for i,stmt:=range stmts.Values(){parts[i]=stmt.String()}
            pureBody=sourceGhostError(body,"For now, the body of a pure block is expected to be a single return with a pure expression, got Vector("+strings.Join(parts,", ")+") instead",true).values()
        }else{pureBody=o.IsPureExprIn(s,ret.Exps.At(0))}
        shapeStmts:=body.NonEmptyStmts()
        var shapeReturn *ast.PReturn
        if shapeStmts.Len()==1{shapeReturn,_=shapeStmts.At(0).(*ast.PReturn)}
        if shapeReturn==nil||shapeReturn.Exps.Len()!=1{
            pureShape=sourceGhostError(body,"invalid body of a pure implementation proof: expected a single return",true).values()
        }else{
            e:=shapeReturn.Exps.At(0)
            var result property.ScopedSourcePropertyResult
            result,known=scopedClosurePureShape(e,matches,expectedString())
            if known{
                label,failed:=result.ScopedSourceReasonText(func()string{return "invalid return expression of an implementation proof"})
                pureShape=sourceGhostError(e,label,failed).values()
            }
        }
	} else {
        var result property.ScopedSourcePropertyResult
        result,known=scopedClosureImpureShape(body,matches,expectedString(),fn.Result())
        if known {
            label,failed:=result.ScopedSourceReasonText(func()string{return "invalid body of an implementation proof"})
            bodyShape=sourceGhostError(body,label,failed).values()
        }
	}
	// Even if an earlier diagnostic exists (or shape is unknown), the pinned
	// Seq eagerly evaluates termination. Only the nested data is conditional.
	if fn.Spec().TerminationMeasures.Len()!=0 {
        call:=t.call.ApplyIn(s,p)
        label:=fmt.Sprintf("spec %v has termination measures, so also %v(used inside the proof) must",spec,call.Base)
        measures:=t.callMeasuresIn(s,t.call.ApplyIn(s,p))
        termination=sourceGhostError(p,label,len(measures)==0).values()
	}
	if !known { return scopedClosureProofOutcome{} }
	return scopedClosureProofOutcome{scopedFirstClosureProofDiagnostics(names,shadow,pureBody,pureShape,bodyShape,termination),true}
}

func (t *scopedClosureImplProofRule) specTargetIn(s *sourcebase.AttributeScope, spec *ast.PClosureSpecInstance) st.ClosureSpecTarget {
	p,_:=t.o.ambiguity.ResolveIn(s,spec.Func)
	switch x:=p.(type) {
	case *ap.Closure: return x.Symb
	case *ap.ClosureSpec: return x.Symb
	default: util.Violation(fmt.Sprintf("expected a closure spec or closure, but got %v",spec.Func));return nil
	}
}

func scopedClosureParamName(p ast.PParameter) ast.SourceAstOption[string] {
    switch x:=p.(type){
    case *ast.PNamedParameter:return ast.NewSourceAstSome(x.Id.Name)
    case *ast.PExplicitGhostParameter:
        if n,ok:=x.Actual.(*ast.PNamedParameter);ok{return ast.NewSourceAstSome(n.Id.Name)}
    }
    return ast.NewSourceAstNone[string]()
}

// Actual flatMap callback and Option iteration. The result is a private
// projection consumed immediately by the source constructor map or mkString.
func scopedClosureParamNames(params ast.SourceParameterVector) []string {
    var out []string
    for _,p:=range params.Values(){name:=scopedClosureParamName(p);if !name.IsEmpty(){out=append(out,name.Get())}}
    return out
}

func (t *scopedClosureImplProofRule) shadowingIn(s *sourcebase.AttributeScope, impl *ast.PClosureImplements,spec *ast.PClosureSpecInstance,fn st.ClosureSpecTarget) []sourcebase.Message {
    // Original concat completes, then independent strict map, filter, map.
    args:=sourceClosureSpecTargetArgs(fn)
    params:=args.ScopedSourceConcat(fn.Result().Outs)
    options:=make([]ast.SourceAstOption[string],0,params.Len())
    for _,param:=range params.Values(){options=append(options,scopedClosureParamName(param))}
    defined:=make([]ast.SourceAstOption[string],0,len(options))
    for _,name:=range options{if !name.IsEmpty(){defined=append(defined,name)}}
    names:=make([]string,len(defined))
    for i,name:=range defined{names[i]=name.Get()}
    contains:=func(name string)bool{for _,candidate:=range names{if candidate==name{return true}};return false}
    var find func(ast.PNode)ast.SourceAstOption[ast.PIdnNode]
    find=func(n ast.PNode)ast.SourceAstOption[ast.PIdnNode]{
        if i,ok:=n.(ast.PIdnNode);ok{
            // Actual Some(id).filter; non-use classes still construct Some
            // before applying the source predicate.
            some:=ast.NewSourceAstSome[ast.PIdnNode](i)
            switch i.(type){
            case *ast.PIdnUse,*ast.PIdnUnk:
                outside,ok:=t.o.scopedProofLookupAtIn(s,i,impl)
                if ok {
                    inside,found:=t.o.scopedProofLookupAtIn(s,i,i)
                    if found&&inside==outside&&contains(i.GetName()){return some}
                }
            }
            return ast.NewSourceAstNone[ast.PIdnNode]()
        }
        for _,child:=range t.o.children.child.Apply(n){
            found:=find(child)
            if !found.IsEmpty(){
                // iterator.find returns Some(found), then flatten.
                return ast.NewSourceAstSome(found).Get()
            }
        }
        return ast.NewSourceAstNone[ast.PIdnNode]()
    }
    shadowed:=find(impl.Closure)
    var idText string
    if !shadowed.IsEmpty(){idText=fmt.Sprintf("%v",shadowed.Get())}
    label:=fmt.Sprintf("identifier %s in %v is shadowed by an argument or result with the same name in %v",idText,impl.Closure,spec.Func)
    return sourceGhostError(impl,label,!shadowed.IsEmpty()).values()
}

func scopedClosurePureShape(e ast.PExpression, matches func(*ast.PInvoke) (bool,bool), expected string) (property.ScopedSourcePropertyResult,bool) {
	for {
		switch x:=e.(type) {
		case *ast.PInvoke:
			equal,known:=matches(x)
			if !known { return property.ScopedSourcePropertyResult{},false }
            return property.ScopedSourceFailedProp(func()string{return "The call must be "+expected},!equal),true
		case *ast.PAsserting: e=x.Op
		case *ast.PUnfolding: e=x.Op
		default: return property.ScopedSourceFailedProp(func()string{return "only unfolding/asserting expressions and the call "+expected+" are allowed"},true),true
		}
	}
}

func scopedClosureImpureShape(body *ast.PBlock,matches func(*ast.PInvoke)(bool,bool),expected string,result *ast.PResult)(property.ScopedSourcePropertyResult,bool){
    names:=scopedClosureParamNames(result.Outs)
    operands:=make([]ast.PExpression,0,len(names))
    for _,name:=range names{operands=append(operands,ast.NewPNamedOperand(ast.Init(&ast.PIdnUse{Name:name})))}
    expectedResults:=ast.NewSourceMeasureTupleVectorFromMapped(operands)
    success:=property.ScopedSourceSuccessProp
    failed:=func(reason func()string)property.ScopedSourcePropertyResult{return property.ScopedSourceFailedProp(reason,true)}
    fixed:=func(reason string)property.ScopedSourcePropertyResult{return failed(func()string{return reason})}
    unknown:=func()(property.ScopedSourcePropertyResult,bool){return property.ScopedSourcePropertyResult{},false}

    // Source isExpectedAssignment: actual RHS pattern first, expected call
    // test next, then expectedResults == left; no pre-read of the left.
    expectedAssignment:=func(ass *ast.PAssignment)(bool,bool){
        if ass.Right.Len()!=1{return false,true}
        call,ok:=ass.Right.At(0).(*ast.PInvoke)
        if !ok{return false,true}
        equal,known:=matches(call)
        if !known||!equal{return equal,known}
        left:=ass.Left
        if expectedResults.Len()!=left.Len(){return false,true}
        for i:=0;i<left.Len();i++{
            equal,known=ast.ScopedAstExactProductEqual(expectedResults.At(i),left.At(i))
            if !known||!equal{return equal,known}
        }
        return true,true
    }
    singleCall:=func(exps ast.SourceMeasureTupleVector)(bool,bool){
        if exps.Len()!=1{return false,true}
        call,ok:=exps.At(0).(*ast.PInvoke)
        if !ok{return false,true}
        return matches(call)
    }
    expectedReturn:=func(ret *ast.PReturn)(bool,bool){
        exps:=ret.Exps
        if result.Outs.Len()==0{return exps.Len()==0,true}
        if result.Outs.Len()!=expectedResults.Len(){
            if exps.Len()==0{return true,true}
            return singleCall(exps)
        }
        if exps.Len()==0{return true,true}
        if exps.Len()==expectedResults.Len(){
            equal:=true
            for i:=0;i<exps.Len();i++{
                same,known:=ast.ScopedAstExactProductEqual(exps.At(i),expectedResults.At(i))
                if !known{return false,false}
                if !same{equal=false;break}
            }
            if equal{return true,true}
        }
        return singleCall(exps)
    }
    var returns rt.Lazy[[]string]
    expectedReturns:=func()[]string{return returns.Get(func()[]string{
        if result.Outs.Len()==0{return []string{"return"}}
        if result.Outs.Len()!=expectedResults.Len(){return []string{"return","return "+expected}}
        return []string{"return",ast.Init(&ast.PReturn{Exps:expectedResults}).String(),"return "+expected}
    })}
    var callStatement rt.Lazy[string]
    expectedStatement:=func()string{return callStatement.Get(func()string{
        if result.Outs.Len()==0{return expected}
        if expectedResults.Len()!=result.Outs.Len(){return "return "+expected}
        labels:=make([]string,expectedResults.Len())
        for i:=0;i<expectedResults.Len();i++{labels[i]=expectedResults.At(i).String()}
        return strings.Join(labels,",")+" = "+expected
    })}
    var finalStatement rt.Lazy[ast.PStatement]
    last:=func()ast.PStatement{return finalStatement.Get(func()ast.PStatement{
        var stmt ast.PStatement=body
        for {
            var stmts ast.SourceStatementVector
            switch x:=stmt.(type){
            case *ast.PSeq:stmts=x.NonEmptyStmts()
            case *ast.PBlock:stmts=x.NonEmptyStmts()
            default:return stmt
            }
            if stmts.Len()==0{panic(scopedReceiverCollectionUnavailable{stage:"closure proof last statement Vector.last"})}
            stmt=stmts.At(stmts.Len()-1)
        }
    })}
    var count int32
    var validStatements func(ast.SourceStatementVector)(property.ScopedSourcePropertyResult,bool)
    validStatements=func(stmts ast.SourceStatementVector)(property.ScopedSourcePropertyResult,bool){
        // Exact strict map first; each nested block returns its own bigAnd.
        mapped:=make([]property.ScopedSourcePropertyResult,0,stmts.Len())
        check:=func(stmt ast.PStatement)(property.ScopedSourcePropertyResult,bool){
            switch x:=stmt.(type){
            case *ast.PUnfold,*ast.PFold,*ast.PAssert,*ast.PRefute,*ast.PEmptyStmt:return success(),true
            case *ast.PAssume,*ast.PInhale,*ast.PExhale:return fixed("Assume, inhale, and exhale are forbidden in implementation proofs"),true
            case *ast.PBlock:return validStatements(x.NonEmptyStmts())
            case *ast.PSeq:return validStatements(x.NonEmptyStmts())
            case *ast.PAssignment:
                equal,known:=expectedAssignment(x)
                if !known{return unknown()}
                if equal{count++;return success(),true}
                if result.Outs.Len()==0||expectedResults.Len()!=result.Outs.Len(){
                    var reason string
                    if result.Outs.Len()==0{reason="Here, there are no out-parameters."}else{reason="Here, not all out-parameters have a name, so they cannot be assigned to."}
                    return fixed("An assignment must assign to all out-parameters. "+reason),true
                }
                return failed(func()string{return "The only allowed assignment is "+expectedStatement()}),true
            case *ast.PExpressionStmt:
                call,ok:=x.Exp.(*ast.PInvoke)
                if !ok{return fixed("Only fold, unfold, assert, and one call to the implementation are allowed"),true}
                if result.Outs.Len()!=0{return failed(func()string{return fmt.Sprintf("The call '%v' is missing the out-parameters",call)}),true}
                equal,known:=matches(call);if !known{return unknown()}
                if !equal{return fixed("The only allowed call is "+expected),true}
                count++;return success(),true
            case *ast.PReturn:
                // Source lastStatement != ret compares the actual last
                // Stmt to this Return, not just their expression vectors.
                equal,known:=ast.ScopedAstExactProductEqual(last(),x)
                if !known{return unknown()}
                if !equal{return fixed("A return must be the last statement"),true}
                valid,known:=expectedReturn(x);if !known{return unknown()}
                if valid{
                    // Independent original second predicate, even when
                    // isExpectedReturn already performed the call test.
                    isCall,known:=singleCall(x.Exps);if !known{return unknown()}
                    if isCall{count++}
                    return success(),true
                }
                return failed(func()string{return "A return must be one of "+strings.Join(expectedReturns(),", ")}),true
            default:return fixed("Only fold, unfold, assert, and one call to the implementation are allowed"),true
            }
        }
        for _,stmt:=range stmts.Values(){value,known:=check(stmt);if !known{return unknown()};mapped=append(mapped,value)}
        folded:=success()
        for _,value:=range mapped{folded=folded.And(value)}
        return folded,true
    }
    bodyShape,known:=validStatements(body.NonEmptyStmts());if !known{return unknown()}
    var countShape property.ScopedSourcePropertyResult
    if count!=1{countShape=failed(func()string{return "There must be exactly one call to the implementation (with results and arguments in the right order '"+expectedStatement()+"')"})}else{countShape=success()}
    return bodyShape.And(countShape),true
}


func (t *scopedClosureImplProofRule) callMeasuresIn(s *sourcebase.AttributeScope, call *ast.PInvoke) []ast.PTerminationMeasure {
	method:=func(m st.Method) []ast.PTerminationMeasure {
		switch x:=m.(type) {
		case *st.MethodSpec: return x.Spec.Spec.TerminationMeasures.Values()
		case *st.MethodImpl: return x.Decl.Spec.TerminationMeasures.Values()
		default: panic("this case should be unreachable")
		}
	}
	p,_:=t.o.ambiguity.ResolveIn(s,call)
	switch x:=p.(type) {
	case *ap.FunctionCall:
		switch fn:=x.Callee.(type) {
		case *ap.Function: return fn.Symb.Decl.Spec.TerminationMeasures.Values()
		case *ap.Closure: return fn.Symb.Spec().TerminationMeasures.Values()
		case *ap.ReceivedMethod: return method(fn.Symb)
		case *ap.ImplicitlyReceivedInterfaceMethod: return method(fn.Symb)
		case *ap.MethodExpr: return method(fn.Symb)
		}
	case *ap.ClosureCall: return t.specTargetIn(s,x.Spec).Spec().TerminationMeasures.Values()
	}
	panic("this case should be unreachable")
}
