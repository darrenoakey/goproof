// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned CGEdgesTerminationTransform.scala:80–144.
// Actual selected impure source body and change producer, typed table only.
package transform

import (
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/util"
    "gobra-direct/reporting"
)

// Caller has selected the exact Method nonempty-termination/original
// receiver guard. Each lookup/Option.map branch finishes before the
// next implementation is selected, unlike pure's two-phase fold.
func scopedCGEdgesImpureBody(c scopedCGEdgesChanges,table *in.LookupTable,
    m *in.Method,proxy *in.MethodProxy,implementations scalasorted.Set[in.Type],
)(scopedCGEdgesChanges,bool){
    if _,selected:=table.ScopedSourceFields();!selected{return scopedCGEdgesChanges{},false}
    if m==nil||proxy==nil{return scopedCGEdgesChanges{},false}
    src:=m.Info
    assumeFalse:=in.NewAssume(in.NewExprAssertion(in.NewBoolLit(false,src),src),src)

    values,known:=implementations.Elements()
    if !known{return scopedCGEdgesChanges{},false}
    var calls []in.Stmt
    for _,subT:=range values{
        member,found:=table.LookupMember(subT,proxy.Name)
        if !found{continue}
        implProxy,ok:=member.(*in.MethodProxy)
        if !ok||implProxy==nil{return scopedCGEdgesChanges{},false}
        if _,isInterface:=subT.(*in.InterfaceT);isInterface{
            same,known:=in.ScopedSourceInternalProxyEqual(implProxy,proxy)
            if !known||!same{
                // Source unsupported redeclaration diagnostic unavailable.
                return scopedCGEdgesChanges{},false
            }
            if m.ScopedSourceImpureMarked(){
                calls=append(calls,in.NewSourceWriterSeqn(in.NewSourceDesugarResultVectorFromMappedResult[in.Stmt](nil),src))
            }else{calls=append(calls,in.NewSeqn(nil,src))}
            continue
        }

        // Original MethodMember extraction, not BuiltInMethod. The
        // latter's source diagnostic renderer is not yet admitted.
        var recv *in.ParameterIn
        var args []*in.ParameterIn
        var pres []in.Assertion
        var terms []in.TerminationMeasure
        var implFields in.SourceImpureMemberFields
        implMarked:=false
        switch impl:=table.LookupMethod(implProxy).(type){
        case *in.Method:
            if impl==nil{return scopedCGEdgesChanges{},false}
            recv,args,pres,terms=impl.Receiver,impl.Args,impl.Pres,impl.TerminationMeasures
            implMarked=impl.ScopedSourceImpureMarked()
            if implMarked{
                var known bool
                implFields,known=impl.ScopedSourceImpureFields()
                if !known{return scopedCGEdgesChanges{},false}
            }
        case *in.PureMethod:
            if impl==nil{return scopedCGEdgesChanges{},false}
            recv,args,pres,terms=impl.Receiver,impl.Args,impl.Pres,impl.TerminationMeasures
        default:return scopedCGEdgesChanges{},false
        }
        var substs in.SourceParameterInSubstitutions
        var sourceM in.SourceImpureMemberFields
        marked:=m.ScopedSourceImpureMarked()
        if marked{
            var known bool
            sourceM,known=m.ScopedSourceImpureFields()
            if !known{return scopedCGEdgesChanges{},false}
        }
        var known bool
        if marked&&implMarked{substs,known=scopedCGEdgesParameterArgumentSource(implFields.Args,sourceM.Args)
        }else{substs,known=scopedCGEdgesParameterArgumentSubstitutions(args,m.Args)}
        if !known{return scopedCGEdgesChanges{},false}
        substs,known=scopedCGEdgesParameterReceiverSubstitution(substs,recv,in.NewTypeAssertion(m.Receiver,subT,src))
        if !known{return scopedCGEdgesChanges{},false}

        // Source two separate strict maps: finish ALL replacements
        // before constructing any Assume. Exact bounded Innermost rule;
        // unknown user-authored nested nodes propagate technical failure.
        var assumes []in.Stmt
        var sourceAssumes in.SourceDesugarResultVector[in.Stmt]
        var annotatedSrc reporting.ParserInfo
        if implMarked{
            presToAssume:=make([]in.Assertion,implFields.Pres.Len())
            for i:=range presToAssume{
                replaced,known:=in.ScopedCGReplaceAssertion(implFields.Pres.At(i),substs)
                if !known{return scopedCGEdgesChanges{},false}
                presToAssume[i]=replaced
            }
            actual:=in.NewSourceDesugarResultVectorFromMappedResult(presToAssume)
            mapped:=make([]in.Stmt,actual.Len())
            for i:=range mapped{mapped[i]=in.NewAssume(actual.At(i),src)}
            sourceAssumes=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
            assumes=sourceAssumes.Values()
            annotatedSrc=annotateWithTerminationError(sourceCGEdgesFirstInfo(implFields.Termination,src))
        }else{
            presToAssume:=make([]in.Assertion,len(pres))
            for i,pre:=range pres{
                replaced,known:=in.ScopedCGReplaceAssertion(pre,substs)
                if !known{return scopedCGEdgesChanges{},false}
                presToAssume[i]=replaced
            }
            assumes=make([]in.Stmt,len(presToAssume))
            for i,pre:=range presToAssume{assumes[i]=in.NewAssume(pre,src)}
            annotatedSrc=annotateWithTerminationError(firstInfo(terms,src))
        }

        // The condition's TypeOf/typeAsExpr is evaluated before the call
        // target map, the distinct receiver TypeAssertion and the call.
        typeOf:=in.NewTypeOf(m.Receiver,src)
        expr,known:=scopedCGEdgesTypeAsExpr(subT,src)
        if !known{return scopedCGEdgesChanges{},false}
        cond:=in.NewEqCmp(typeOf,expr,src)
        var call *in.MethodCall
        if marked{
            f:=sourceM
            // Actual m.results.map(parameterAsLocalValVar) completes
            // before independent receiver TypeAssertion construction.
            mapped:=make([]*in.LocalVar,f.Results.Len())
            for i:=range mapped{
                p:=f.Results.At(i)
                mapped[i]=parameterAsLocalValVar(p.Id,p.GetTyp(),p.Info)
            }
            targets:=in.NewSourceDesugarResultVectorFromMappedResult(mapped)
            receiver:=in.NewTypeAssertion(m.Receiver,subT,src)
            // Original m.args is covariantly used as Vector[Expr],
            // not a map or new argument Vector. The source cell is shared.
            args,known:=in.WidenSourceParameterInExprVector(f.Args);if !known{return scopedCGEdgesChanges{},false}
            call=in.NewSourceMethodCall(targets,receiver,implProxy,args,annotatedSrc)
        }else{
            targets:=parametersAsLocalVars(m.Results)
            receiver:=in.NewTypeAssertion(m.Receiver,subT,src)
            call=in.NewMethodCall(targets,receiver,implProxy,exprsOfParams(m.Args),annotatedSrc)
        }
        // Original assumesImplPres ++ Vector(call, assumeFalse, Return);
        // direct selected concatenation only from the actual mapped Vec.
        if implMarked&&marked{
            suffix:=in.NewSourceDesugarResultVectorFromMappedResult([]in.Stmt{call,assumeFalse,in.NewReturn(src)})
            combined,known:=util.SourceWriterVectorConcat(sourceAssumes.SourceEffects(),suffix.SourceEffects())
            var then *in.Seqn
            if known{
                then=in.NewSourceWriterSeqn(in.NewSourceDesugarResultVectorFromEffects(combined),src)
            }else{then=in.NewSeqn(append(assumes,suffix.Values()...),src)}
            els:=in.NewSourceWriterSeqn(in.NewSourceDesugarResultVectorFromMappedResult[in.Stmt](nil),src)
            calls=append(calls,in.NewIf(cond,then,els,src))
        }else{
            body:=make([]in.Stmt,len(assumes),len(assumes)+3)
            copy(body,assumes)
            body=append(body,call,assumeFalse,in.NewReturn(src))
            calls=append(calls,in.NewIf(cond,in.NewSeqn(body,src),in.NewSeqn(nil,src),src))
        }
    }
    // Actual completed implementations.toVector.flatMap result, then
    // separate :+ assumeFalse. Retain the source fitting Vector result
    // and actual empty declarations through Block.toMethodBody.
    optCalls:=in.NewSourceDesugarResultVectorFromMappedResult(calls)
    appended,known:=util.SourceWriterVectorAppendOne(optCalls.SourceEffects(),in.Stmt(assumeFalse))
    var newBody *in.Block
    if known{
        decls:=in.NewSourceDesugarResultVectorFromMappedResult[in.BlockDeclaration](nil)
        newBody=in.NewSourceWriterBlock(decls,in.NewSourceDesugarResultVectorFromEffects(appended),src)
    }else{
        // Wider append remains the previous unqualified projection.
        newBody=in.NewBlock(nil,append(calls,assumeFalse),src)
    }
    // Actual source Method constructor preserves the original selected
    // vectors and uses fresh Some(newBody.toMethodBody), not a new
    // projection of the original args/results/spec fields.
    if m.ScopedSourceImpureMarked(){
        receiver,name:=m.Receiver,m.Name
        fields,known:=m.ScopedSourceImpureFields()
        if !known{return scopedCGEdgesChanges{},false}
        fields.Annotations=in.NewSourceDesugarResultVectorFromMappedResult[*util.BackendAnnotation](nil)
        fields.Body=ast.NewSourceAstSome(newBody.ToMethodBody())
        newMember:=in.NewSourceImpureMethod(receiver,name,fields,src)
        return c.impure(m,newMember,proxy)
    }
    // Prior genuinely unmarked Method remains a structural projection.
    newMember:=in.NewMethod(m.Receiver,m.Name,m.Args,m.Results,m.Pres,m.Posts,m.TerminationMeasures,nil,newBody.ToMethodBody(),src)
    return c.impure(m,newMember,proxy)
}

// Actual implMethTerm.headOption.map(_.info).getOrElse(src); Some
// allocations are distinct and the fallback is not demanded on success.
func sourceCGEdgesFirstInfo(terms in.SourceDesugarResultVector[in.TerminationMeasure],src reporting.ParserInfo)reporting.ParserInfo{
    var head ast.SourceAstOption[in.TerminationMeasure]
    if terms.Len()==0{head=ast.NewSourceAstNone[in.TerminationMeasure]()}else{head=ast.NewSourceAstSome(terms.At(0))}
    var mapped ast.SourceAstOption[reporting.ParserInfo]
    if head.IsEmpty(){mapped=ast.NewSourceAstNone[reporting.ParserInfo]()}else{mapped=ast.NewSourceAstSome(head.Get().GetInfo())}
    if mapped.IsEmpty(){return src}
    return mapped.Get()
}
