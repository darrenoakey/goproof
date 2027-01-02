// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual OutlinesImpl.scala69–107 with retained input/result vectors.
// The earlier selected free-variable and substitution algorithms are
// reused at their actual callback boundaries; no new semantic fallback.
package outlines
import(
    "gobra-direct/translator/util"
    "gobra-direct/util/scalasilver"
    gobrautil "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/silver"
)
type sourceOutlineLowerTuple struct{
    arguments,results sourcewritervec.SourceWriterEffectVector[*silver.LocalVar]
}
func sourceOutlineLowerArgumentsResults(input sourcewritervec.SourceWriterEffectVector[silver.Exp],bodyFree,preFree,postFree,modified scalachamp.Set[*silver.LocalVar])(*sourceOutlineLowerTuple,bool){
    first,_,known:=scalachamp.Concat(bodyFree,preFree);if !known{return nil,false}
    only,known:=postFree.Diff(modified);if !known{return nil,false}
    argumentsSet,_,known:=scalachamp.Concat(first,only);if !known{return nil,false}
    args,known:=argumentsSet.Elements();if !known{return nil,false}
    arguments,known:=sourcewritervec.BuildFrom(input,args);if !known{return nil,false}
    resultsSet,known:=modified.Intersect(bodyFree);if !known{return nil,false}
    values,known:=resultsSet.Elements();if !known{return nil,false}
    results,known:=sourcewritervec.BuildFrom(input,values);if !known{return nil,false}
    // Actual fresh tuple after both independently produced vectors.
    return &sourceOutlineLowerTuple{arguments,results},true
}
func sourceOutlineLowerRename(v sourcewritervec.SourceWriterEffectVector[*silver.LocalVar],suffix string)(sourcewritervec.SourceWriterEffectVector[*silver.LocalVar],bool){
    return sourcewritervec.Map(v,func(x *silver.LocalVar)(*silver.LocalVar,bool){
        return silver.NewLocalVar(x.Name()+suffix,x.Typ(),x.Pos(),x.Info(),x.ErrT()),true
    })
}
func sourceOutlineLowerAssignZip(a,b sourcewritervec.SourceWriterEffectVector[*silver.LocalVar])(sourcewritervec.SourceWriterEffectVector[silver.Stmt],bool){
    var no sourcewritervec.SourceWriterEffectVector[silver.Stmt]
    if !sourcewritervec.SameCanonical(a,b){return no,false}
    type pair struct{left,right *silver.LocalVar}
    values:=make([]*pair,min(a.Len(),b.Len()))
    for i:=range values{values[i]=&pair{a.At(i),b.At(i)}}
    zipped,known:=sourcewritervec.BuildFrom(a,values);if !known{return no,false}
    return sourcewritervec.Map(zipped,func(p *pair)(silver.Stmt,bool){
        l,r:=p.left,p.right
        return silver.NewLocalVarAssign(l,r,l.Pos(),l.Info(),l.ErrT()),true
    })
}
func sourceOutlineLowerDecls(v sourcewritervec.SourceWriterEffectVector[*silver.LocalVar])(sourcewritervec.SourceWriterEffectVector[*silver.LocalVarDecl],bool){
    return sourcewritervec.Map(v,func(x *silver.LocalVar)(*silver.LocalVarDecl,bool){return util.ToVarDecl(x),true})
}
func(o *OutlinesImpl)ScopedSourceOutlineLower(name string,pres,posts sourcewritervec.SourceWriterEffectVector[silver.Exp],annotations sourcewritervec.SourceWriterEffectVector[*gobrautil.BackendAnnotation],body silver.Stmt,trusted bool,pos silver.Position,info silver.Info,errT silver.ErrorTrafo)(silver.Stmt,bool){
    if o==nil||!sourcewritervec.SameCanonical(pres,posts)||!sourcewritervec.SameCanonical(pres,annotations){return nil,false}
    domain,bodyFree,known:=o.ScopedSourceBodyFree(body);if !known{return nil,false}
    preFree,known:=domain.FreeFromExpressionVector(pres);if !known{return nil,false}
    postFree,known:=domain.FreeFromExpressionVector(posts);if !known{return nil,false}
    modified,known:=o.ScopedSourceModified(domain,body);if !known{return nil,false}
    pair,known:=sourceOutlineLowerArgumentsResults(pres,bodyFree,preFree,postFree,modified);if !known{return nil,false}
    arguments,results:=pair.arguments,pair.results
    formals,known:=sourceOutlineLowerRename(arguments,"$in");if !known{return nil,false}
    returns,known:=sourceOutlineLowerRename(results,"$out");if !known{return nil,false}
    var actualBody sourceoption.Option[*silver.Seqn]
    if trusted{actualBody=sourceoption.None[*silver.Seqn]()}else{
        prelude,known:=sourceOutlineLowerAssignZip(arguments,formals);if !known{return nil,false}
        ending,known:=sourceOutlineLowerAssignZip(returns,results);if !known{return nil,false}
        tb,known:=scalasilver.SourceOutlineTransformBody(body);if !known{return nil,false}
        // Actual tb +: ending, then prelude ++ that Vector.
        values:=make([]silver.Stmt,ending.Len()+1)
        values[0]=tb;for i:=1;i<len(values);i++{values[i]=ending.At(i-1)}
        suffix,known:=sourcewritervec.BuildFrom(ending,values);if !known{return nil,false}
        stmts,known:=sourcewritervec.Concat(prelude,suffix);if !known{return nil,false}
        decls,known:=sourceOutlineLowerDecls(arguments);if !known{return nil,false}
        seq,known:=silver.ScopedSourceNewOutlineGeneratedLower(stmts,decls,body.Pos(),body.Info(),body.ErrT());if !known{return nil,false}
        some,known:=silver.ScopedSourceMakeOutlineBodySome(seq);if !known{return nil,false}
        actualBody,known=some.LowerSourceOption();if !known{return nil,false}
    }
    // Original subst callbacks consume existing retained argument/
    // formal vectors through the selected compatibility views. The
    // enclosing actual pres/posts Vector.map is independently retained.
    actualPres,known:=sourcewritervec.Map(pres,func(e silver.Exp)(silver.Exp,bool){
        return domain.InstantiateContractRoot(e,arguments.Values(),formals.Values())
    });if !known{return nil,false}
    actualPosts,known:=sourcewritervec.Map(posts,func(e silver.Exp)(silver.Exp,bool){
        old,known:=domain.TransformPostContract(e,arguments.Values(),formals.Values());if !known{return nil,false}
        replaced,known:=domain.InstantiateContractRoot(old,results.Values(),returns.Values());if !known{return nil,false}
        return domain.InstantiateContractRoot(replaced,arguments.Values(),formals.Values())
    });if !known{return nil,false}
    // Actual full annotation Vector attachment before formal declaration
    // maps and selected real Method constructor, including eager labels.
    annotated,known:=util.ScopedSourceAttachAnnotationVector(annotations,info);if !known{return nil,false}
    formalArgs,known:=sourceOutlineLowerDecls(formals);if !known{return nil,false}
    formalReturns,known:=sourceOutlineLowerDecls(returns);if !known{return nil,false}
    method,known:=silver.ScopedSourceNewDefaultMethod(name,silver.ScopedSourceDefaultMethodFields{
        Args:formalArgs,Returns:formalReturns,Pres:actualPres,Posts:actualPosts,Body:actualBody,
    },pos,annotated,errT);if !known{return nil,false}
    // Exact original generatedMembers ::= completed RHS before call.
    o.generatedMembers=&outlineMemberCons{head:method,tail:o.generatedMembers}
    args,known:=sourcewritervec.CovariantView[*silver.LocalVar,silver.Exp](arguments);if !known{return nil,false}
    return silver.ScopedSourceNewMethodCallVectors(name,args,results,pos,info,errT)
}
