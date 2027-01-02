// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ImpureAssumeRewriter.scala119–148 actual context frames and helper calls.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/rt"
)
type sourceAssumeFrameCondition struct{condition Exp;args SourceDomainSeq[Exp];lazyArgs *sourceDummyTaken}
type sourceAssumeFrame struct{condition *sourceAssumeFrameCondition;permission Exp}
type sourceAssumeReplacePair struct{key,value Exp}
func sourceAssumeZipArgs(left,right SourceDomainSeq[Exp])(SourceDomainSeq[*sourceAssumeReplacePair],bool){
 var no SourceDomainSeq[*sourceAssumeReplacePair]
 if !left.known()||!right.known(){return no,false}
 // Actual zip receiver determines fresh result family. Independently
 // advance two original iterators rather than rebuilding a temporary Set.
 if left.list.Known(){
    if right.list.Known(){return SourceDomainSeqList(sourcewriterlist.ZipWith(left.list,right.list,func(a,b Exp)*sourceAssumeReplacePair{return &sourceAssumeReplacePair{a,b}})),true}
    // Original strict List zip Vector: fresh pair, then immediate
    // private List builder append for each actual shorter occurrence.
    result,known:=sourcewriterlist.ZipWithVector(left.list,right.vector,func(a,b Exp)*sourceAssumeReplacePair{return &sourceAssumeReplacePair{a,b}})
    return SourceDomainSeqList(result),known
 }
 var values []*sourceAssumeReplacePair
 if right.list.Known(){
    tail:=right.list
    for j:=0;j<left.vector.Len()&&!tail.IsEmpty();j++{
        values=append(values,&sourceAssumeReplacePair{left.vector.At(j),sourcewriterlist.Head(tail)})
        tail=sourcewriterlist.DropOne(tail)
    }
 }else{
    n:=left.vector.Len();if right.vector.Len()<n{n=right.vector.Len()}
    for j:=0;j<n;j++{values=append(values,&sourceAssumeReplacePair{left.vector.At(j),right.vector.At(j)})}
 }
 out,known:=sourcewritervec.BuildFrom(left.vector,values);return SourceDomainSeqVector(out),known
}
func sourceAssumeReplacementMap(pairs SourceDomainSeq[*sourceAssumeReplacePair])(scalachamp.Map[Exp,Exp],bool){
 var no scalachamp.Map[Exp,Exp]
 keys,known:=scalachamp.NewOps(
    func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)},
    func(a,b Exp)(bool,bool){return sourceParsedNodeEqual(a,b)},
    func(a,b Exp)(bool,bool){if !sourceParsedProductAdmitted(a)||!sourceParsedProductAdmitted(b){return false,false};return a==b,true},
 )
 if !known{return no,false}
 ops,known:=scalachamp.NewMapOps(keys,func(a,b Exp)(bool,bool){if !sourcePureFunctionNodeOwned(a)||!sourcePureFunctionNodeOwned(b){return false,false};return a==b,true})
 if !known{return no,false}
 builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !known{return no,false}
 if !sourceLibrarySeqForall(pairs,func(v *sourceAssumeReplacePair)bool{return v!=nil&&builder.Add(v.key,v.value)}){return no,false}
 return builder.Result(),true
}
func sourceAssumeReplaceExpr(e Exp,m scalachamp.Map[Exp,Exp])(Exp,bool){
 if m.Len()==0{return e,true}
 rule:=sourcePermissionTransformRule{
    defined:func(n Node)(bool,bool){e,ok:=n.(Exp);if !ok{return false,true};return m.Contains(e)},
    apply:func(n Node)(Node,bool){
        e,ok:=n.(Exp);if !ok{return nil,false}
        found,known:=m.Contains(e);if !known||!found{return nil,false}
        value,present,known:=m.Get(e);return value,present&&known
    },
 }
 result,known:=sourcePermissionRootTransform(e,rule,false);if !known{return nil,false}
 out,ok:=result.(Exp);return out,ok
}
func(o *ImpureAssumeRewriterT)sourceGeneratePermUsingFunc(state *sourceImpureAssumeState,context sourcewriterlist.List[*sourceAssumeFrame],rcv SourceDomainSeq[Exp],perm Exp,permLoc *CurrentPerm,cond sourceoption.Option[Exp],simplify func(Exp)(Exp,bool))(Exp,bool){
 if o==nil||state==nil||state.owner!=o||!context.Known()||!rcv.known()||!cond.Known()||simplify==nil{return nil,false}
 // Original assertion context.forall each stored args length before
 // independently demanded rcv.length. Technical unknown differs.
 valid:=true
 arity:=sourcewriterlist.Forall(context,func(frame *sourceAssumeFrame)bool{
    if frame==nil||frame.condition==nil{valid=false;return false}
    l,known:=sourceAssumeFrameArgsLength(frame.condition);if !known{valid=false;return false}
    r,known:=sourceInverseSeqLength(rcv);if !known{valid=false;return false}
    return l==r
 })
 if !valid{return nil,false}
 rt.Assert(arity,func()string{return "assertion failed"})
 // Original two complete independent maps: replace then simplify.
 replaced,known:=sourcewriterlist.MapQualified(context,func(frame *sourceAssumeFrame)(Exp,bool){
    m,known:=sourceAssumeFrameReplacementMap(frame.condition,rcv);if !known{return nil,false}
    return sourceAssumeReplaceExpr(frame.condition.condition,m)
 })
 if !known{return nil,false}
 conds,known:=sourcewriterlist.MapQualified(replaced,simplify);if !known{return nil,false}
 if context.IsEmpty(){
    rt.Assert(conds.IsEmpty(),func()string{return "assertion failed"})
    rt.Assert(cond.IsEmpty(),func()string{return "assertion failed"})
    return NewPermGeCmp(permLoc,perm,NoPosition,NoInfo,NoTrafos),true
 }
 perms:=sourcewriterlist.Map(context,func(frame *sourceAssumeFrame)Exp{return frame.permission})
 perms=sourcewriterlist.AppendOne(perms,perm)
 if !state.funcs.Known()||!state.axioms.Known(){return nil,false}
 if state.funcs.Len()<=context.Len()-1{
    generated,known:=o.sourceAssumeGenerateFunc(int32(state.funcs.Len())+1);if !known{return nil,false}
    state.funcs=sourcewriterlist.AppendOne(state.funcs,generated.function)
    state.axioms=sourcewriterlist.AppendOne(state.axioms,generated.axiom)
 }
 fun,known:=sourceInverseSeqIndex(SourceDomainSeqList(state.funcs),context.Len()-1);if !known{return nil,false}
 args:=sourcewriterlist.Concat(conds,perms)
 types:=ScopedSourceEmptyDomainMapN()
 app,known:=ScopedSourceDomainAppMapNApply(fun,SourceDomainSeqList(args),types,NoPosition,NoInfo,NoTrafos);if !known{return nil,false}
 return NewPermGeCmp(permLoc,app,NoPosition,NoInfo,NoTrafos),true
}
