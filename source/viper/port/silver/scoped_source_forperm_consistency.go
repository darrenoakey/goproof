// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Consistency.scala285–314 actual allVariablesUsed/onlyDirectUse,
// selected source ResourceAccess and independent original nested foreach.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourceForPermFlatten(v SourceDomainSeq[SourceDomainSeq[*LocalVar]])(SourceDomainSeq[*LocalVar],bool){
    var no SourceDomainSeq[*LocalVar]
    if !v.known(){return no,false}
    if v.list.Known(){
        out,k:=sourcewriterlist.FlatMapSeq(v.list,func(w SourceDomainSeq[*LocalVar])(sourcewriterlist.List[*LocalVar],sourcewritervec.SourceWriterEffectVector[*LocalVar],bool){return w.list,w.vector,w.known()})
        return SourceDomainSeqList(out),k
    }
    var values []*LocalVar
    for i:=0;i<v.vector.Len();i++{
        item:=v.vector.At(i);if !item.known(){return no,false}
        values=append(values,item.values()...)
    }
    out,k:=sourcewritervec.BuildFrom(v.vector,values);return SourceDomainSeqVector(out),k
}
func sourceForPermVarReduce(n Node,d *LocalVarDecl,active map[Node]bool)(SourceDomainSeq[*LocalVar],bool){
    var no SourceDomainSeq[*LocalVar]
    if active[n]{return no,false}
    active[n]=true;defer delete(active,n)
    children,known:=sourceTranslatorFinalChildren(n);if !known||!children.known(){return no,false}
    next:=func(c Node)(SourceDomainSeq[*LocalVar],bool){return sourceForPermVarReduce(c,d,active)}
    var results SourceDomainSeq[SourceDomainSeq[*LocalVar]]
    if children.list.Known(){v,k:=sourcewriterlist.MapQualified(children.list,next);if !k{return no,false};results=SourceDomainSeqList(v)}else{
        v,k:=sourcewritervec.Map(children.vector,next);if !k{return no,false};results=SourceDomainSeqVector(v)
    }
    // Original deepCollect current PF after complete child map;
    // LocalVar guard invokes fresh localVar first for isDefinedAt
    // and independently again on actual apply.
    if v,ok:=n.(*LocalVar);ok{
        same,k:=SourceLocalVarEqual(v,d.LocalVar());if !k{return no,false}
        if same{
            repeated,k:=SourceLocalVarEqual(v,d.LocalVar());if !k||!repeated{return no,false}
            singleton:=sourcewriterlist.Literal(v)
            flat,k:=sourceForPermFlatten(results);if !k{return no,false}
            return sourceDomainConcat(SourceDomainSeqList(singleton),flat)
        }
    }
    return sourceForPermFlatten(results)
}
func sourceForPermDeepVars(e Exp,d *LocalVarDecl)(sourcewriterlist.List[*LocalVar],bool){
    roots:=sourcewriterlist.Literal[Node](e)
    return sourcewriterlist.FlatMapSeq(roots,func(root Node)(sourcewriterlist.List[*LocalVar],sourcewritervec.SourceWriterEffectVector[*LocalVar],bool){
        v,k:=sourceForPermVarReduce(root,d,make(map[Node]bool));return v.list,v.vector,k&&v.known()
    })
}
func sourceForPermArgsForall(args SourceDomainSeq[Exp],f func(Exp)(bool,bool))(bool,bool){
    if !args.known(){return false,false}
    valid,all:=true,true
    callback:=func(e Exp)bool{
        yes,k:=f(e);if !k{valid=false;return false};if !yes{all=false;return false};return true
    }
    if args.list.Known(){sourcewriterlist.Forall(args.list,callback)}else{
        for i:=0;i<args.vector.Len();i++{if !callback(args.vector.At(i)){break}}
    }
    return all,valid
}
func sourceForPermAllUsed(vars sourcewriterlist.List[*LocalVarDecl],args SourceDomainSeq[Exp])(bool,bool){
    valid,all:=true,true
    sourcewriterlist.Forall(vars,func(d *LocalVarDecl)bool{
        found:=false
        _,k:=sourceForPermArgsForall(args,func(arg Exp)(bool,bool){
            // Original left arg == fresh v.localVar, including
            // argument evaluation when left is a different class.
            target:=d.LocalVar()
            if v,ok:=arg.(*LocalVar);ok{
                same,known:=SourceLocalVarEqual(v,target);if !known{return false,false}
                if same{found=true;return false,true}
            }
            actual,known:=sourceForPermDeepVars(arg,d);if !known{return false,false}
            if !actual.IsEmpty(){found=true;return false,true}
            return true,true
        })
        if !k{valid=false;return false}
        if !found{all=false;return false}
        return true
    })
    return all,valid
}
func sourceForPermOnlyDirect(v *LocalVar,e Exp,active map[Exp]bool)(bool,bool){
    if !sourceParsedProductAdmitted(e)||active[e]{return false,false}
    if local,ok:=e.(*LocalVar);ok{
        same,k:=SourceLocalVarEqual(v,local);return !same,k
    }
    active[e]=true;defer delete(active,e)
    children,k:=sourceParsedExpSubExps(e);if !k{return false,false}
    return sourceForPermArgsForall(SourceDomainSeqList(children),func(child Exp)(bool,bool){return sourceForPermOnlyDirect(v,child,active)})
}
func(o *ConsistencyT)sourceCheckForPermArguments(fp *ForPerm,program *Program)bool{
    actual,known:=sourceForPermFields(fp);if !known{return false}
    var args SourceDomainSeq[Exp]
    switch resource:=actual.resource.(type){
    case *FieldAccess:args=SourceDomainSeqList(sourcewriterlist.Literal(resource.Rcv()))
    case *PredicateAccess:
        args,known=sourcePrettyPredicateArgs(resource);if !known{return false}
    case *MagicWand:
        v,k:=sourceWandEvaluateVariables(resource,program);if !k{return false};args=SourceDomainSeqVector(v)
    default:return false
    }
    all,known:=sourceForPermAllUsed(actual.vars,args);if !known{return false}
    if !all&&!sourceProgramListMatches(o.sourceMessages,o.messages){return false}
    o.RecordIfNot(fp,all,"All quantified variables need to be used in a resource")
    // Independent original fp.variables foreach after first record.
    repeated,known:=sourceForPermFields(fp);if !known{return false}
    valid:=true
    sourcewriterlist.Forall(repeated.vars,func(d *LocalVarDecl)bool{
        _,k:=sourceForPermArgsForall(args,func(arg Exp)(bool,bool){
            if _,isLocal:=arg.(*LocalVar);isLocal{return true,true}
            // Original onlyDirectUse(v.localVar,arg) each nonlocal.
            direct,k:=sourceForPermOnlyDirect(d.LocalVar(),arg,make(map[Exp]bool));if !k{return false,false}
            if !direct&&!sourceProgramListMatches(o.sourceMessages,o.messages){return false,false}
            o.RecordIfNot(arg,direct,"Quantified arguments can only be used directly")
            return true,true
        })
        if !k{valid=false;return false}
        return true
    })
    return valid
}
