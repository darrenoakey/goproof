// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expressions.scala48–95 actual selected parsed List heap dependence.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceParsedHeapDemand struct{program *Program;functions map[*Function]bool}
func(d *sourceParsedHeapDemand)top(e Exp)(bool,bool){
 if !sourceParsedProductAdmitted(e){return false,false}
 switch x:=e.(type){
 case AccessPredicate,LocationAccess,*MagicWand:return true,true
 case *FuncApp:
    if _,known:=ScopedSourceFuncAppListArgs(x);!known{return false,false}
    if _,known:=ScopedSourceProgramFieldsOf(d.program);!known{return false,false}
    f,ok:=x.Func()(d.program).(*Function);if !ok{return false,false}
    return d.couldBe(f)
 }
 return false,true
}
func(d *sourceParsedHeapDemand)couldBe(f *Function)(bool,bool){
 if d.functions[f]{return false,false}
 actual,known:=ScopedSourceLibraryFunctionFieldsOf(f);if !known{return false,false}
 d.functions[f]=true;defer delete(d.functions,f)
 answer:=false
 valid:=true
 sourcewriterlist.Forall(actual.Pres,func(e Exp)bool{
    // Original exists: stop source precondition callbacks on first true.
    yes,k:=d.exists(e,make(map[Node]bool))
    if !k{valid=false;return false}
    if yes{answer=true;return false}
    return true
 })
 return answer,valid
}
func(d *sourceParsedHeapDemand)exists(n Node,active map[Node]bool)(bool,bool){
 if !sourcePureFunctionNodeOwned(n)||active[n]{return false,false}
 active[n]=true;defer delete(active,n)
 if e,ok:=n.(Exp);ok{
    yes,known:=d.top(e);if !known||yes{return yes,known}
 }
 children,known:=sourceParsedMethodLabelChildren(n);if !known{return false,false}
 answer:=false;valid:=true
 sourcewriterlist.Forall(children,func(child Node)bool{
    yes,k:=d.exists(child,active)
    if !k{valid=false;return false}
    if yes{answer=true;return false}
    return true
 })
 return answer,valid
}
func sourceParsedDependsOnCurrentHeap(e Exp,p *Program,treatMagic bool)(bool,bool){
 d:=sourceParsedHeapDemand{p,make(map[*Function]bool)}
 depends:=false
 active:=make(map[Exp]bool)
 var goRoot func(Exp,bool)bool
 goRoot=func(root Exp,current bool)bool{
    if !sourceParsedProductAdmitted(root)||active[root]{return false}
    active[root]=true;defer delete(active,root)
    if labelled,ok:=root.(*LabelledOld);ok{
        same,known:=SourceCauseStringEqual(labelled.OldLabel(),LabelledOldObj.LhsOldLabel());if !known{return false}
        if same{
            // Original matching LabelledOld lhs branch only.
            if treatMagic{return goRoot(labelled.Exp(),true)}
            return true
        }
    }
    if old,ok:=root.(OldExp);ok{
        if treatMagic{return goRoot(old.Exp(),false)}
        return true
    }
    if current{
        top,known:=d.top(root);if !known{return false}
        if top{depends=true;return true}
    }
    // The original foreach demands complete subExps once; even if
    // depends becomes true all remaining callbacks perform no recursion.
    sub,known:=sourceParsedExpSubExps(root);if !known{return false}
    valid:=true
    sub.Each(func(e Exp){if valid&&!depends{valid=goRoot(e,current)}})
    return valid
 }
 if !goRoot(e,true){return false,false}
 return depends,true
}
