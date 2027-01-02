// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expression.scala129–164 actual MagicWand fixed-state expression collect.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
func sourceWandContains(root Node,target *LocalVar,active map[Node]bool)(bool,bool){
 if active[root]||!sourceParsedProductAdmitted(root){return false,false}
 active[root]=true;defer delete(active,root)
 same,known:=sourceParsedNodeEqual(target,root);if !known||same{return same,known}
 children,known:=sourceParsedMethodLabelChildren(root);if !known{return false,false}
 result:=false;valid:=true
 sourcewriterlist.Forall(children,func(n Node)bool{
    yes,known:=sourceWandContains(n,target,active)
    if !known{valid=false;return false};if yes{result=true;return false};return true
 })
 return result,valid
}
func sourceWandEvalGuard(e Exp,p *Program,bound scalachamp.Set[*LocalVar])(bool,bool){
 dependent,known:=sourceParsedDependsOnCurrentHeap(e,p,true);if !known{return false,false}
 if dependent{return false,true}
 found:=false;valid:=true
 bound.Each(func(v *LocalVar)bool{
    yes,known:=sourceWandContains(e,v,make(map[Node]bool))
    if !known{valid=false;return false};if yes{found=true;return false};return true
 })
 return !found,valid
}
func sourceWandEvaluateVariables(w *MagicWand,p *Program)(sourcewritervec.SourceWriterEffectVector[Exp],bool){
 var no sourcewritervec.SourceWriterEffectVector[Exp]
 if !sourceParsedProductAdmitted(w){return no,false}
 // Original independent var Vector.empty before the final Set.empty and go.
 collected:=sourcewritervec.EmptySourceVector[Exp]()
 law,known:=NewScopedSourceTriggerLocalVars();if !known{return no,false}
 bound,known:=scalachamp.Empty(law.ops,scalachamp.SetFactory);if !known{return no,false}
 active:=make(map[Node]bool)
 var visit func(Node,scalachamp.Set[*LocalVar])bool
 visit=func(n Node,bound scalachamp.Set[*LocalVar])bool{
    if active[n]||!sourceParsedProductAdmitted(n){return false}
    active[n]=true;defer delete(active,n)
    switch x:=n.(type){
    case *Let:
        // Original selected Let applies once after the stable type probe:
        // go(e,bound) first, then body and independently fresh Set(v.localVar).
        v,e,body:=x.Variable(),x.Exp(),x.Body()
        if !visit(e,bound){return false}
        if v==nil||v.Self()!=v{return false}
        local:=v.LocalVar()
        builder,known:=scalachamp.NewBuilder(law.ops,scalachamp.SetFactory);if !known||!builder.Add(local){return false}
        next,_,known:=scalachamp.Concat(bound,builder.Result());if !known{return false}
        return visit(body,next)
    case *Forall,*Exists:
        q:=n.(QuantifiedExp)
        fields,known:=sourceLibraryQuantifierFields(q);if !known{return false}
        locals,known:=sourceLibrarySeqMap(fields.vars,func(v *LocalVarDecl)(*LocalVar,bool){
            if v==nil||v.Self()!=v{return nil,false};return v.LocalVar(),true
        });if !known{return false}
        next,known:=scalachamp.ConcatOrderedIterable(bound,locals.values());if !known{return false}
        // Actual lazy quant.children contains the two Seq slots and
        // one Exp. collect Exp constructs the fresh result before foreach.
        child,known:=sourceLibraryQuantifierReadChildren(q);if !known{return false}
        exps:=sourcewriterlist.Literal(child.body)
        return sourcewriterlist.Forall(exps,func(e Exp)bool{return visit(e,next)})
    case Exp:
        // Original partial-function isDefinedAt then actual apply guard
        // both evaluate the dependency/bound checks on matched Exp.
        matched,known:=sourceWandEvalGuard(x,p,bound);if !known{return false}
        if matched{
            again,known:=sourceWandEvalGuard(x,p,bound);if !known||!again{return false}
            var ok bool
            collected,ok=sourcewritervec.AppendOne(collected,x)
            return ok
        }
    }
    // Original unmatched manual visitor descends through Nodes.subnodes.
    children,known:=sourceParsedMethodLabelChildren(n);if !known{return false}
    return sourcewriterlist.Forall(children,func(child Node)bool{return visit(child,bound)})
 }
 if !visit(w,bound){return no,false}
 return collected,true
}
