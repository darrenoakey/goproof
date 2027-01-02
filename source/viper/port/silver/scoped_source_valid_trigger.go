// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Consistency.scala268–277, Expressions.scala378–382: actual
// selected validTrigger source rule and short-circuit exists.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceForbiddenTriggerExists(n Node,active map[Node]bool)(bool,bool){
    if !sourceParsedProductAdmitted(n)||active[n]{return false,false}
    // Original exists tests its current node before any subnodes.
    switch n.(type){
    case ForbiddenInTrigger:return true,true
    case ExtensionExp:return false,false // actual extension-specific source body held
    }
    active[n]=true;defer delete(active,n)
    children,known:=sourceParsedMethodLabelChildren(n)
    if !known{return false,false}
    found,valid:=false,true
    sourcewriterlist.Forall(children,func(child Node)bool{
        yes,k:=sourceForbiddenTriggerExists(child,active)
        if !k{valid=false;return false}
        if yes{found=true;return false}
        return true
    })
    return found,valid
}
func sourceConsistencyValidTrigger(e Exp,program *Program,active map[Exp]bool)(bool,bool){
    if !sourceParsedProductAdmitted(e)||active[e]{return false,false}
    active[e]=true;defer delete(active,e)
    switch x:=e.(type){
    case *Old:
        return sourceConsistencyValidTrigger(x.Exp(),program,active)
    case *LabelledOld:
        return sourceConsistencyValidTrigger(x.Exp(),program,active)
    case ExtensionExp:return false,false
    case *MagicWand:
        terms,known:=sourceWandEvaluateVariables(x,program);if !known{return false,false}
        // Original source Vector.forall, each argument has a separate
        // root exists visitor and negates its actual answer.
        for i:=0;i<terms.Len();i++{
            yes,k:=sourceForbiddenTriggerExists(terms.At(i),make(map[Node]bool))
            if !k||yes{return false,k}
        }
        return true,true
    case PossibleTrigger,*FieldAccess,*PredicateAccess:
        yes,known:=sourceForbiddenTriggerExists(e,make(map[Node]bool))
        return !yes,known
    default:return false,true
    }
}
