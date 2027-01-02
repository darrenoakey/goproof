// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual GenericTriggerGenerator.scala191–198 source argument transform,
// Silver Strategy.scala Innermost and Ast.scala root InitProperties.
// Only the actual selected trigger expression first-list key domain.
package silver

import(
    "fmt"
    "reflect"
    "gobra-direct/viper/rt"
)

// Actual unmatched Field is a Node, not an Exp; the rule cannot
// match it. Its actual name and Type first-list children are traversed
// then the original lazy product compared again, unchanged.
func scopedSourceTriggerUnchangedField(f *Field)bool{
    if f==nil||f.Self()!=f{return false}
    children:=f.Children()
    if len(children)!=2{return false}
    name,ok:=children[0].(string);if !ok{return false}
    same,known:=SourceCauseStringEqual(name,f.Name());if !known||!same{return false}
    typ,ok:=children[1].(Type);if !ok{return false}
    same,known=SourceTypeSame(typ,f.Typ())
    if !known||!same||!sourceTriggerUnchangedTypeProduct(typ,make(map[Type]bool)){return false}
    retained:=f.Children()
    if len(retained)!=2{return false}
    oldName,ok:=retained[0].(string);if !ok{return false}
    same,known=SourceCauseStringEqual(oldName,name);if !known||!same{return false}
    oldType,ok:=retained[1].(Type);if !ok{return false}
    same,known=SourceTypeSame(oldType,typ)
    return known&&same
}
func scopedSourceTriggerRebuildSimple(e Exp,mapped []any)(Exp,bool){
    // Concrete caller selects only exact FieldAccess/Old/LabelledOld
    // products, source known changed after complete original equality.
    constructor:=RewritableObj.primaryConstructors(e)
    second:=e.GetMetadata()
    if len(second)!=3{return nil,false}
    for _,value:=range second{
        if value==nil{return nil,false}
        v:=reflect.ValueOf(value);if v.Kind()==reflect.Pointer&&v.IsNil(){return nil,false}
    }
    result,ok:=constructor(rt.Concat(mapped,second)).(Exp)
    if !ok||!scopedSourceGoCallFixedOwned(result){return nil,false}
    if _,extra:=result.(HasExtraVars);extra{return nil,false}
    return result,true
}
type scopedSourceTriggerExpRule func(Exp)(Exp,bool)
// Original argument transform guarded rule, with the same retained
// mutable state and original owner across every descendant callback.
func scopedSourceTriggerForbiddenRule(owner *DefaultTriggerGenerationT,extra **scopedSourceTriggerList[*LocalVar])scopedSourceTriggerExpRule{
    return func(e Exp)(Exp,bool){
        if owner==nil||owner!=DefaultTriggerGeneration||owner.Self()!=owner||extra==nil{return nil,false}
        if owner.IsForbiddenInTrigger(e){
            if !owner.IsForbiddenInTrigger(e){panic(rt.NewMatchError(e))}
            id:=owner.nextUniqueId.Add(1)-1
            fresh:=owner.Var(fmt.Sprintf("fresh__%d",id),owner.Exp_typ(e))
            if fresh==nil||fresh.Self()!=fresh{return nil,false}
            *extra=sourceTriggerListCons(fresh,*extra)
            return fresh,true
        }
        return e,true
    }
}
// Actual Node.replace(original,replacement) = transform { case
// `original` => replacement }. LocalVar stable-identifier equality
// is original == found, with a repeated pattern on actual apply.
// All selected non-LocalVar classes (including non-Exp Type/Field
// descendants) are disjoint from this concrete case-class original.
func scopedSourceTriggerReplaceRule(original *LocalVar,replacement Exp)scopedSourceTriggerExpRule{
    return func(e Exp)(Exp,bool){
        if !SourceLocalVarAdmitted(original){return nil,false}
        v,ok:=e.(*LocalVar)
        if !ok{return e,true}
        same,known:=SourceLocalVarEqual(original,v)
        if !known{return nil,false}
        if !same{return e,true}
        same,known=SourceLocalVarEqual(original,v)
        if !known{return nil,false}
        if !same{panic(rt.NewMatchError(v))}
        if _,known:=sourceTriggerExpressionKeyClass(replacement);!known{return nil,false}
        return replacement,true
    }
}
func scopedSourceTransformTriggerOccurrence(e Exp,active map[Exp]bool,rule scopedSourceTriggerExpRule)(Exp,bool){
    if rule==nil||active[e]{return nil,false}
    if _,known:=sourceTriggerExpressionKeyClass(e);!known{return nil,false}
    active[e]=true
    defer delete(active,e)
    // Exact original Innermost identity distinction; a changed rule
    // match skips child descent, a same occurrence descends.
    replaced,known:=rule(e)
    if !known{return nil,false}
    if replaced!=e{return replaced,true}
    recur:=func(child Exp)(Exp,bool){return scopedSourceTransformTriggerOccurrence(child,active,rule)}
    equal:=func(a,b Exp)(bool,bool){return ScopedSourceTriggerExpressionEqual(a,b)}
    switch x:=e.(type){
    case *LocalVar:
        if !sourceTriggerUnchangedLocalVarProduct(x){return nil,false}
        return e,true
    case *FuncApp:
        name,args,known:=ScopedSourceFuncAppReadChildren(x)
        if !known{return nil,false}
        mapped,known:=args.Map(recur);if !known{return nil,false}
        same,known:=ScopedSourceFuncAppChildrenEqual(x,name,mapped,equal);if !known{return nil,false}
        if same{return e,true}
        return ScopedSourceRebuildFuncApp(x,name,mapped)
    case *DomainFuncApp:
        name,args,types,known:=ScopedSourceDomainAppReadChildren(x)
        if !known{return nil,false}
        mapped,known:=args.Map(recur);if !known{return nil,false}
        mappedTypes,known:=types.MapEmpty();if !known{return nil,false}
        same,known:=ScopedSourceDomainAppChildrenEqual(x,name,mapped,mappedTypes,equal);if !known{return nil,false}
        if same{return e,true}
        return ScopedSourceRebuildDomainApp(x,name,mapped,mappedTypes)
    case *FieldAccess:
        children:=x.Children()
        if len(children)!=2{return nil,false}
        receiver,ok:=children[0].(Exp);if !ok||receiver!=x.Rcv(){return nil,false}
        result,known:=recur(receiver);if !known{return nil,false}
        field,ok:=children[1].(*Field);if !ok||field!=x.Field(){return nil,false}
        if !scopedSourceTriggerUnchangedField(field){return nil,false}
        retained:=x.Children()
        if len(retained)!=2{return nil,false}
        oldReceiver,ok:=retained[0].(Exp);if !ok{return nil,false}
        same,known:=equal(oldReceiver,result);if !known{return nil,false}
        if same{
            oldField,ok:=retained[1].(*Field);if !ok{return nil,false}
            same,known=sourceTriggerFieldKeyEqual(oldField,field);if !known{return nil,false}
        }
        if same{return e,true}
        return scopedSourceTriggerRebuildSimple(e,[]any{result,field})
    case *Old:
        children:=x.Children()
        if len(children)!=1{return nil,false}
        child,ok:=children[0].(Exp);if !ok||child!=x.Exp(){return nil,false}
        result,known:=recur(child);if !known{return nil,false}
        retained:=x.Children()
        if len(retained)!=1{return nil,false}
        old,ok:=retained[0].(Exp);if !ok{return nil,false}
        same,known:=equal(old,result);if !known{return nil,false}
        if same{return e,true}
        return scopedSourceTriggerRebuildSimple(e,[]any{result})
    case *LabelledOld:
        children:=x.Children()
        if len(children)!=2{return nil,false}
        child,ok:=children[0].(Exp);if !ok||child!=x.Exp(){return nil,false}
        result,known:=recur(child);if !known{return nil,false}
        label,ok:=children[1].(string);if !ok||label!=x.OldLabel(){return nil,false}
        retained:=x.Children()
        if len(retained)!=2{return nil,false}
        old,ok:=retained[0].(Exp);if !ok{return nil,false}
        same,known:=equal(old,result);if !known{return nil,false}
        if same{
            oldLabel,ok:=retained[1].(string);if !ok{return nil,false}
            same,known=SourceCauseStringEqual(oldLabel,label);if !known{return nil,false}
        }
        if same{return e,true}
        return scopedSourceTriggerRebuildSimple(e,[]any{result,label})
    case *SeqIndex,*SeqLength,*MapLookup,*MapContains:
        children,known:=ScopedSourceGoCallFixedCollectionReadChildren(e)
        if !known{return nil,false}
        mapped:=make([]Exp,len(children))
        for i,child:=range children{
            mapped[i],known=recur(child);if !known{return nil,false}
        }
        retained:=e.Children()
        if len(retained)!=len(mapped){return nil,false}
        same:=true
        for i,raw:=range retained{
            old,ok:=raw.(Exp);if !ok{return nil,false}
            same,known=equal(old,mapped[i]);if !known{return nil,false}
            if !same{break}
        }
        if same{return e,true}
        return ScopedSourceGoCallRebuildFixedCollection(e,mapped)
    default:return nil,false
    }
}
