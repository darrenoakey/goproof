// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// GenericTriggerGenerator.scala185–198; Ast.scala123–128;
// Strategy.scala226–238,351–361,507–559,1121–1135.
// Actual selected LocalVar argument map and source Innermost rule.
// No arbitrary expression transform or active generator dispatch.
package silver


// Actual unmatched source fixed Type first-list traversal. There is
// no Exp match on a Type node, so no forbidden-trigger callback here.
// The original immutable concrete Type child returns unchanged;
// demand original product children and repeated withChildren comparison.
func sourceTriggerUnchangedTypeProduct(t Type,active map[Type]bool)bool{
    if !sourceTriggerSubnodeOwner(t)||active[t]{return false}
    fields,known:=SourceMeasureTypeFieldsOf(t)
    if !known{return false}
    active[t]=true
    defer delete(active,t)
    children:=t.Children()
    var mapped []any
    switch fields.Tag{
    case "Int","Bool","Perm","Ref","InternalType","Wand":
        if len(children)!=0{return false}
    case "TypeVar":
        if len(children)!=1{return false}
        name,ok:=children[0].(string)
        if !ok{return false}
        same,known:=SourceCauseStringEqual(name,fields.Name)
        if !known||!same{return false}
        mapped=[]any{name}
    case "SeqType","SetType","MultisetType","MapType":
        if len(children)!=len(fields.Children){return false}
        for i,child:=range children{
            actual,ok:=child.(Type)
            if !ok{return false}
            same,known:=SourceTypeSame(actual,fields.Children[i])
            if !known||!same||!sourceTriggerUnchangedTypeProduct(actual,active){return false}
            mapped=append(mapped,actual)
        }
    default:return false
    }
    // Actual Rewritable.withChildren checks the original product again
    // in its own order; unchanged selected classes need no constructor.
    retained:=t.Children()
    if len(retained)!=len(mapped){return false}
    for i,v:=range retained{
        switch x:=v.(type){
        case string:
            y,ok:=mapped[i].(string)
            if !ok{return false}
            same,known:=SourceCauseStringEqual(x,y)
            if !known||!same{return false}
        case Type:
            y,ok:=mapped[i].(Type)
            if !ok{return false}
            same,known:=SourceTypeSame(x,y)
            if !known||!same{return false}
        default:return false
        }
    }
    return true
}

// Original actual LocalVar leaf unmatched strategy product:
func sourceTriggerUnchangedLocalVarProduct(v *LocalVar)bool{
    children:=v.Children()
    if len(children)!=2{return false}
    name,ok:=children[0].(string)
    if !ok{return false}
    same,known:=SourceCauseStringEqual(name,v.Name())
    if !known||!same{return false}
    typ,ok:=children[1].(Type)
    if !ok{return false}
    same,known=SourceTypeSame(typ,v.Typ())
    if !known||!same||!sourceTriggerUnchangedTypeProduct(typ,make(map[Type]bool)){return false}
    retained:=v.Children()
    if len(retained)!=2{return false}
    originalName,ok:=retained[0].(string)
    if !ok{return false}
    same,known=SourceCauseStringEqual(originalName,name)
    if !known||!same{return false}
    originalType,ok:=retained[1].(Type)
    if !ok{return false}
    same,known=SourceTypeSame(originalType,typ)
    return known&&same
}

// Actual source getArgs List.map(pt => transform(pt){ case e: Exp
// if isForbiddenInTrigger(e) => ... }). Closed actual source key classes in the
// original selected source domain below. Original Rule.execute
// calls isDefinedAt then apply through AddArtificialContext, so a
// matching guarded rule demands forbidden twice (not one merged PF).
// An unmatched rule demands it once, then traverses original children.
func scopedSourceProcessLocalVarTriggerArguments(p *scopedSourceTriggerApplicationPrefix)(scopedSourceProcessedTriggerArgs,bool){
    if !p.bound(){return scopedSourceProcessedTriggerArgs{},false}
    var values []Exp
    var extra *scopedSourceTriggerList[*LocalVar]
    for arg:=p.args;arg!=nil;arg=arg.tail{
        value,known:=scopedSourceProcessTriggerArgument(p.owner,arg.head,&extra)
        if !known{return scopedSourceProcessedTriggerArgs{},false}
        values=append(values,value)
    }
    return scopedSourceProcessedTriggerArgs{owner:p,values:sourceTriggerListFromBuilderValues(values),extra:extra},true
}

// One actual transform callback for either source Seq receiver class.
// The complete original root transform initializes properties only if
// the resulting root occurrence differs (not at nested matches).
func scopedSourceProcessTriggerArgument(owner *DefaultTriggerGenerationT,arg Exp,extra **scopedSourceTriggerList[*LocalVar])(Exp,bool){
    result,known:=scopedSourceTransformTriggerOccurrence(arg,make(map[Exp]bool),scopedSourceTriggerForbiddenRule(owner,extra))
    if !known{return nil,false}
    if result!=arg{result.InitProperties()}
    return result,true
}
