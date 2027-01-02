// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Expression.scala608–614,677–681 original quantifier check regions;
// Consistency.scala147–154 and Type.scala22–38 actual selected demands.
package silver

import (
    "fmt"
    "gobra-direct/viper/rt"
)
func sourceQuantifiedCheckPure(exp Exp)(*scopedSourceTriggerList[*ConsistencyError],bool){
    pure,known:=sourceQuantifiedPure(exp)
    if !known{return nil,false}
    if pure{return nil,true}
    message:=fmt.Sprintf("%s is non pure and appears where only pure expressions are allowed.",rt.Str(exp))
    return sourceTriggerListCons(NewConsistencyError(message,exp.Pos()),nil),true
}
func sourceQuantifiedBoolSubtype(exp Exp)(bool,bool){
    if !sourceTriggerPrefixBodyOwner(exp){return false,false}
    typ:=exp.Typ()
    // Actual Type.isSubtype(Bool) finite selected source pattern:
    // DomainType pair cannot match its Bool second member; Wand/Bool
    // succeeds; otherwise source Type case-product equality.
    same,known:=SourceTypeEqual(typ,Wand)
    if !known||same{return same,known}
    return SourceTypeEqual(typ,Bool)
}
func sourceQuantifiedBoolCheck(exp Exp,kind string)(*scopedSourceTriggerList[*ConsistencyError],bool){
    valid,known:=sourceQuantifiedBoolSubtype(exp)
    if !known{return nil,false}
    if valid{return nil,true}
    // Actual repeated Typ getter and independent Pos only on failure.
    message:=fmt.Sprintf("Body of %s quantifier must be of Bool type, but found %s",kind,rt.Str(exp.Typ()))
    return sourceTriggerListCons(NewConsistencyError(message,exp.Pos()),nil),true
}
func sourceFullQuantifierCheckResult(q QuantifiedExp)(*scopedSourceTriggerList[*ConsistencyError],bool){
    var fields scopedSourceQuantifierTriggerCheckFields
    var library *scopedSourceLibraryQuantifierOwner
    var known bool
    if ScopedSourceLibraryQuantifierMarked(q){library,known=sourceLibraryQuantifierFields(q)}else{fields,known=scopedSourceLowerQuantifierFields(q)}
    if !known{return nil,false}
    var result *scopedSourceTriggerList[*ConsistencyError]
    kind:="universal"
    if x,exists:=q.(*Exists);exists{
        kind="existential"
        // Original existential checkPure(exp) before the subtype clause.
        result,known=sourceQuantifiedCheckPure(x.Exp())
        if !known{return nil,false}
    }
    typErrors,known:=sourceQuantifiedBoolCheck(q.Exp(),kind)
    if !known{return nil,false}
    result=sourceTriggerListConcat(result,typErrors)
    var varErrors *scopedSourceTriggerList[*ConsistencyError]
    var empty bool
    if library!=nil{empty=library.vars.IsEmpty()}else{empty=fields.variables.lower.Len()==0}
    if empty{
        varErrors=sourceTriggerListCons(NewConsistencyError("Quantifier must have at least one quantified variable.",q.Pos()),nil)
    }
    result=sourceTriggerListConcat(result,varErrors)
    var triggerErrors *scopedSourceTriggerList[*ConsistencyError]
    if library!=nil{triggerErrors,known=sourceLibraryQuantifierTriggerCheck(q)}else{triggerErrors,known=scopedSourceCheckAllVarsMentionedInTriggers(q)}
    if !known{return nil,false}
    result=sourceTriggerListConcat(result,triggerErrors)
    if x,forall:=q.(*Forall);forall{
        nested,known:=sourceNestedQuantifierCheck(x)
        if !known{return nil,false}
        result=sourceTriggerListConcat(result,nested)
        shape,known:=sourcePermissionShapeCheck(x)
        if !known{return nil,false}
        result=sourceTriggerListConcat(result,shape)
    }
    return result,true
}
func sourceFullQuantifierCheck(q QuantifiedExp)(*scopedSourceTriggerList[*ConsistencyError],bool){
    if ScopedSourceLibraryQuantifierMarked(q){if _,known:=sourceLibraryQuantifierFields(q);!known{return nil,false}}else if _,known:=scopedSourceLowerQuantifierFields(q);!known{return nil,false}
    var b *quantifiedExpBase
    var cell *rt.Lazy[[]*ConsistencyError]
    switch x:=q.(type){
    case *Forall:b=&x.quantifiedExpBase;cell=&x.check
    case *Exists:b=&x.quantifiedExpBase;cell=&x.check
    default:return nil,false
    }
    _,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
        result,known:=sourceFullQuantifierCheckResult(q)
        if !known{return nil,false}
        b.sourceFullQuantifierCheck=result
        b.sourceFullQuantifierCheckKnown=true
        return sourceTriggerListValues(result),true
    },func(native []*ConsistencyError)bool{
        if !b.sourceFullQuantifierCheckKnown{return false}
        values:=sourceTriggerListValues(b.sourceFullQuantifierCheck)
        if len(native)!=len(values){return false}
        for i,v:=range values{if native[i]!=v{return false}}
        return true
    })
    if !known{return nil,false}
    return b.sourceFullQuantifierCheck,true
}
