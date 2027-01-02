// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// Expressions.scala204–217, Visitor.scala139–143,199–203,
// Nodes.scala70–157. Actual selected contained-variable traversal and
// retained Scala 2.13.18 immutable Set value domain. Not a trigger
// generator, generic interface replacement, or active route.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/scalachamp"
)

// The caller owns the exact source LocalVar law for one traversal.
// Every recursively produced Set has the same capability; no global
// generator configuration or mutable shared equality hook.
type ScopedSourceTriggerLocalVars struct{ ops *scalachamp.Ops[*LocalVar] }

func NewScopedSourceTriggerLocalVars()(*ScopedSourceTriggerLocalVars,bool){
    ops,known:=scalachamp.NewOps(SourceLocalVarHash,SourceLocalVarEqual,SourceLocalVarSame)
    if !known{return nil,false}
    return &ScopedSourceTriggerLocalVars{ops:ops},true
}

// Only the fixed reviewed Nodes.subnodes cases and selected actual
// lower source FuncApp/DomainFuncApp with empty source type Map.
// No nonempty Map, extension/plugin or unknown Type/Exp projection. Owner validation does not traverse
// children or demand an expression's type before Nodes.subnodes.
func scopedSourceTriggerContainedNode(n Node)bool{
    switch x:=n.(type){
    case *Forall:
        if ScopedSourceLibraryQuantifierMarked(x){
            if _,known:=sourceLibraryQuantifierFields(x);!known{return false}
        }else if _,known:=scopedSourceLowerQuantifierFields(x);!known{return false}
    case *Exists:
        if ScopedSourceLibraryQuantifierMarked(x){
            if _,known:=sourceLibraryQuantifierFields(x);!known{return false}
        }else if _,known:=scopedSourceLowerQuantifierFields(x);!known{return false}
    case *Trigger:
        if ScopedSourceLibraryTriggerMarked(x){
            if _,known:=ScopedSourceLibraryTriggerTerms(x);!known{return false}
        }else if ScopedSourceExplicitTriggerMarked(x){
            if _,known:=ScopedSourceExplicitTriggerTerms(x);!known{return false}
        }else if _,known:=sourceGeneratedTriggerTerms(x);!known{return false}
    case *DomainFuncApp:
        if scopedSourceDomainAppMapNMarked(x){
            if !scopedSourceDomainAppMapNKnown(x){return false}
        }else if scopedSourceDomainAppList1Marked(x){
            if !scopedSourceDomainAppList1Known(x){return false}
        }else if scopedSourceDomainAppVec1Marked(x){
            if !scopedSourceDomainAppVec1Known(x){return false}
        }else if _,_,known:=ScopedSourceDomainAppFields(x);!known{return false}
    case *DomainType:
        // Original Nodes Type case Nil, actual singleton source owner.
        if ScopedSourceEmptyDomainTypeMarked(x){if !scopedSourceEmptyDomainTypeKnown(x){return false}}else if ScopedSourceVectorDomainTypeMarked(x){if !scopedSourceVectorDomainTypeKnown(x){return false}}else if !scopedSourceDomainTypeKnown(x){return false}
    case *FuncApp:
        if ScopedSourceFuncAppListMarked(x){
            if _,known:=ScopedSourceFuncAppListArgs(x);!known{return false}
        }else if ScopedSourceFuncAppVectorMarked(x){
            if _,known:=ScopedSourceFuncAppArgs(x);!known{return false}
        }
    case *PredicateAccess:
        if ScopedSourcePredicateAccessVectorMarked(x){
            if _,known:=ScopedSourcePredicateAccessArgs(x);!known{return false}
        }
    case *LocalVar,*LocalVarDecl,*Let,*IntLit,*TrueLit,*FalseLit,*NullLit,
        *FieldAccess,*BackendFuncApp,
        *Not,*Minus,*And,*Or,*Implies,*Add,*Sub,*Mul,*Div,*Mod,
        *LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,
        *CondExp,*Old,*Asserting,*InhaleExhaleExp,
        *IntT,*BoolT,*PermT,*RefT,*InternalTypeObjT,*WandT,
        *TypeVar,*SeqType,*SetType,*MultisetType,*MapType:
    default:return false
    }
    ptr:=reflect.ValueOf(n)
    if ptr.Kind()!=reflect.Pointer||ptr.IsNil(){return false}
    owner,ok:=n.(interface{Self()any})
    return ok&&owner.Self()==n
}

// Actual Expressions.getContainedVariablesExcludingLet uses
// Visitor.deepCollect, then flatten.toSet. Keep the separate sequence
// of Sets until the actual final flattened List and generic Set builder:
// do not substitute Set concatenation for the source flatten/toSet.
func(d *ScopedSourceTriggerLocalVars) ContainedVariablesExcludingLet(root Node)(scalachamp.Set[*LocalVar],bool){
    if d==nil||d.ops==nil{return scalachamp.Set[*LocalVar]{},false}
    return d.contained(root,make(map[Node]bool))
}
func(d *ScopedSourceTriggerLocalVars) contained(root Node,active map[Node]bool)(scalachamp.Set[*LocalVar],bool){
    sets,known:=d.collect(root,active)
    if !known{return scalachamp.Set[*LocalVar]{},false}
    // Actual flattened List order, with each source Set's real iterator.
    var flattened []*LocalVar
    for _,s:=range sets{
        if !s.Each(func(v *LocalVar)bool{flattened=append(flattened,v);return true}){
            return scalachamp.Set[*LocalVar]{},false
        }
    }
    b,known:=scalachamp.NewBuilder(d.ops,scalachamp.SetFactory)
    if !known||!b.AddValues(flattened){return scalachamp.Set[*LocalVar]{},false}
    return b.Result(),true
}
func(d *ScopedSourceTriggerLocalVars) collect(n Node,active map[Node]bool)([]scalachamp.Set[*LocalVar],bool){
    if !scopedSourceTriggerContainedNode(n)||active[n]{return nil,false}
    active[n]=true
    defer delete(active,n)

    // Let deliberately cuts the ordinary Nodes.subnodes recursion, so
    // its declaration, bound expression and derived type are NOT visited
    // as normal children. Other known nodes reduce all subnodes first.
    if x,ok:=n.(*Let);ok{
        v,e,body:=x.Variable(),x.Exp(),x.Body()
        if !scopedSourceTriggerContainedNode(v){return nil,false}
        bodyVars,known:=d.contained(body,active)
        if !known{return nil,false}
        // Source bodyVars computed before the lazy v.localVar demand.
        local:=v.LocalVar()
        if !SourceLocalVarAdmitted(local){return nil,false}
        used,known:=bodyVars.Contains(local)
        if !known{return nil,false}
        removed,known:=bodyVars.Remove(v.LocalVar())
        if !known{return nil,false}
        if used{
            boundVars,known:=d.contained(e,active)
            if !known{return nil,false}
            result,_,known:=scalachamp.Concat(removed,boundVars)
            if !known{return nil,false}
            return []scalachamp.Set[*LocalVar]{result},true
        }
        return []scalachamp.Set[*LocalVar]{removed},true
    }

    var reduced []scalachamp.Set[*LocalVar]
    for _,child:=range Nodes.Subnodes(n){
        sets,known:=d.collect(child,active)
        if !known{return nil,false}
        reduced=append(reduced,sets...)
    }
    // Visitor.reduceTree maps children before the current PF demand;
    // deepCollect nevertheless prepends its selected current result to
    // the already evaluated child sequence.
    if v,ok:=n.(*LocalVar);ok{
        if !SourceLocalVarAdmitted(v){return nil,false}
        singleton,known:=scalachamp.Empty(d.ops,scalachamp.SetFactory)
        if !known{return nil,false}
        singleton,known=singleton.Add(v)
        if !known{return nil,false}
        return append([]scalachamp.Set[*LocalVar]{singleton},reduced...),true
    }
    return reduced,true
}
