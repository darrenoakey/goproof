// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected successful constructor mirror projection of Silver
// Rewritable.scala42-94 and Expression.scala concrete operators.
package silver

import "reflect"

// Only the explicitly admitted non-AtomicType operators. The existing
// static primaryConstructors projection resolves the actual concrete
// ConstructFrom method before metadata demand, replacing JVM ClassValue
// mirror access on this successful closed class domain. This is not a
// general reflection or arbitrary constructor-cache law.
func ScopedSourceRebuildContractCompound(original Exp,children []Node)(Exp,bool){
    result,known:=scopedSourceRebuildSelectedCompound(original,children)
    if !known{return nil,false}
    exp,ok:=result.(Exp)
    return exp,ok
}

// Only the actual selected concrete statement owner domain.
func ScopedSourceRebuildOutlineStmt(original Stmt,children []Node)(Stmt,bool){
    switch original.(type){
    case *Assert,*Assume,*Inhale,*Exhale,*LocalVarAssign,*FieldAssign,*If:
    default:return nil,false
    }
    result,known:=scopedSourceRebuildSelectedCompound(original,children)
    if !known{return nil,false}
    stmt,ok:=result.(Stmt)
    return stmt,ok
}

func scopedSourceRebuildSelectedCompound(original Node,children []Node)(Node,bool){
    var arity int
    switch x:=original.(type){
    case *Not:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    case *Minus:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    case *And:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Or:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Implies:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Add:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Sub:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Mul:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Div:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Mod:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *LtCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *LeCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *GtCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *GeCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *EqCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *NeCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermMinus:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    case *FractionalPerm:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermAdd:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermSub:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermMul:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *IntPermMul:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermDiv:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermPermDiv:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermLtCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermLeCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermGtCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *PermGeCmp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Old:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    case *CondExp:
        if x==nil||x.Self()!=x{return nil,false};arity=3
    case *Asserting:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *InhaleExhaleExp:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *If:
        if !scopedSourceControlIfBound(x){return nil,false};arity=3
    case *Assert:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    case *Assume:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    case *Inhale:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    case *Exhale:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    case *LocalVarAssign:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *FieldAssign:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *Let:
        if x==nil||x.Self()!=x{return nil,false};arity=3
    case *FieldAccess:
        if x==nil||x.Self()!=x{return nil,false};arity=2
    case *CurrentPerm:
        if x==nil||x.Self()!=x{return nil,false};arity=1
    default:return nil,false
    }
    if len(children)!=arity{return nil,false}
    // Actual primaryConstructors.get before Node.getMetadata.
    constructorMirror:=RewritableObj.primaryConstructors(original)
    firstArgList:=make([]any,len(children))
    for i,child:=range children{
        if child==nil{return nil,false}
        v:=reflect.ValueOf(child)
        if v.Kind()!=reflect.Pointer||v.IsNil(){return nil,false}
        // This is an owner guard on actual rewritten source occurrences,
        // not a generic product discovery or an arbitrary factory.
        owner,ok:=child.(interface{Self()any})
        if !ok||owner.Self()!=child{return nil,false}
        // Original concrete constructor first-list types, not an
        // arbitrary widening of Exp to Node.
        switch original.(type){
        case *If:
            if i==0{
                e,ok:=child.(Exp)
                if !ok||!scopedSourceOutlineLabelNode(e){return nil,false}
            }else{
                seqn,ok:=child.(*Seqn)
                if !ok{return nil,false}
                old:=original.(*If)
                if old.sourceOutlineIf.whilePost{
                    if i==1&&!scopedSourceCodeSumUnitBound(seqn){return nil,false}
                    if i==2&&!scopedSourceControlWhileNopBound(seqn){return nil,false}
                }else if !scopedSourceControlIfBranchOwner(seqn){return nil,false}
            }
        case *LocalVarAssign:
            if i==0{
                if _,ok:=child.(*LocalVar);!ok{return nil,false}
            }else if _,ok:=child.(Exp);!ok{return nil,false}
        case *FieldAssign:
            if i==0{
                if _,ok:=child.(*FieldAccess);!ok{return nil,false}
            }else if _,ok:=child.(Exp);!ok{return nil,false}
        case *Let:
            if i==0{
                if _,ok:=child.(*LocalVarDecl);!ok{return nil,false}
            }else if _,ok:=child.(Exp);!ok{return nil,false}
        case *FieldAccess:
            if i==1{
                if _,ok:=child.(*Field);!ok{return nil,false}
            }else if _,ok:=child.(Exp);!ok{return nil,false}
        case *CurrentPerm:
            if _,ok:=child.(ResourceAccess);!ok{return nil,false}
        default:
            if _,ok:=child.(Exp);!ok{return nil,false}
        }
        firstArgList[i]=child
    }
    // All admitted classes match actual Node arm, not special extra vals.
    secondArgList:=original.GetMetadata()
    if len(secondArgList)!=3{return nil,false}
    pos,pok:=secondArgList[0].(Position)
    info,iok:=secondArgList[1].(Info)
    trafo,tok:=secondArgList[2].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return nil,false}
    for _,v:=range []any{pos,info,trafo}{
        rv:=reflect.ValueOf(v)
        if rv.Kind()==reflect.Pointer&&rv.IsNil(){return nil,false}
    }
    // Original argument concatenation then actual existing static
    // constructor for this class. No metadata read from the children.
    result,ok:=constructorMirror(append(firstArgList,secondArgList...)).(Node)
    if !ok||result==nil{return nil,false}
    // None of the admitted concrete products has HasExtraVars.
    if _,extra:=result.(HasExtraVars);extra{return nil,false}
    if old,sourceIf:=original.(*If);sourceIf{
        changed,ok:=result.(*If)
        if !ok||changed==nil{return nil,false}
        // Retain the actual original source constructor site on the
        // changed parent; do not turn cpost into ordinary ControlIf.
        changed.sourceOutlineIf=&scopedSourceOutlineIfOwner{changed,changed.cond,changed.thn,changed.els,old.sourceOutlineIf.whilePost}
        if !scopedSourceControlIfBound(changed){return nil,false}
    }
    return result,true
}
