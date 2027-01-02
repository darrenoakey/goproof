// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Node.scala140–142, Rewritable.scala45–55,
// Program.scala1085,1118–1134,1167–1186,1328–1333;
// actual AssignSuchThat singleton LocalVar replacement. Closed source
// strategy only; arbitrary products, generic reflection and cyclic
// native expression graphs are not admitted.
package internal

import "gobra-direct/viper/deps/scalachamp"

type sourceAssignSuchThatMap = scalachamp.Map[*LocalVar,*BoundVar]

// ScopedSourceAssignSuchThatReplace models the actual Map(v -> boundVar)
// and ClassTag[LocalVar] partial function. The selected closed target
// type family is BoolT/IntT, not arbitrary native recursive types.
func ScopedSourceAssignSuchThatTarget(from *LocalVar)bool{
    if from==nil||from.sourceLazy==nil||from.sourceLazy.assignSuchThatOwner!=from{return false}
    switch t:=from.Typ.(type){
    case *BoolT:return t!=nil
    case *IntT:if t==nil{return false};_,known:=scopedSourceIntegerKindName(t.Kind);return known
    default:return false
    }
}

func ScopedSourceAssignSuchThatReplace(cond Expr,from *LocalVar,to *BoundVar)(Expr,bool){
    if !ScopedSourceAssignSuchThatTarget(from)||to==nil||to.sourceLazy==nil||to.sourceLazy.assignSuchThatOwner!=to{return nil,false}
    keys,ok:=scalachamp.NewOps(
        func(v *LocalVar)(uint32,bool){return ScopedSourceInternalVarHash(v)},
        func(a,b *LocalVar)(bool,bool){return ScopedSourceInternalVarEqual(a,b)},
        func(a,b *LocalVar)(bool,bool){return ScopedSourceInternalVarSame(a,b)})
    if !ok{return nil,false}
    ops,ok:=scalachamp.NewMapOps(keys,func(a,b *BoundVar)(bool,bool){
        if a==nil||b==nil{return false,false}
        return a==b,true
    });if !ok{return nil,false}
    builder,ok:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !ok||!builder.Add(from,to){return nil,false}
    result,known:=sourceAssignSuchThatNode(cond,builder.Result(),make(map[Node]bool))
    if !known{return nil,false}
    e,ok:=result.(Expr)
    return e,ok
}

// Silver Rewritable.children is lazy val productIterator.toSeq.
// Scala 2.13.18 Iterator.toSeq -> immutable.Seq.from -> List.from.
// Each nonempty original List is retained by its actual constructor
// owner; nil represents only the canonical Nil. Each List.map creates
// fresh cons cells in callback order, with the original Nil tail.
type sourceAssignSuchThatCons struct{head any; tail *sourceAssignSuchThatCons}
type sourceAssignSuchThatChildrenOwner struct{node Node; children *sourceAssignSuchThatCons}

func sourceAssignSuchThatAppend(head,tail **sourceAssignSuchThatCons,value any){
    next:=&sourceAssignSuchThatCons{head:value}
    if *tail==nil{*head=next}else{(*tail).tail=next}
    *tail=next
}

// Select the concrete source class without extracting product fields
// before the first actual lazy children demand.
func sourceAssignSuchThatChildrenAdmitted(n Node)bool{
    switch n.(type){
    case *LocalVar,*BoundVar,*ParameterIn,*ParameterOut,*GlobalVar,*GlobalConstVal,*GlobalVarProxy,
        *DfltVal,*IntLit,*PermLit,*BoolLit,*StringLit,*NilLit,
        *Negation,*EqCmp,*UneqCmp,*GhostEqCmp,*GhostUneqCmp,*LessCmp,*AtMostCmp,*GreaterCmp,*AtLeastCmp,
        *And,*Or,*Add,*Sub,*Mul,*Div,*Mod:return true
    default:return false
    }
}
func sourceAssignSuchThatChildren(n Node,state *sourceSelectedNodeLazy)(*sourceAssignSuchThatCons,bool){
    if state==nil||state.assignSuchThatOwner!=n||!sourceAssignSuchThatChildrenAdmitted(n){return nil,false}
    value:=state.assignSuchThatChildren.get(&state.monitor,func()sourceAssignSuchThatChildrenOwner{
        var head,tail *sourceAssignSuchThatCons
        add:=func(a any){sourceAssignSuchThatAppend(&head,&tail,a)}
        // Product iterator actual first-list order, not derived
        // fields or metadata. A GlobalVar's proxy is itself a Node.
        switch x:=n.(type){
        case *LocalVar:add(x.Id);add(x.Typ)
        case *BoundVar:add(x.Id);add(x.Typ)
        case *ParameterIn:add(x.Id);add(x.Typ_)
        case *ParameterOut:add(x.Id);add(x.Typ_)
        case *GlobalVar:add(x.Name);add(x.Typ)
        case *GlobalConstVal:add(x.Id);add(x.Typ_)
        case *GlobalVarProxy:add(x.Name);add(x.UniqueName)
        case *DfltVal:add(x.Typ)
        case *IntLit:add(x.V);add(x.Kind);add(x.Base)
        case *PermLit:add(x.Dividend);add(x.Divisor)
        case *BoolLit:add(x.B)
        case *StringLit:add(x.S)
        case *NilLit:add(x.Typ)
        case *Negation:add(x.Operand)
        case *EqCmp:add(x.Left);add(x.Right)
        case *UneqCmp:add(x.Left);add(x.Right)
        case *GhostEqCmp:add(x.Left);add(x.Right)
        case *GhostUneqCmp:add(x.Left);add(x.Right)
        case *LessCmp:add(x.Left);add(x.Right)
        case *AtMostCmp:add(x.Left);add(x.Right)
        case *GreaterCmp:add(x.Left);add(x.Right)
        case *AtLeastCmp:add(x.Left);add(x.Right)
        case *And:add(x.Left);add(x.Right)
        case *Or:add(x.Left);add(x.Right)
        case *Add:add(x.Left);add(x.Right)
        case *Sub:add(x.Left);add(x.Right)
        case *Mul:add(x.Left);add(x.Right)
        case *Div:add(x.Left);add(x.Right)
        case *Mod:add(x.Left);add(x.Right)
        }
        return sourceAssignSuchThatChildrenOwner{n,head}
    })
    // A copied native value cannot silently borrow another
    // occurrence's retained lazy publication.
    if value.node!=n{return nil,false}
    return value.children,true
}

func sourceAssignSuchThatChildrenEqual(a,b *sourceAssignSuchThatCons)(bool,bool){
    // Scala List.equals first checks reference identity, then
    // emptiness, then actual head equality and recursive tails.
    for a!=b{
        if a==nil||b==nil{return false,true}
        same,known:=scopedSourceRewritableFieldEqual(a.head,b.head)
        if !known||!same{return same,known}
        a,b=a.tail,b.tail
    }
    return true,true
}

func sourceAssignSuchThatNode(n Node,m sourceAssignSuchThatMap,active map[Node]bool)(Node,bool){
    state,ok:=selectedSourceNodeLazy(n)
    if !ok||state==nil||state.assignSuchThatOwner!=n{return nil,false}
    if active[n]{return nil,false}
    active[n]=true
    defer delete(active,n)
    if local,ok:=n.(*LocalVar);ok{
        // Rule.execute checks isDefinedAt; apply repeats the guard
        // before Map.apply. Distinct result stops before children.
        present,known:=m.Contains(local);if !known{return nil,false}
        if present{
            present,known=m.Contains(local);if !known||!present{return nil,false}
            value,found,known:=m.Get(local)
            if !known||!found||value==nil||value.sourceLazy==nil||value.sourceLazy.assignSuchThatOwner!=value{return nil,false}
            return value,true
        }
    }
    // No rule result change: actual original lazy children demand,
    // List.map all children (including nested GlobalVarProxy),
    // then withChildren's second read of the same retained List.
    original,known:=sourceAssignSuchThatChildren(n,state)
    if !known{return nil,false}
    var head,tail *sourceAssignSuchThatCons
    for c:=original;c!=nil;c=c.tail{
        field:=c.head
        if node,ok:=field.(Node);ok{
            next,known:=sourceAssignSuchThatNode(node,m,active)
            if !known{return nil,false}
            field=next
        }
        // In this admitted list all remaining fields are original
        // scalar or non-Rewritable Type values; no container recursion.
        sourceAssignSuchThatAppend(&head,&tail,field)
    }
    current,known:=sourceAssignSuchThatChildren(n,state)
    if !known{return nil,false}
    same,known:=sourceAssignSuchThatChildrenEqual(current,head)
    if !known{return nil,false}
    if same{return n,true}
    if head==nil{return nil,false}
    first,ok:=head.head.(Expr);if !ok{return nil,false}
    if x,ok:=n.(*Negation);ok{
        if head.tail!=nil{return nil,false}
        return NewNegation(first,x.Info),true
    }
    if head.tail==nil||head.tail.tail!=nil{return nil,false}
    second,ok:=head.tail.head.(Expr);if !ok{return nil,false}
    // All admitted nonmatching leaves/proxies are unchanged; only
    // unary/binary expression constructor selection is possible.
    switch x:=n.(type){
    case *EqCmp:return NewEqCmp(first,second,x.Info),true
    case *UneqCmp:return NewUneqCmp(first,second,x.Info),true
    case *GhostEqCmp:return NewGhostEqCmp(first,second,x.Info),true
    case *GhostUneqCmp:return NewGhostUneqCmp(first,second,x.Info),true
    case *LessCmp:return NewLessCmp(first,second,x.Info),true
    case *AtMostCmp:return NewAtMostCmp(first,second,x.Info),true
    case *GreaterCmp:return NewGreaterCmp(first,second,x.Info),true
    case *AtLeastCmp:return NewAtLeastCmp(first,second,x.Info),true
    case *And:return NewAnd(first,second,x.Info),true
    case *Or:return NewOr(first,second,x.Info),true
    case *Add:return NewAdd(first,second,x.Info),true
    case *Sub:return NewSub(first,second,x.Info),true
    case *Mul:return NewMul(first,second,x.Info),true
    case *Div:return NewDiv(first,second,x.Info),true
    case *Mod:return NewMod(first,second,x.Info),true
    default:return nil,false
    }
}
