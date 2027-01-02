// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Actual ViperUtil.scala66–105 and Silver Nodes.scala subnodes, Visitor.scala
// reduceWithContext: bounded source occurrence traversal for Outline bodyFree.
// Unknown node families, malformed native owner and unqualified diagnostic
// rendering fail closed. Not a general Silver visitor or rewrite.
package scalasilver

import (
    "reflect"
    "gobra-direct/viper/deps/scalachamp"
    vpr "gobra-direct/viper/silver"
)

// Admission by concrete source class before accessing retained constructor
// Self. All admitted classes are pointers. Reflection only checks nil;
// no generic product introspection, equality, or hash.
func sourceOutlineNodeAdmitted(n vpr.Node)bool{
    switch x:=n.(type){
    case *vpr.Forall,*vpr.Exists:
        marked,known:=vpr.ScopedSourceQuantifiedProductStatus(n.(vpr.QuantifiedExp));if marked&&!known{return false}
    case *vpr.Trigger:
        marked,known:=vpr.ScopedSourceTriggerProductStatus(x);if marked&&!known{return false}
    case *vpr.FieldAccessPredicate:
        if vpr.ScopedSourceAccessPermissionMarked(x){
            if _,known:=vpr.ScopedSourceAccessPermissionOption(x);!known{return false}
        }
    case *vpr.PredicateAccess:
        if _,known:=vpr.ScopedSourcePredicateAccessArgs(x);!known{return false}
    case *vpr.PredicateAccessPredicate:
        if !vpr.ScopedSourcePredicateAccessPredicateAdmitted(x){return false}
    case *vpr.FuncApp:
        // Actual Nodes.FuncApp returns the retained argument Seq.
        if _,known:=vpr.ScopedSourceFuncAppArgs(x);!known{return false}
    case *vpr.DomainFuncApp:
        if _,_,known:=vpr.ScopedSourceDomainAppFields(x);!known{return false}
    case *vpr.MethodCall:
        if vpr.ScopedSourceMethodCallVectorsMarked(x){
            if _,_,known:=vpr.ScopedSourceMethodCallVectors(x);!known{return false}
        }
    case *vpr.Seqn:
        if vpr.ScopedSourceMethodBackAssignmentsMarked(x){
            if _,known:=vpr.ScopedSourceMethodBackAssignments(x);!known{return false}
        }
    case *vpr.LocalVarAssign,*vpr.FieldAssign,
        *vpr.If,*vpr.While,*vpr.Label,*vpr.Goto,*vpr.LocalVarDeclStmt,
        *vpr.Assert,*vpr.Assume,*vpr.Inhale,*vpr.Exhale,
        *vpr.LocalVarDecl,*vpr.LocalVar,*vpr.IntLit,*vpr.TrueLit,*vpr.FalseLit,*vpr.NullLit,
        *vpr.Let,*vpr.ForPerm,
        *vpr.Old,*vpr.LabelledOld,*vpr.CondExp,*vpr.Asserting,*vpr.InhaleExhaleExp,
        *vpr.Add,*vpr.Sub,*vpr.Mul,*vpr.Div,*vpr.Mod,
        *vpr.LtCmp,*vpr.LeCmp,*vpr.GtCmp,*vpr.GeCmp,*vpr.EqCmp,*vpr.NeCmp,
        *vpr.And,*vpr.Or,*vpr.Implies,*vpr.Not,*vpr.Minus,
        *vpr.Field,*vpr.FieldAccess,*vpr.CurrentPerm,
        *vpr.FullPerm,*vpr.NoPerm,*vpr.WildcardPerm,*vpr.EpsilonPerm,
        *vpr.PermMinus,*vpr.FractionalPerm,*vpr.PermAdd,*vpr.PermSub,*vpr.PermMul,*vpr.IntPermMul,
        *vpr.PermDiv,*vpr.PermPermDiv,*vpr.PermLtCmp,*vpr.PermLeCmp,*vpr.PermGtCmp,*vpr.PermGeCmp:
    case vpr.Type:
        if _,known:=sourceMeasureTypeTag(n.(vpr.Type));!known{return false}
    default:return false
    }
    ptr:=reflect.ValueOf(n)
    if ptr.Kind()!=reflect.Pointer||ptr.IsNil(){return false}
    self,ok:=n.(interface{Self()any})
    if !ok{return false}
    actual,ok:=self.Self().(vpr.Node)
    if !ok{return false}
    // A copied/unbound native product cannot poison this traversal.
    // Check actual retained owner by type and concrete pointer.
    got:=reflect.ValueOf(actual)
    return got.Type()==ptr.Type()&&!got.IsNil()&&actual==n
}

// ViperUtil.addDecls: outer context remains first, then declarations at
// this node. Original QuantifiedExp extractor reads variables and body;
// Seqn uses only its explicit scoped declarations, not the derived
// scopedDecls lazy plugin extension attribute.
func sourceOutlineAddDecls(n vpr.Node,decls []*vpr.LocalVarDecl)([]*vpr.LocalVarDecl,bool){
    switch x:=n.(type){
    case vpr.QuantifiedExp:
        variables,_:=x.Variables(),x.Exp()
        return append(append([]*vpr.LocalVarDecl(nil),decls...),variables...),true
    case *vpr.Seqn:
        var locals []*vpr.LocalVarDecl
        for _,d:=range x.ScopedSeqnDeclarations(){
            switch v:=d.(type){
            case *vpr.LocalVarDecl:
                if !sourceOutlineNodeAdmitted(v){return nil,false}
                locals=append(locals,v)
            case *vpr.Label:
                if !sourceOutlineNodeAdmitted(v){return nil,false}
            default:return nil,false
            }
        }
        return append(append([]*vpr.LocalVarDecl(nil),decls...),locals...),true
    case *vpr.Let:
        return append(append([]*vpr.LocalVarDecl(nil),decls...),x.Variable()),true
    }
    return decls,true
}

func sourceOutlineExtractLocal(n vpr.Node,decls []*vpr.LocalVarDecl)([]*vpr.LocalVar,bool){
    l,ok:=n.(*vpr.LocalVar)
    if !ok{return nil,true}
    for _,d:=range decls{
        if !sourceOutlineNodeAdmitted(d){return nil,false}
        same,known:=sourceCauseStringEqual(d.Name(),l.Name())
        if !known{return nil,false}
        if !same{continue}
        same,known=SourceLocalVarDeclarationTypeEqual(d,l)
        if !known||!same{
            // Source sys.error formats actual Type text on mismatch;
            // no native pretty-printer diagnostic approximation here.
            return nil,false
        }
        return nil,true
    }
    return []*vpr.LocalVar{l},true
}

func(d *SourceOutlineLocalVarCollections)sourceOutlineCombineLists(left,right []*vpr.LocalVar)([]*vpr.LocalVar,bool){
    for _,l:=range left{
        for _,r:=range right{
            same,known:=sourceCauseStringEqual(l.Name(),r.Name())
            if !known{return nil,false}
            if !same{continue}
            same,known=sourceCauseTypeEqual(l.Typ(),r.Typ(),make(map[sourceCauseTypePair]bool))
            if !known||!same{return nil,false}
        }
    }
    concat:=append(append([]*vpr.LocalVar(nil),left...),right...)
    return d.Distinct(concat)
}

// Each admitted concrete case's actual Nodes.Subnodes branch on this
// pinned port reproduces the source immediate projection; all child
// nodes are computed before first recursion (including appended Typed
// type). No generic traversal for unknown plugin/DomainFuncApp Maps.
// Visitor.map completes all child results before combine, which receives
// the *original* context, not the context augmented by enter.
func(d *SourceOutlineLocalVarCollections)sourceOutlineReduce(n vpr.Node,decls []*vpr.LocalVarDecl,active map[vpr.Node]bool)([]*vpr.LocalVar,bool){
    return d.sourceOutlineReduceWithDecls(n,decls,active,sourceOutlineAddDecls)
}

// The two original reducers have the same actual traversal, extract
// and combine operations but DIFFERENT Seqn enter callbacks. Bind that
// callback here; never substitute Gobra's explicit decls for Silver's
// lazy derived scopedDecls in Statements.undeclLocalVars.
func(d *SourceOutlineLocalVarCollections)sourceOutlineReduceWithDecls(n vpr.Node,decls []*vpr.LocalVarDecl,active map[vpr.Node]bool,
    add func(vpr.Node,[]*vpr.LocalVarDecl)([]*vpr.LocalVarDecl,bool))([]*vpr.LocalVar,bool){
    if !sourceOutlineNodeAdmitted(n){return nil,false}
    if active[n]{return nil,false}
    active[n]=true
    defer delete(active,n)
    newContext,known:=add(n,decls)
    if !known{return nil,false}
    children,handled,knownChildren:=vpr.ScopedSourceMethodSiteSubnodes(n)
    if handled{if !knownChildren{return nil,false}}else{children=vpr.Nodes.Subnodes(n)}
    subResults:=make([][]*vpr.LocalVar,len(children))
    for i,child:=range children{
        subResults[i],known=d.sourceOutlineReduceWithDecls(child,newContext,active,add)
        if !known{return nil,false}
    }
    acc,known:=sourceOutlineExtractLocal(n,decls)
    if !known{return nil,false}
    for _,xs:=range subResults{
        acc,known=d.sourceOutlineCombineLists(acc,xs)
        if !known{return nil,false}
    }
    return acc,true
}

func(d *SourceOutlineLocalVarCollections)BodyFree(body vpr.Stmt)(scalachamp.Set[*vpr.LocalVar],bool){
    if d==nil||d.ops==nil{return scalachamp.Set[*vpr.LocalVar]{},false}
    locals,known:=d.sourceOutlineReduce(body,nil,make(map[vpr.Node]bool))
    if !known{return scalachamp.Set[*vpr.LocalVar]{},false}
    return d.ToSet(locals)
}
