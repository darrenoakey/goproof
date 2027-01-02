// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Node.scala:115–142, Rewritable.scala:19–47 and
// Viper Silver Strategy.scala:223–237,507–555,1121–1134.
// Exact admitted source Parameter.In replace strategy, not a generic rewriter.
package internal

// Actual Rule.execute calls isDefinedAt before apply. The selected
// partial function guard is evaluated a second time in apply, before
// its source Map.apply. Unselected Parameter.In has only the first guard.
func scopedCGReplaceParameter(p *ParameterIn,m SourceParameterInSubstitutions)(Expr,bool){
    if p==nil{return nil,false}
    present,known:=m.Contains(p)
    if !known{return nil,false}
    if !present{return p,true}
    replacement,matched,known:=ScopedSourceParameterInReplacement(m,p)
    if !known||!matched{return nil,false}
    // Innermost stops at a distinct returned reference. If the result
    // is the original parameter its String/Type fields contain no Node.
    return replacement,true
}

func scopedCGReplaceExprVector(old []Expr,m SourceParameterInSubstitutions)([]Expr,bool){
    out:=make([]Expr,len(old))
    for i,v:=range old{
        e,ok:=scopedCGReplaceExpr(v,m);if !ok{return nil,false}
        out[i]=e
    }
    return out,true
}

// Source n.children == rewritten children, after ALL child traversal.
// The admitted fields are compared in first-list declaration order,
// unlike the generated case-class primitive-first outer equals.
func scopedCGReplaceExprChildrenEqual(old,next []Expr)(bool,bool){
    for i,e:=range old{
        same,known:=ScopedCGExprEqual(e,next[i])
        if !known||!same{return same,known}
    }
    return true,true
}

func scopedCGReplaceExpr(e Expr,m SourceParameterInSubstitutions)(Expr,bool){
    if p,ok:=e.(*ParameterIn);ok{return scopedCGReplaceParameter(p,m)}
    if v,ok:=e.(Var);ok{
        if _,known:=scopedSourceVarProduct(v);!known{return nil,false}
        // Remaining Vars have only String/Type or GlobalVarProxy
        // children. None matches Parameter.In, no source ctor is selected.
        return e,true
    }
    if _,_,known:=scopedSourceScalarExprProduct(e);known{return e,true}
    switch x:=e.(type){
    case *IsComparableType:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewIsComparableType(v,x.Info),true
    case *IsComparableInterface:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewIsComparableInterface(v,x.Info),true
    case *Low:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewLow(v,x.Info),true
    case *LowContext:
        if x==nil{return nil,false}
        return x,true
    case *IsBehaviouralSubtype:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Subtype,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Supertype,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Subtype,x.Supertype},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewIsBehaviouralSubtype(l,r,x.Info),true
    case *Rel:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        // IntLit has no Parameter.In child and its actual reference is retained.
        if _,_,known:=scopedSourceScalarExprProduct(x.Lit);!known{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewRel(v,x.Lit,x.Info),true
    case *PredicateConstructor:
        if x==nil{return nil,false}
        // Actual PredicateProxy fields are String leaves; PredT is not a Node.
        if _,known:=scopedSourceProxyProduct(x.Proxy);!known{return nil,false}
        args:=make([]ExprOpt,len(x.Args))
        for i,arg:=range x.Args{
            v,ok:=scopedCGReplaceExprOption(arg,m);if !ok{return nil,false}
            args[i]=v
        }
        same,known:=scopedCGExprFieldEqual(x.Args,args);if !known{return nil,false}
        if same{return x,true}
        return NewPredicateConstructor(x.Proxy,x.ProxyT,args,x.Info),true
    case *Asserting:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceAssertion(x.Assertion,m);if !ok{return nil,false}
        in,ok:=scopedCGReplaceExpr(x.In,m);if !ok{return nil,false}
        same,known:=ScopedCGNodeEqual(x.Assertion,a);if !known{return nil,false}
        if same{same,known=ScopedCGExprEqual(x.In,in);if !known{return nil,false}}
        if same{return x,true}
        return NewAsserting(a,in,x.Info),true
    case *Receive:
        if x==nil{return nil,false}
        channel,ok:=scopedCGReplaceExpr(x.Channel,m);if !ok{return nil,false}
        // Three source proxies, each a Node with only String children.
        if _,known:=scopedSourceProxyProduct(x.RecvChannel);!known{return nil,false}
        if _,known:=scopedSourceProxyProduct(x.RecvGivenPerm);!known{return nil,false}
        if _,known:=scopedSourceProxyProduct(x.RecvGotPerm);!known{return nil,false}
        same,known:=ScopedCGExprEqual(x.Channel,channel);if !known{return nil,false}
        if same{return x,true}
        return NewReceive(channel,x.RecvChannel,x.RecvGivenPerm,x.RecvGotPerm,x.Info),true
    case *MethodObject:
        if x==nil{return nil,false}
        recv,ok:=scopedCGReplaceExpr(x.Recv,m);if !ok{return nil,false}
        if _,known:=scopedSourceProxyProduct(x.Meth);!known{return nil,false}
        same,known:=ScopedCGExprEqual(x.Recv,recv);if !known{return nil,false}
        if same{return x,true}
        return NewMethodObject(recv,x.Meth,x.Typ,x.Info),true
    case *Slice:
        if x==nil{return nil,false}
        base,ok:=scopedCGReplaceExpr(x.Base,m);if !ok{return nil,false}
        low,ok:=scopedCGReplaceExpr(x.Low,m);if !ok{return nil,false}
        high,ok:=scopedCGReplaceExpr(x.High,m);if !ok{return nil,false}
        max,ok:=scopedCGReplaceExprOption(x.Max,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Base,x.Low,x.High},[]Expr{base,low,high});if !known{return nil,false}
        if same{same,known=scopedCGExprOptionEqual(x.Max,max);if !known{return nil,false}}
        if same{return x,true}
        return NewSlice(base,low,high,max,x.BaseUnderlyingType,x.Info),true
    case *TypeOf:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewTypeOf(v,x.Info),true
    case *TypeAssertion:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewTypeAssertion(v,x.Arg,x.Info),true
    case *PointerTExpr:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Elems,v);if !known{return nil,false}
        if same{return x,true}
        return NewPointerTExpr(v,x.Info),true
    case *ArrayTExpr:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Elems,v);if !known{return nil,false}
        if same{return x,true}
        return NewArrayTExpr(x.Length,v,x.Info),true
    case *SliceTExpr:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Elems,v);if !known{return nil,false}
        if same{return x,true}
        return NewSliceTExpr(v,x.Info),true
    case *SequenceTExpr:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Elems,v);if !known{return nil,false}
        if same{return x,true}
        return NewSequenceTExpr(v,x.Info),true
    case *SetTExpr:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Elems,v);if !known{return nil,false}
        if same{return x,true}
        return NewSetTExpr(v,x.Info),true
    case *MultisetTExpr:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Elems,v);if !known{return nil,false}
        if same{return x,true}
        return NewMultisetTExpr(v,x.Info),true
    case *OptionTExpr:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Elems,v);if !known{return nil,false}
        if same{return x,true}
        return NewOptionTExpr(v,x.Info),true
    case *EqCmp:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        b,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{a,b});if !known{return nil,false}
        if same{return x,true}
        return NewEqCmp(a,b,x.Info),true
    case *MapTExpr:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceExpr(x.Keys,m);if !ok{return nil,false}
        b,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Keys,x.Elems},[]Expr{a,b});if !known{return nil,false}
        if same{return x,true}
        return NewMapTExpr(a,b,x.Info),true
    case *MathMapTExpr:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceExpr(x.Keys,m);if !ok{return nil,false}
        b,ok:=scopedCGReplaceExpr(x.Elems,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Keys,x.Elems},[]Expr{a,b});if !known{return nil,false}
        if same{return x,true}
        return NewMathMapTExpr(a,b,x.Info),true
    case *Conditional:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceExpr(x.Cond,m);if !ok{return nil,false}
        b,ok:=scopedCGReplaceExpr(x.Thn,m);if !ok{return nil,false}
        c,ok:=scopedCGReplaceExpr(x.Els,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Cond,x.Thn,x.Els},[]Expr{a,b,c});if !known{return nil,false}
        if same{return x,true}
        return NewConditional(a,b,c,x.Typ,x.Info),true
    case *DefinedTExpr:
        if x==nil{return nil,false}
        return x,true
    case *BoolTExpr:
        if x==nil{return nil,false}
        return x,true
    case *StringTExpr:
        if x==nil{return nil,false}
        return x,true
    case *Float32TExpr:
        if x==nil{return nil,false}
        return x,true
    case *Float64TExpr:
        if x==nil{return nil,false}
        return x,true
    case *IntTExpr:
        if x==nil{return nil,false}
        return x,true
    case *PermTExpr:
        if x==nil{return nil,false}
        return x,true
    case *TupleTExpr:
        if x==nil{return nil,false}
        vals,ok:=scopedCGReplaceExprVector(x.Elems,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual(x.Elems,vals);if !known{return nil,false}
        if same{return x,true}
        return NewTupleTExpr(vals,x.Info),true
    case *StructTExpr:
        if x==nil{return nil,false}
        fields:=make([]struct{ F0 string; F1 Expr; F2 bool },len(x.Fields))
        for i,f:=range x.Fields{
            v,ok:=scopedCGReplaceExpr(f.F1,m);if !ok{return nil,false}
            fields[i]=struct{ F0 string; F1 Expr; F2 bool }{f.F0,v,f.F2}
        }
        same,known:=scopedCGExprFieldEqual(x.Fields,fields);if !known{return nil,false}
        if same{return x,true}
        return NewStructTExpr(fields,x.Info),true
    case *PureMethodCall:
        if x==nil{return nil,false}
        recv,ok:=scopedCGReplaceExpr(x.Recv,m);if !ok{return nil,false}
        // Meth is a source Proxy node with only String children.
        if _,known:=scopedSourceProxyProduct(x.Meth);!known{return nil,false}
        if x.ScopedSourceCallArgsMarked(){
            original,known:=x.ScopedSourceCallArgs();if !known{return nil,false}
            elements,ok:=scopedCGReplaceExprVector(original.retainedValues(),m);if !ok{return nil,false}
            mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
            same,known:=ScopedCGExprEqual(x.Recv,recv);if !known{return nil,false}
            if same{same,known=sourceLiteralExprVectorEqual(original,mapped);if !known{return nil,false}}
            if same{return x,true}
            return NewSourcePureMethodCall(recv,x.Meth,mapped,x.Typ,x.Reveal,x.Info),true
        }
        args,ok:=scopedCGReplaceExprVector(x.Args,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Recv,recv);if !known{return nil,false}
        if same{
            same,known=scopedCGReplaceExprChildrenEqual(x.Args,args);if !known{return nil,false}
        }
        if same{return x,true}
        return NewPureMethodCall(recv,x.Meth,args,x.Typ,x.Reveal,x.Info),true
    // These source constructors now retain their eager typ state.
    case *Negation:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Operand,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Operand,v);if !known{return nil,false}
        if same{return x,true}
        return NewNegation(v,x.Info),true
    case *UneqCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewUneqCmp(l,r,x.Info),true
    case *GhostEqCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewGhostEqCmp(l,r,x.Info),true
    case *GhostUneqCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewGhostUneqCmp(l,r,x.Info),true
    case *LessCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewLessCmp(l,r,x.Info),true
    case *AtMostCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewAtMostCmp(l,r,x.Info),true
    case *GreaterCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewGreaterCmp(l,r,x.Info),true
    case *AtLeastCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewAtLeastCmp(l,r,x.Info),true
    case *And:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewAnd(l,r,x.Info),true
    case *Or:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewOr(l,r,x.Info),true
    case *PermLtCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewPermLtCmp(l,r,x.Info),true
    case *PermLeCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewPermLeCmp(l,r,x.Info),true
    case *PermGtCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewPermGtCmp(l,r,x.Info),true
    case *PermGeCmp:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewPermGeCmp(l,r,x.Info),true
    case *ShiftLeft:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewShiftLeft(l,r,x.Info),true
    case *ShiftRight:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewShiftRight(l,r,x.Info),true
    case *Subset:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewSubset(l,r,x.Info),true
    case *Contains:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewContains(l,r,x.Info),true
    case *Add:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewAdd(l,r,x.Info),true
    case *Sub:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewSub(l,r,x.Info),true
    case *Mul:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewMul(l,r,x.Info),true
    case *Mod:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewMod(l,r,x.Info),true
    case *Div:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewDiv(l,r,x.Info),true
    case *BitAnd:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewBitAnd(l,r,x.Info),true
    case *BitOr:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewBitOr(l,r,x.Info),true
    case *BitXor:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewBitXor(l,r,x.Info),true
    case *BitClear:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewBitClear(l,r,x.Info),true
    case *FractionalPerm:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewFractionalPerm(l,r,x.Info),true
    case *PermAdd:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewPermAdd(l,r,x.Info),true
    case *PermSub:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewPermSub(l,r,x.Info),true
    case *PermMul:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewPermMul(l,r,x.Info),true
    case *PermDiv:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewPermDiv(l,r,x.Info),true
    case *SequenceAppend:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewSequenceAppend(l,r,x.Typ,x.Info),true
    case *Union:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewUnion(l,r,x.Typ,x.Info),true
    case *Intersection:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewIntersection(l,r,x.Typ,x.Info),true
    case *SetMinus:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewSetMinus(l,r,x.Typ,x.Info),true
    case *Multiplicity:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{l,r});if !known{return nil,false}
        if same{return x,true}
        return NewMultiplicity(l,r,x.Info),true
    case *BitNeg:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Op,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Op,v);if !known{return nil,false}
        if same{return x,true}
        return NewBitNeg(v,x.Info),true
    case *PermMinus:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewPermMinus(v,x.Info),true
    case *PureForall:
        if x==nil{return nil,false}
        if x.ScopedSourceQuantifierMarked(){
            original,known:=x.ScopedSourceQuantifierFields();if !known{return nil,false}
            mapped,known:=scopedCGReplaceSourceQuantifierFields(original,m);if !known{return nil,false}
            body,ok:=scopedCGReplaceExpr(x.Body,m);if !ok{return nil,false}
            same,known:=sourceWriterNodeVectorEqual(original.Vars,mapped.Vars);if !known{return nil,false}
            if same{same,known=sourceWriterNodeVectorEqual(original.Triggers,mapped.Triggers);if !known{return nil,false}}
            if same{same,known=ScopedCGExprEqual(x.Body,body);if !known{return nil,false}}
            if same{return x,true}
            return NewSourcePureForall(mapped,body,x.Info),true
        }
        vars,ok:=scopedCGReplaceBoundVars(x.Vars);if !ok{return nil,false}
        triggers,ok:=scopedCGReplaceTriggers(x.Triggers,m);if !ok{return nil,false}
        body,ok:=scopedCGReplaceExpr(x.Body,m);if !ok{return nil,false}
        same,known:=scopedCGQuantifierPrefixEqual(x.Vars,vars,x.Triggers,triggers);if !known{return nil,false}
        if same{same,known=ScopedCGExprEqual(x.Body,body);if !known{return nil,false}}
        if same{return x,true}
        return NewPureForall(vars,triggers,body,x.Info),true
    case *Exists:
        if x==nil{return nil,false}
        if x.ScopedSourceQuantifierMarked(){
            original,known:=x.ScopedSourceQuantifierFields();if !known{return nil,false}
            mapped,known:=scopedCGReplaceSourceQuantifierFields(original,m);if !known{return nil,false}
            body,ok:=scopedCGReplaceExpr(x.Body,m);if !ok{return nil,false}
            same,known:=sourceWriterNodeVectorEqual(original.Vars,mapped.Vars);if !known{return nil,false}
            if same{same,known=sourceWriterNodeVectorEqual(original.Triggers,mapped.Triggers);if !known{return nil,false}}
            if same{same,known=ScopedCGExprEqual(x.Body,body);if !known{return nil,false}}
            if same{return x,true}
            return NewSourceExists(mapped,body,x.Info),true
        }
        vars,ok:=scopedCGReplaceBoundVars(x.Vars);if !ok{return nil,false}
        triggers,ok:=scopedCGReplaceTriggers(x.Triggers,m);if !ok{return nil,false}
        body,ok:=scopedCGReplaceExpr(x.Body,m);if !ok{return nil,false}
        same,known:=scopedCGQuantifierPrefixEqual(x.Vars,vars,x.Triggers,triggers);if !known{return nil,false}
        if same{same,known=ScopedCGExprEqual(x.Body,body);if !known{return nil,false}}
        if same{return x,true}
        return NewExists(vars,triggers,body,x.Info),true
    case *PureLet:
        if x==nil||x.Left==nil{return nil,false}
        // Source LocalVar binder cannot match Parameter.In; its fields
        // contain no replacement target.
        right,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        body,ok:=scopedCGReplaceExpr(x.In,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Right,x.In},[]Expr{right,body});if !known{return nil,false}
        if same{return x,true}
        return NewPureLet(x.Left,right,body,x.Info),true
    case *Old:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Operand,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Operand,v);if !known{return nil,false}
        if same{return x,true}
        return NewOld(v,x.Info),true
    case *ToInterface:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewToInterface(v,x.Typ,x.Info),true
    case *Conversion:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Expr,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Expr,v);if !known{return nil,false}
        if same{return x,true}
        return NewConversion(x.NewType,v,x.Info),true
    case *PureFunctionCall:
        if x==nil{return nil,false}
        // The first source field is a Proxy with only String children.
        if _,known:=scopedSourceProxyProduct(x.Func);!known{return nil,false}
        if x.ScopedSourceCallArgsMarked(){
            original,known:=x.ScopedSourceCallArgs();if !known{return nil,false}
            elements,ok:=scopedCGReplaceExprVector(original.retainedValues(),m);if !ok{return nil,false}
            mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
            same,known:=sourceLiteralExprVectorEqual(original,mapped);if !known{return nil,false}
            if same{return x,true}
            return NewSourcePureFunctionCall(x.Func,mapped,x.Typ,x.Reveal,x.Info),true
        }
        args,ok:=scopedCGReplaceExprVector(x.Args,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual(x.Args,args);if !known{return nil,false}
        if same{return x,true}
        return NewPureFunctionCall(x.Func,args,x.Typ,x.Reveal,x.Info),true
    case *DomainFunctionCall:
        if x==nil{return nil,false}
        // The first source field is a Proxy with only String children.
        if _,known:=scopedSourceProxyProduct(x.Func);!known{return nil,false}
        if x.ScopedSourceCallArgsMarked(){
            original,known:=x.ScopedSourceCallArgs();if !known{return nil,false}
            elements,ok:=scopedCGReplaceExprVector(original.retainedValues(),m);if !ok{return nil,false}
            mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
            same,known:=sourceLiteralExprVectorEqual(original,mapped);if !known{return nil,false}
            if same{return x,true}
            return NewSourceDomainFunctionCall(x.Func,mapped,x.Typ,x.Info),true
        }
        args,ok:=scopedCGReplaceExprVector(x.Args,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual(x.Args,args);if !known{return nil,false}
        if same{return x,true}
        return NewDomainFunctionCall(x.Func,args,x.Typ,x.Info),true
    case *ClosureObject:
        if x==nil{return nil,false}
        if _,known:=scopedSourceProxyProduct(x.Func);!known{return nil,false}
        // Actual children are the unchanged proxy and non-Node Type.
        return x,true
    case *FunctionObject:
        if x==nil{return nil,false}
        if _,known:=scopedSourceProxyProduct(x.Func);!known{return nil,false}
        // Actual children are the unchanged proxy and non-Node Type.
        return x,true
    case *OptionNone:
        if x==nil{return nil,false}
        // Elem is a non-Node Type, never a replacement target.
        return x,true
    case *OptionSome:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewOptionSome(v,x.Info),true
    case *OptionGet:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewOptionGet(v,x.Info),true
    case *Length:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewLength(v,x.Info),true
    case *Capacity:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewCapacity(v,x.Info),true
    case *AdtDestructor:
        if x==nil{return nil,false}
        base,ok:=scopedCGReplaceExpr(x.Base,m);if !ok{return nil,false}
        // Source Field is a Node with String/Type/Boolean children.
        if x.Field==nil{return nil,false}
        same,known:=ScopedCGExprEqual(x.Base,base);if !known{return nil,false}
        if same{return x,true}
        return NewAdtDestructor(base,x.Field,x.Info),true
    case *AdtDiscriminator:
        if x==nil{return nil,false}
        base,ok:=scopedCGReplaceExpr(x.Base,m);if !ok{return nil,false}
        if _,known:=scopedSourceProxyProduct(x.Clause);!known{return nil,false}
        same,known:=ScopedCGExprEqual(x.Base,base);if !known{return nil,false}
        if same{return x,true}
        return NewAdtDiscriminator(base,x.Clause,x.Info),true
    case *StructLit:
        if x==nil{return nil,false}
        // Source first field Typ is not a Node.
        if x.sourceLiteralExprs!=nil{
            original,known:=sourceLiteralExprVector(x.sourceLiteralExprs,x,x.Args)
            if !known{return nil,false}
            elements,ok:=scopedCGReplaceExprVector(original.retainedValues(),m);if !ok{return nil,false}
            mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
            same,known:=sourceLiteralExprVectorEqual(original,mapped);if !known{return nil,false}
            if same{return x,true}
            return NewSourceStructLit(x.Typ,mapped,x.Info),true
        }
        args,ok:=scopedCGReplaceExprVector(x.Args,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual(x.Args,args);if !known{return nil,false}
        if same{return x,true}
        return NewStructLit(x.Typ,args,x.Info),true
    case *AdtConstructorLit:
        if x==nil{return nil,false}
        // Source Typ then Clause proxy precede the argument vector.
        if _,known:=scopedSourceProxyProduct(x.Clause);!known{return nil,false}
        if x.sourceLiteralExprs!=nil{
            original,known:=sourceLiteralExprVector(x.sourceLiteralExprs,x,x.Args)
            if !known{return nil,false}
            elements,ok:=scopedCGReplaceExprVector(original.retainedValues(),m);if !ok{return nil,false}
            mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
            same,known:=sourceLiteralExprVectorEqual(original,mapped);if !known{return nil,false}
            if same{return x,true}
            return NewSourceAdtConstructorLit(x.Typ,x.Clause,mapped,x.Info),true
        }
        args,ok:=scopedCGReplaceExprVector(x.Args,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual(x.Args,args);if !known{return nil,false}
        if same{return x,true}
        return NewAdtConstructorLit(x.Typ,x.Clause,args,x.Info),true
    case *LabeledOld:
        if x==nil{return nil,false}
        // Source Label proxy is the first child; only String fields.
        if _,known:=scopedSourceProxyProduct(x.Label);!known{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Operand,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Operand,v);if !known{return nil,false}
        if same{return x,true}
        return NewLabeledOld(x.Label,v,x.Info),true
    case *IndexedExp:
        if x==nil{return nil,false}
        base,ok:=scopedCGReplaceExpr(x.Base,m);if !ok{return nil,false}
        index,ok:=scopedCGReplaceExpr(x.Index,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Base,x.Index},[]Expr{base,index});if !known{return nil,false}
        if same{return x,true}
        return NewIndexedExp(base,index,x.BaseUnderlyingType,x.Info),true
    case *ArrayUpdate:
        if x==nil{return nil,false}
        base,ok:=scopedCGReplaceExpr(x.Base,m);if !ok{return nil,false}
        left,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        right,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Base,x.Left,x.Right},[]Expr{base,left,right});if !known{return nil,false}
        if same{return x,true}
        return NewArrayUpdate(base,left,right,x.Info),true
    case *Deref:
        if x==nil{return nil,false}
        exp,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,exp);if !known{return nil,false}
        if same{return x,true}
        return NewDeref(exp,x.UnderlyingTypeExpr,x.Info),true
    case *FieldRef:
        if x==nil{return nil,false}
        recv,ok:=scopedCGReplaceExpr(x.Recv,m);if !ok{return nil,false}
        // Source Field has only String/Type/Boolean children.
        if x.Field==nil{return nil,false}
        same,known:=ScopedCGExprEqual(x.Recv,recv);if !known{return nil,false}
        if same{return x,true}
        return NewFieldRef(recv,x.Field,x.Info),true
    case *StructUpdate:
        if x==nil{return nil,false}
        base,ok:=scopedCGReplaceExpr(x.Base,m);if !ok{return nil,false}
        if x.Field==nil{return nil,false}
        value,ok:=scopedCGReplaceExpr(x.NewVal,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Base,x.NewVal},[]Expr{base,value});if !known{return nil,false}
        if same{return x,true}
        return NewStructUpdate(base,x.Field,value,x.Info),true
    case *RangeSequence:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceExpr(x.Low,m);if !ok{return nil,false}
        b,ok:=scopedCGReplaceExpr(x.High,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Low,x.High},[]Expr{a,b});if !known{return nil,false}
        if same{return x,true}
        return NewRangeSequence(a,b,x.Info),true
    case *GhostCollectionUpdate:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceExpr(x.Base,m);if !ok{return nil,false}
        b,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        c,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Base,x.Left,x.Right},[]Expr{a,b,c});if !known{return nil,false}
        if same{return x,true}
        return NewGhostCollectionUpdate(a,b,c,x.BaseUnderlyingType,x.Info),true
    case *SequenceDrop:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        b,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{a,b});if !known{return nil,false}
        if same{return x,true}
        return NewSequenceDrop(a,b,x.Info),true
    case *SequenceTake:
        if x==nil{return nil,false}
        a,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        b,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual([]Expr{x.Left,x.Right},[]Expr{a,b});if !known{return nil,false}
        if same{return x,true}
        return NewSequenceTake(a,b,x.Info),true
    case *SequenceConversion:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Expr,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Expr,v);if !known{return nil,false}
        if same{return x,true}
        return NewSequenceConversion(v,x.Info),true
    case *SetConversion:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Expr,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Expr,v);if !known{return nil,false}
        if same{return x,true}
        return NewSetConversion(v,x.Info),true
    case *MultisetConversion:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Expr,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Expr,v);if !known{return nil,false}
        if same{return x,true}
        return NewMultisetConversion(v,x.Info),true
    case *MapKeys:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewMapKeys(v,x.ExpUnderlyingType,x.Info),true
    case *MapValues:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewMapValues(v,x.ExpUnderlyingType,x.Info),true
    case *MapConversion:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Expr,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Expr,v);if !known{return nil,false}
        if same{return x,true}
        return NewMapConversion(v,x.Info),true
    case *SetLit:
        if x==nil{return nil,false}
        // MemberType is the unchanged, non-Node first source field.
        if x.sourceLiteralExprs!=nil{
            original,known:=sourceLiteralExprVector(x.sourceLiteralExprs,x,x.Exprs)
            if !known{return nil,false}
            elements,ok:=scopedCGReplaceExprVector(original.retainedValues(),m);if !ok{return nil,false}
            mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
            same,known:=sourceLiteralExprVectorEqual(original,mapped);if !known{return nil,false}
            if same{return x,true}
            return NewSourceSetLit(x.MemberType,mapped,x.Info),true
        }
        elems,ok:=scopedCGReplaceExprVector(x.Exprs,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual(x.Exprs,elems);if !known{return nil,false}
        if same{return x,true}
        return NewSetLit(x.MemberType,elems,x.Info),true
    case *MultisetLit:
        if x==nil{return nil,false}
        // MemberType is the unchanged, non-Node first source field.
        if x.sourceLiteralExprs!=nil{
            original,known:=sourceLiteralExprVector(x.sourceLiteralExprs,x,x.Exprs)
            if !known{return nil,false}
            elements,ok:=scopedCGReplaceExprVector(original.retainedValues(),m);if !ok{return nil,false}
            mapped:=NewSourceDesugarResultVectorFromMappedResult(elements)
            same,known:=sourceLiteralExprVectorEqual(original,mapped);if !known{return nil,false}
            if same{return x,true}
            return NewSourceMultisetLit(x.MemberType,mapped,x.Info),true
        }
        elems,ok:=scopedCGReplaceExprVector(x.Exprs,m);if !ok{return nil,false}
        same,known:=scopedCGReplaceExprChildrenEqual(x.Exprs,elems);if !known{return nil,false}
        if same{return x,true}
        return NewMultisetLit(x.MemberType,elems,x.Info),true
    case *MathMapLit:
        if x==nil{return nil,false}
        if x.sourceLiteralMapEntries!=nil{
            original,known:=sourceLiteralMapVector(x.sourceLiteralMapEntries,x,x.Entries);if !known{return nil,false}
            entries:=make([]*SourceLiteralMapEntry,original.Len())
            for i,p:=range original.retainedValues(){
                key,ok:=scopedCGReplaceExpr(p.F0,m);if !ok{return nil,false}
                value,ok:=scopedCGReplaceExpr(p.F1,m);if !ok{return nil,false}
                entries[i]=&SourceLiteralMapEntry{F0:key,F1:value}
            }
            mapped:=NewSourceDesugarResultVectorFromMappedResult(entries)
            same,known:=sourceLiteralMapVectorEqual(original,mapped);if !known{return nil,false}
            if same{return x,true}
            return NewSourceMathMapLit(x.Keys,x.Values,mapped,x.Info),true
        }
        // Source Keys/Values are non-Node Types. The third field is the
        // ordered Seq of Tuple2, not a Map or a guessed key order.
        entries:=make([]struct{ F0 Expr; F1 Expr },len(x.Entries))
        for i,p:=range x.Entries{
            key,ok:=scopedCGReplaceExpr(p.F0,m);if !ok{return nil,false}
            value,ok:=scopedCGReplaceExpr(p.F1,m);if !ok{return nil,false}
            entries[i]=struct{ F0 Expr; F1 Expr }{key,value}
        }
        // All entries rewritten before source children structural equality.
        same,known:=scopedCGExprFieldEqual(x.Entries,entries);if !known{return nil,false}
        if same{return x,true}
        return NewMathMapLit(x.Keys,x.Values,entries,x.Info),true
    case *PatternMatchExp:
        if x==nil{return nil,false}
        exp,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        // Typ is a non-Node Type. Then cases and actual Option default.
        cases:=make([]*PatternMatchCaseExp,len(x.Cases))
        for i,k:=range x.Cases{
            v,ok:=scopedCGReplaceMatchCaseExp(k,m);if !ok{return nil,false}
            cases[i]=v
        }
        def,ok:=scopedCGReplaceExprOption(x.Default,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,exp);if !known{return nil,false}
        if same{same,known=scopedCGNodeVectorEqual(x.Cases,cases);if !known{return nil,false}}
        if same{same,known=scopedCGExprOptionEqual(x.Default,def);if !known{return nil,false}}
        if same{return x,true}
        return NewPatternMatchExp(exp,x.Typ,cases,def,x.Info),true
    default:return nil,false
    }
}

// Source Node.replace empty shortcut and selected assertion family.
// Arbitrary Access wrappers and other assertions remain unbound, rather
// than using reflection or incorrectly treating unknown as unchanged.
func ScopedCGReplaceAssertion(a Assertion,m SourceParameterInSubstitutions)(Assertion,bool){
    if !m.Valid(){return nil,false}
    if m.Len()==0{return a,true}
    return scopedCGReplaceAssertion(a,m)
}

func scopedCGReplaceAssertion(a Assertion,m SourceParameterInSubstitutions)(Assertion,bool){
    switch x:=a.(type){
    case *Access:
        if x==nil{return nil,false}
        // Actual selected Accessible.Predicate first-list operand
        // before independent permission callback.
        original,ok:=x.E.(*AccessiblePredicate)
        if !ok{return nil,false}
        accessible,known:=scopedCGReplaceAccessiblePredicate(original,m)
        if !known{return nil,false}
        perm,known:=scopedCGReplaceExpr(x.P,m)
        if !known{return nil,false}
        same,known:=ScopedCGNodeEqual(original,accessible);if !known{return nil,false}
        if same{same,known=ScopedCGExprEqual(x.P,perm);if !known{return nil,false}}
        if same{return x,true}
        return NewAccess(accessible,perm,x.Info),true
    case *ExprAssertion:
        if x==nil{return nil,false}
        v,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,v);if !known{return nil,false}
        if same{return x,true}
        return NewExprAssertion(v,x.Info),true
    case *SepAnd:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceAssertion(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceAssertion(x.Right,m);if !ok{return nil,false}
        same,known:=ScopedCGNodeEqual(x.Left,l);if !known{return nil,false}
        if same{same,known=ScopedCGNodeEqual(x.Right,r);if !known{return nil,false}}
        if same{return x,true}
        return NewSepAnd(l,r,x.Info),true
    case *MagicWand:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceAssertion(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceAssertion(x.Right,m);if !ok{return nil,false}
        same,known:=ScopedCGNodeEqual(x.Left,l);if !known{return nil,false}
        if same{same,known=ScopedCGNodeEqual(x.Right,r);if !known{return nil,false}}
        if same{return x,true}
        return NewMagicWand(l,r,x.Info),true
    case *Implication:
        if x==nil{return nil,false}
        l,ok:=scopedCGReplaceExpr(x.Left,m);if !ok{return nil,false}
        r,ok:=scopedCGReplaceAssertion(x.Right,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Left,l);if !known{return nil,false}
        if same{same,known=ScopedCGNodeEqual(x.Right,r);if !known{return nil,false}}
        if same{return x,true}
        return NewImplication(l,r,x.Info),true
    case *Let:
        if x==nil||x.Left==nil{return nil,false}
        // LocalVar is never a Parameter.In match. Its String/Type
        // children are leaves, so the original Left survives.
        r,ok:=scopedCGReplaceExpr(x.Right,m);if !ok{return nil,false}
        v,ok:=scopedCGReplaceAssertion(x.In,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Right,r);if !known{return nil,false}
        if same{same,known=ScopedCGNodeEqual(x.In,v);if !known{return nil,false}}
        if same{return x,true}
        return NewLet(x.Left,r,v,x.Info),true
    case *SepForall:
        if x==nil{return nil,false}
        if x.ScopedSourceQuantifierMarked(){
            original,known:=x.ScopedSourceQuantifierFields();if !known{return nil,false}
            mapped,known:=scopedCGReplaceSourceQuantifierFields(original,m);if !known{return nil,false}
            body,ok:=scopedCGReplaceAssertion(x.Body,m);if !ok{return nil,false}
            same,known:=sourceWriterNodeVectorEqual(original.Vars,mapped.Vars);if !known{return nil,false}
            if same{same,known=sourceWriterNodeVectorEqual(original.Triggers,mapped.Triggers);if !known{return nil,false}}
            if same{same,known=ScopedCGNodeEqual(x.Body,body);if !known{return nil,false}}
            if same{return x,true}
            return NewSourceSepForall(mapped,body,x.Info),true
        }
        vars,ok:=scopedCGReplaceBoundVars(x.Vars);if !ok{return nil,false}
        triggers,ok:=scopedCGReplaceTriggers(x.Triggers,m);if !ok{return nil,false}
        body,ok:=scopedCGReplaceAssertion(x.Body,m);if !ok{return nil,false}
        same,known:=scopedCGQuantifierPrefixEqual(x.Vars,vars,x.Triggers,triggers);if !known{return nil,false}
        if same{same,known=ScopedCGNodeEqual(x.Body,body);if !known{return nil,false}}
        if same{return x,true}
        return NewSepForall(vars,triggers,body,x.Info),true
    case *PatternMatchAss:
        if x==nil{return nil,false}
        exp,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        cases:=make([]*PatternMatchCaseAss,len(x.Cases))
        for i,k:=range x.Cases{
            v,ok:=scopedCGReplaceMatchCaseAss(k,m);if !ok{return nil,false}
            cases[i]=v
        }
        def,ok:=scopedCGReplaceAssertionOption(x.Default,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,exp);if !known{return nil,false}
        if same{same,known=scopedCGNodeVectorEqual(x.Cases,cases);if !known{return nil,false}}
        if same{same,known=scopedCGAssertionOptionEqual(x.Default,def);if !known{return nil,false}}
        if same{return x,true}
        return NewPatternMatchAss(exp,cases,def,x.Info),true
    default:return nil,false
    }
}

// Program.scala:625–639, actual quantifier first-list vector traversals.
// The source BoundVar children (String,Type) contain no Parameter.In.
// Native slice results retain the original occurrence elements only;
// no actual Vector identity is inferred from these projections.
func scopedCGReplaceBoundVars(old []*BoundVar)([]*BoundVar,bool){
    out:=make([]*BoundVar,len(old))
    for i,v:=range old{
        if v==nil{return nil,false}
        out[i]=v
    }
    return out,true
}
func scopedCGReplaceTriggers(old []*Trigger,m SourceParameterInSubstitutions)([]*Trigger,bool){
    out:=make([]*Trigger,len(old))
    for i,t:=range old{
        if t==nil{return nil,false}
        if t.ScopedSourceTriggerExprsMarked(){
            original,known:=t.ScopedSourceTriggerExprs();if !known{return nil,false}
            exprs:=make([]TriggerExpr,original.Len())
            for j:=range exprs{
                expr,known:=scopedCGReplaceSelectedTriggerExpr(original.At(j),m)
                if !known{return nil,false}
                exprs[j]=expr
            }
            mapped:=NewSourceDesugarResultVectorFromMappedResult(exprs)
            same,known:=sourceWriterNodeVectorEqual(original,mapped);if !known{return nil,false}
            if same{out[i]=t}else{out[i]=NewSourceTrigger(mapped,t.Info)}
            continue
        }
        exprs:=make([]TriggerExpr,len(t.Exprs))
        for j,e:=range t.Exprs{
            exp,ok:=e.(Expr)
            if !ok{return nil,false} // Accessible.Predicate rewrite unbound
            n,ok:=scopedCGReplaceExpr(exp,m);if !ok{return nil,false}
            exprs[j]=n
        }
        same,known:=scopedCGNodeVectorEqual(t.Exprs,exprs);if !known{return nil,false}
        if same{out[i]=t}else{out[i]=NewTrigger(exprs,t.Info)}
    }
    return out,true
}

// Source withChildren compares vars then triggers, only after complete
// recursive traversal of the original three fields. Body comparison
// and constructor selection belong to the named parent branches above.
func scopedCGQuantifierPrefixEqual(oldVars,vars []*BoundVar,oldTriggers,triggers []*Trigger)(bool,bool){
    same,known:=scopedCGNodeVectorEqual(oldVars,vars)
    if !known||!same{return same,known}
    return scopedCGNodeVectorEqual(oldTriggers,triggers)
}

// Actual source match-product typed children, Program.scala:510–532.
// Every source Some maps its value; None preserves the value projection.
func scopedCGReplaceExprOption(old ExprOpt,m SourceParameterInSubstitutions)(ExprOpt,bool){
    if !old.Defined{return old,true}
    v,ok:=scopedCGReplaceExpr(old.Value,m)
    if !ok{return ExprOpt{},false}
    return ExprOpt{Value:v,Defined:true},true
}
func scopedCGReplaceAssertionOption(old AssertionOpt,m SourceParameterInSubstitutions)(AssertionOpt,bool){
    if !old.Defined{return old,true}
    v,ok:=scopedCGReplaceAssertion(old.Value,m)
    if !ok{return AssertionOpt{},false}
    return AssertionOpt{Value:v,Defined:true},true
}
func scopedCGReplaceMatchPattern(p MatchPattern,m SourceParameterInSubstitutions)(MatchPattern,bool){
    switch x:=p.(type){
    case *MatchValue:
        if x==nil{return nil,false}
        exp,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
        same,known:=ScopedCGExprEqual(x.Exp,exp);if !known{return nil,false}
        if same{return x,true}
        return NewMatchValue(exp,x.Info),true
    case *MatchBindVar:
        if x==nil{return nil,false}
        // Name and Type are not replacement targets.
        return x,true
    case *MatchWildcard:
        if x==nil{return nil,false}
        return x,true
    case *MatchAdt:
        if x==nil{return nil,false}
        // Clause is an AdtClauseT, not a Node.
        children:=make([]MatchPattern,len(x.Expr))
        for i,p:=range x.Expr{
            v,ok:=scopedCGReplaceMatchPattern(p,m);if !ok{return nil,false}
            children[i]=v
        }
        same,known:=scopedCGNodeVectorEqual(x.Expr,children);if !known{return nil,false}
        if same{return x,true}
        return NewMatchAdt(x.Clause,children,x.Info),true
    default:return nil,false
    }
}
func scopedCGReplaceMatchCaseExp(x *PatternMatchCaseExp,m SourceParameterInSubstitutions)(*PatternMatchCaseExp,bool){
    if x==nil{return nil,false}
    pattern,ok:=scopedCGReplaceMatchPattern(x.MExp,m);if !ok{return nil,false}
    exp,ok:=scopedCGReplaceExpr(x.Exp,m);if !ok{return nil,false}
    same,known:=ScopedCGNodeEqual(x.MExp,pattern);if !known{return nil,false}
    if same{same,known=ScopedCGExprEqual(x.Exp,exp);if !known{return nil,false}}
    if same{return x,true}
    return NewPatternMatchCaseExp(pattern,exp,x.Info),true
}
func scopedCGReplaceMatchCaseAss(x *PatternMatchCaseAss,m SourceParameterInSubstitutions)(*PatternMatchCaseAss,bool){
    if x==nil{return nil,false}
    pattern,ok:=scopedCGReplaceMatchPattern(x.MExp,m);if !ok{return nil,false}
    ass,ok:=scopedCGReplaceAssertion(x.Ass,m);if !ok{return nil,false}
    same,known:=ScopedCGNodeEqual(x.MExp,pattern);if !known{return nil,false}
    if same{same,known=ScopedCGNodeEqual(x.Ass,ass);if !known{return nil,false}}
    if same{return x,true}
    return NewPatternMatchCaseAss(pattern,ass,x.Info),true
}

// Actual selected quantifier child Vector maps complete independently
// before its body and original source first-list comparison.
func scopedCGReplaceSourceQuantifierFields(original SourceInternalQuantifierFields,m SourceParameterInSubstitutions)(SourceInternalQuantifierFields,bool){
    vars,known:=scopedCGReplaceBoundVars(original.Vars.retainedValues())
    if !known{return SourceInternalQuantifierFields{},false}
    mappedVars:=NewSourceDesugarResultVectorFromMappedResult(vars)
    triggers,known:=scopedCGReplaceTriggers(original.Triggers.retainedValues(),m)
    if !known{return SourceInternalQuantifierFields{},false}
    mappedTriggers:=NewSourceDesugarResultVectorFromMappedResult(triggers)
    return SourceInternalQuantifierFields{Vars:mappedVars,Triggers:mappedTriggers},true
}
