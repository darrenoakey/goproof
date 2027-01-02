// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Exact existing selected Silver Exp first-list getter/hash laws moved
// to the owner-neutral Silver package. Original Gobra GoCall admission
// and tag callbacks remain available; direct source Function hash
// has its own closed tag selection, never generic reflection.
package silver

import "gobra-direct/viper/deps/scalavalue"

func scopedSourceSelectedFixedGetters(n Node)(string,[]func()Exp,bool){
    e,ok:=n.(Exp);if !ok{return "",nil,false}
    return ScopedSourceGoCallFixedCollectionGetters(e)
}
// Exact deferred first-list getters for the selected scalar,
// unary/binary, field, conditional and let expression products. Class
// selection and closure creation do not access a child, derived Typ or
// metadata. The actual hash operation evaluates each getter only just
// before that child's source hash; admission separately checks its domain.
func ScopedSourceSelectedExpGetters(n Node)([]func()Node,bool){
    if e,ok:=n.(Exp);ok&&sourceDerivedCollectionMarked(e){if _,known:=sourceDerivedCollectionKnown(e);!known{return nil,false}}
    switch x:=n.(type){
    case *LocalVar,*LocalVarDecl,*Field,*IntLit,*Result,
        *TrueLit,*FalseLit,*NullLit,*FullPerm,*NoPerm,*WildcardPerm,*EpsilonPerm:
        return nil,true
    case *EmptySeq:return []func()Node{func()Node{return x.ElemTyp()}},true
    case *EmptySet:return []func()Node{func()Node{return x.ElemTyp()}},true
    case *EmptyMultiset:return []func()Node{func()Node{return x.ElemTyp()}},true
    case *EmptyMap:return []func()Node{func()Node{return x.KeyType()},func()Node{return x.ValueType()}},true
    case *Not:return []func()Node{func()Node{return x.Exp()}},true
    case *Minus:return []func()Node{func()Node{return x.Exp()}},true
    case *PermMinus:return []func()Node{func()Node{return x.Exp()}},true
    case *Old:return []func()Node{func()Node{return x.Exp()}},true
    case *CurrentPerm:return []func()Node{func()Node{return x.Res()}},true
    case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,
        *FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp:
        // Actual explicitly selected classes share these two product getters.
        b:=n.(interface{Left()Exp;Right()Exp})
        return []func()Node{func()Node{return b.Left()},func()Node{return b.Right()}},true
    case *CondExp:return []func()Node{func()Node{return x.Cond()},func()Node{return x.Thn()},func()Node{return x.Els()}},true
    case *Asserting:return []func()Node{func()Node{return x.A()},func()Node{return x.Body()}},true
    case *InhaleExhaleExp:return []func()Node{func()Node{return x.In()},func()Node{return x.Ex()}},true
    case *FieldAccess:return []func()Node{func()Node{return x.Rcv()},func()Node{return x.Field()}},true
    case *Let:if x.sourceLet!=nil{if _,k:=sourceSilverLetFields(x);!k{return nil,false}};return []func()Node{func()Node{return x.Variable()},func()Node{return x.Exp()},func()Node{return x.Body()}},true
    default:
        // The independently reviewed collection field table provides
        // actual deferred Exp getter methods; widen only their carrier
        // return type here, preserving invocation order and identity.
        _,getters,known:=scopedSourceSelectedFixedGetters(n)
        if !known{return nil,false}
        out:=make([]func()Node,len(getters))
        for i,get:=range getters{g:=get;out[i]=func()Node{return g()}}
        return out,true
    }
}

func ScopedSourceSelectedProductHash(n Node,tagOf func(Node)(string,bool))(uint32,bool){
    return scopedSourceSelectedProductHash(n,tagOf,make(map[Node]bool))
}
func scopedSourceSelectedProductHash(n Node,tagOf func(Node)(string,bool),active map[Node]bool)(uint32,bool){
    if !sourcePureFunctionNodeOwned(n)||active[n]||tagOf==nil{return 0,false}
    active[n]=true
    defer delete(active,n)
    if _,_,fixed:=scopedSourceSelectedFixedGetters(n);fixed{
        e:=n.(Exp)
        return ScopedSourceGoCallFixedCollectionHash(e,func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
    }
    tag,known:=tagOf(n)
    if !known{return 0,false}
    if m,ok:=n.(*DecreasesStar);ok&&ScopedSourceDecreasesMarked(m){return sourceDecreasesMeasureHash(m,func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})}
    switch x:=n.(type){
    case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:return sourceExplicitCollectionHash(n.(Exp),func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
    case *DecreasesTuple,*DecreasesWildcard:
        return sourceDecreasesMeasureHash(n.(DecreasesClause),func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
    case *EmptySeq,*EmptySet,*EmptyMultiset,*EmptyMap:
        getters,known:=ScopedSourceSelectedExpGetters(n);if !known{return 0,false}
        hashes:=make([]uint32,len(getters))
        for i,get:=range getters{typ,ok:=get().(Type);if !ok{return 0,false};hashes[i],known=SourceTypeHash(typ);if !known{return 0,false}}
        return scalavalue.ScalaCaseClassValueHash(tag,hashes...)
    case *LocalVar:return SourceLocalVarHash(x)
    case *Result:
        typ,known:=SourceTypeHash(x.Typ());if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("Result",typ)
    case *Field:return SourceFieldProductHash(x,SourceTypeHash)
    case *BackendFuncApp:return sourceBackendAppHash(x,func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
    case *FuncApp:
        return ScopedSourceFuncAppHash(x,func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
    case *DomainFuncApp:
        return ScopedSourceDomainAppHash(x,func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
    case *FieldAccessPredicate:
        return ScopedSourceFieldAccessPredicateHash(x,func(child Exp)(uint32,bool){
            return scopedSourceSelectedProductHash(child,tagOf,active)
        })
    case *PredicateAccess:
        if sourcePredicateAccessListMarked(x){return sourcePredicateAccessListHash(x,func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})}
        args,known:=ScopedSourcePredicateAccessArgs(x);if !known||!args.lowerMarked{return 0,false}
        ah,known:=sourceQuantifiedVectorHash(args.lower,func(child Node)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
        if !known{return 0,false}
        name,known:=scalavalue.ScalaUTF16StringHash(x.PredicateName());if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("PredicateAccess",ah,name)
    case *PredicateAccessPredicate:
        if !ScopedSourceAccessPermissionMarked(x){return 0,false}
        loc,known:=scopedSourceSelectedProductHash(x.Loc(),tagOf,active);if !known{return 0,false}
        permission,known:=sourceAccessPermissionProductHash(x,func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
        if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("PredicateAccessPredicate",loc,permission)
    case *Forall,*Exists:
        return ScopedSourceQuantifiedProductHash(n.(QuantifiedExp),func(child Node)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
    case *Trigger:
        return ScopedSourceTriggerProductHash(x,func(child Exp)(uint32,bool){return scopedSourceSelectedProductHash(child,tagOf,active)})
    case *LabelledOld:
        exp,known:=scopedSourceSelectedProductHash(x.Exp(),tagOf,active);if !known{return 0,false}
        label,known:=scalavalue.ScalaUTF16StringHash(x.OldLabel());if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("LabelledOld",exp,label)
    case *LocalVarDecl:
        name,known:=scalavalue.ScalaUTF16StringHash(x.Name());if !known{return 0,false}
        typ,known:=SourceTypeHash(x.Typ());if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("LocalVarDecl",name,typ)
    case *IntLit:
        h,known:=scalavalue.ScalaBigIntValueHash(x.I());if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("IntLit",h)
    }
    var getters []func()Node
    switch x:=n.(type){
    case *MagicWand:getters=[]func()Node{func()Node{return x.Left()},func()Node{return x.Right()}}
    case *Unfolding:getters=[]func()Node{func()Node{return x.Acc()},func()Node{return x.Body()}}
    case *Applying:getters=[]func()Node{func()Node{return x.Wand()},func()Node{return x.Body()}}
    default:getters,known=ScopedSourceSelectedExpGetters(n)
    }
    if !known{return 0,false}
    hashes:=make([]uint32,len(getters))
    for i,get:=range getters{
        hashes[i],known=scopedSourceSelectedProductHash(get(),tagOf,active)
        if !known{return 0,false}
    }
    // Zero first-list fields use source product prefix hash, not a
    // singleton/identity hash. Scala metadata belongs to the second list.
    return scalavalue.ScalaCaseClassValueHash(tag,hashes...)
}


// Actual direct Function source-key child hash domain. Only the
// explicit getter table or special retained collection products may
// use their own concrete case-class ProductPrefix.
func scopedSourceFunctionHashTag(n Node)(string,bool){
    if !sourcePureFunctionNodeOwned(n){return "",false}
    switch x:=n.(type){
    case *FuncApp:
        if ScopedSourceFuncAppListMarked(x){if _,known:=ScopedSourceFuncAppListArgs(x);!known{return "",false}}else if _,known:=ScopedSourceFuncAppArgs(x);!known{return "",false}
    case *DomainFuncApp:
        if scopedSourceDomainAppMapNMarked(x){
            if !scopedSourceDomainAppMapNKnown(x){return "",false}
        }else if scopedSourceDomainAppVec1Marked(x){
            if !scopedSourceDomainAppVec1Known(x){return "",false}
        }else if scopedSourceDomainAppList1Marked(x){
            if !scopedSourceDomainAppList1Known(x){return "",false}
        }else if _,_,known:=ScopedSourceDomainAppFields(x);!known{return "",false}
    case *PredicateAccess:
        if sourcePredicateAccessListMarked(x){if _,known:=sourcePredicateAccessListArgs(x);!known{return "",false}}else{
            args,known:=ScopedSourcePredicateAccessArgs(x);if !known||!args.lowerMarked{return "",false}
        }
    case *PredicateAccessPredicate:
        if !ScopedSourceAccessPermissionMarked(x){return "",false}
        if _,known:=ScopedSourceAccessPermissionOption(x);!known{return "",false}
    case *Forall,*Exists:
        q:=n.(QuantifiedExp)
        if ScopedSourceLibraryQuantifierMarked(q){
            if _,known:=sourceLibraryQuantifierFields(q);!known{return "",false}
        }else if _,known:=sourceQuantifiedProductFields(q);!known{return "",false}
    case *Trigger:
        if !scopedSourceTriggerProductMarked(x){return "",false}
    case *DecreasesTuple,*DecreasesWildcard:
        if _,known:=sourceDecreasesFields(n.(DecreasesClause));!known{return "",false}
    case *MagicWand,*Unfolding,*Applying:
        // Actual selected two first-list concrete child getters.
    case *LabelledOld:
        // exp then oldLabel; the original label String is not a Node.
    case *FieldAccessPredicate:
        // Exact existing hash helper validates the concrete Option
        // product at its actual first-list demand, not lazy Children.
        _=x
    default:
        if _,known:=ScopedSourceSelectedExpGetters(n);!known{return "",false}
    }
    return n.ProductPrefix(),true
}
func ScopedSourceFunctionChildHash(n Node)(uint32,bool){
    return ScopedSourceSelectedProductHash(n,scopedSourceFunctionHashTag)
}
