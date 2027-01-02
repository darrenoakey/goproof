// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// Expressions.scala17–45 actual purity match, selected concrete products.
// Expression.scala19 original lazy isPure; recursive calls are direct
// Expressions.isPure, not repeated demand of children's lazy cells.
package silver

import(
    "gobra-direct/viper/deps/sourceoption"
)

type sourceQuantifiedPurePair struct{left,right Exp}
type sourceQuantifiedPureQuantifier struct{variables ScopedSourceQuantifierDeclVector;body Exp}
func sourceSelectedPurity(e Exp,active map[Exp]bool)(bool,bool){
    if !sourceTriggerPrefixBodyOwner(e)||active[e]{return false,false}
    active[e]=true
    defer delete(active,e)
    recur:=func(e Exp)(bool,bool){return sourceSelectedPurity(e,active)}
    both:=func(l,r Exp)(bool,bool){
        yes,known:=recur(l)
        if !known||!yes{return yes,known}
        return recur(r)
    }
    switch x:=e.(type){
    case *FieldAccessPredicate,*PredicateAccessPredicate,*MagicWand:
        if a,ok:=e.(AccessPredicate);ok&&ScopedSourceAccessPermissionMarked(a){
            if _,known:=ScopedSourceAccessPermissionOption(a);!known{return false,false}
        }
        return false,true
    case *Minus,*Not,*PermMinus,*Old,*LabelledOld,*AnySetCardinality:
        // Actual sealed UnExp extractor Some(exp), before recursion.
        u,ok:=e.(UnExp);if !ok{return false,false}
        child:=sourceoption.Some[Exp](u.Exp())
        return recur(child.Get())
    case *InhaleExhaleExp:
        l,r:=x.In(),x.Ex()
        return both(l,r)
    case *Add,*Sub,*Mul,*Div,*Mod,*LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,*And,*Or,*Implies,
        *FractionalPerm,*PermDiv,*PermPermDiv,*PermAdd,*PermSub,*PermMul,*IntPermMul,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,
        *AnySetUnion,*AnySetIntersection,*AnySetSubset,*AnySetMinus,*AnySetContains:
        // Actual sealed BinExp extractor creates Some(Tuple2) and both
        // getters precede the first recursive Boolean demand.
        b,ok:=e.(BinExp);if !ok{return false,false}
        pair:=sourceoption.Some(&sourceQuantifiedPurePair{b.Left(),b.Right()})
        p:=pair.Get()
        return both(p.left,p.right)
    case *CondExp:
        cond,thn,els:=x.Cond(),x.Thn(),x.Els()
        yes,known:=both(cond,thn)
        if !known||!yes{return yes,known}
        return recur(els)
    case *Unfolding:
        return recur(x.Body())
    case *Applying:
        return recur(x.Body())
    case *Asserting:
        _,body:=x.A(),x.Body()
        return recur(body)
    case *ForPerm:
        fields,known:=sourceForPermFields(x);if !known{return false,false}
        // Original QuantifiedExp extractor Some(Tuple2(vars,exp)).
        type pair struct{variables SourceDomainSeq[*LocalVarDecl];body Exp}
        value:=sourceoption.Some(&pair{SourceDomainSeqList(fields.vars),x.Exp()})
        return recur(value.Get().body)
    case *Forall,*Exists:
        q:=e.(QuantifiedExp)
        if ScopedSourceLibraryQuantifierMarked(q){
            fields,known:=sourceLibraryQuantifierFields(q);if !known{return false,false}
            // Actual QuantifiedExp.unapply Some(Tuple2(vars,body))
            // for source List receiver, not projected vector.
            type pair struct{variables SourceDomainSeq[*LocalVarDecl];body Exp}
            value:=sourceoption.Some(&pair{fields.vars,fields.body})
            return recur(value.Get().body)
        }
        fields,known:=scopedSourceLowerQuantifierFields(q)
        if !known{return false,false}
        // Actual QuantifiedExp.unapply, Some(Tuple2(variables,exp)).
        pair:=sourceoption.Some(&sourceQuantifiedPureQuantifier{fields.variables,q.Exp()})
        return recur(pair.Get().body)
    case *Let:
        // The first two extractor fields are wildcards, body only
        // contributes to the purity result.
        _,_,body:=x.Variable(),x.Exp(),x.Body()
        return recur(body)
    case *PredicateInstance:
        if _,known:=sourcePredicateInstanceFields(x);!known{return false,false}
        // Actual ExtensionExp.extensionIsPure, before ordinary app cases.
        return x.ExtensionIsPure(),true
    case *DomainFuncApp:
        if scopedSourceDomainAppMapNMarked(x){if !scopedSourceDomainAppMapNKnown(x){return false,false}}else if scopedSourceDomainAppList1Marked(x){if !scopedSourceDomainAppList1Known(x){return false,false}}else if scopedSourceDomainAppVec1Marked(x){if !scopedSourceDomainAppVec1Known(x){return false,false}}else if ScopedSourceDomainAppMarked(x){if _,_,known:=ScopedSourceDomainAppFields(x);!known{return false,false}}
        return true,true
    case *BackendFuncApp:
        if sourceBackendAppMarked(x){if _,known:=sourceBackendAppFields(x);!known{return false,false}}
        return true,true
    case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:
        if _,known:=sourceExplicitCollectionFields(e);!known{return false,false}
        return true,true
    case *IntLit,*TrueLit,*FalseLit,*NullLit,*FullPerm,*NoPerm,*WildcardPerm,*EpsilonPerm,*CurrentPerm,
        *FuncApp,*LocalVar,*FieldAccess,*PredicateAccess,
        *EmptySeq,*EmptySet,*EmptyMultiset,*EmptyMap,*RangeSeq,*SeqAppend,*SeqTake,*SeqDrop,*SeqContains,*SeqUpdate,
        *Maplet,*MapUpdate,*MapCardinality,*MapDomain,*MapRange,
        *SeqIndex,*SeqLength,*MapLookup,*MapContains:
        // Original concrete Literal, PermExp, app, LocationAccess,
        // AbstractLocalVar, SeqExp or MapExp branch, no child demand.
        return true,true
    default:
        return false,false
    }
}
func(b *expBase) scopedSourceQuantifiedPure()(bool,bool){
    e,ok:=b.Self().(Exp)
    if !ok||!sourceTriggerPrefixBodyOwner(e){return false,false}
    return b.isPure.GetQualified(func()(bool,bool){
        answer,known:=sourceSelectedPurity(e,make(map[Exp]bool))
        if !known{return false,false}
        b.sourceQuantifiedPureKnown=true
        return answer,true
    },func(bool)bool{return b.sourceQuantifiedPureKnown})
}
func sourceQuantifiedPure(e Exp)(bool,bool){
    if !sourceTriggerPrefixBodyOwner(e){return false,false}
    owner,ok:=e.(interface{scopedSourceQuantifiedPure()(bool,bool)})
    if !ok{return false,false}
    return owner.scopedSourceQuantifiedPure()
}
