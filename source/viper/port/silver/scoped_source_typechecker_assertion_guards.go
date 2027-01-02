// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala366–405 actual selected predicate-access,
// magic-wand, shallow no-permission and no-wand guards.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceTypeCheckerNoPerm(x *TypeChecker,e PExp,skipForPerm bool)bool{
    if _,k:=sourceTypeCheckerFields(x);!k{return false}
    // Original shallowCollect lift of Option[PExp] inner result:
    // InhaleExhale returns inner None but outer Some stops children.
    errors,k:=sourcePNodeShallowCollect(e,func(n PNode)(sourceoption.Option[sourceoption.Option[PExp]],bool){
        no:=sourceoption.None[sourceoption.Option[PExp]]()
        switch p:=n.(type){
        case *PCurPerm:return sourceoption.Some(sourceoption.Some[PExp](p)),true
        case *PForPerm:
            if !skipForPerm{return sourceoption.Some(sourceoption.Some[PExp](p)),true}
        case *PInhaleExhaleExp:return sourceoption.Some(sourceoption.None[PExp]()),true
        }
        return no,true
    });if !k{return false}
    // Original independent .flatten complete before foreach messages.
    flat,k:=sourcewriterlist.FlatMapOption(errors,func(o sourceoption.Option[PExp])sourceoption.Option[PExp]{return o});if !k{return false}
    return sourcewriterlist.Forall(flat,func(p PExp)bool{
        return sourceTypeCheckerRecord(x,p,func()(string,bool){return "preconditions, postconditions and invariants may only contain `perm` and `forperm` expressions inside of an inhale-exhale",true})
    })
}
func sourceTypeCheckerNoMagicWands(x *TypeChecker,e PExp)bool{
    if _,k:=sourceTypeCheckerFields(x);!k{return false}
    errors,k:=sourcePNodeShallowCollect(e,func(n PNode)(sourceoption.Option[PExp],bool){
        if w,ok:=n.(*PMagicWandExp);ok{return sourceoption.Some[PExp](w),true}
        return sourceoption.None[PExp](),true
    });if !k{return false}
    return sourcewriterlist.Forall(errors,func(p PExp)bool{
        return sourceTypeCheckerRecord(x,p,func()(string,bool){return "magic wands are not supported in function preconditions or predicates",true})
    })
}
type sourceTypeCheckerWandTriple struct{left PExp;op *PReserved;right PExp}
func sourceTypeCheckerMagicWand(x *TypeChecker,e PExp)bool{
    if _,k:=sourceTypeCheckerFields(x);!k||!sourcePNodeOwned(e){return false}
    switch e.(type){
    case *PBinExpImpl,*PMagicWandExp:
        b:=e.(PBinExp)
        // Original PBinExp.unapply fresh Some(Tuple3) then
        // actual PReserved.unapply fresh Some(token).
        left,op,right:=b.Left(),b.Op(),b.Right()
        extract:=sourceoption.Some(&sourceTypeCheckerWandTriple{left,op,right})
        actual:=extract.Get().op
        if !sourcePNodeOwned(actual){return false}
        token:=sourceoption.Some(actual.Rs())
        if token.Get()==WandObj{return true}
    }
    return sourceTypeCheckerRecord(x,e,func()(string,bool){return "expected magic wand",true})
}
func sourceAccPredLocation(x *PAccPred)(PLocationAccess,bool){
    if !sourcePNodeOwned(x)||!sourcePNodeOwned(x.amount){return nil,false}
    o,k:=sourceMaybePairFields(x.amount.Inner());if !k{return nil,false}
    return o.first,true
}
func sourceTypeCheckerPredicateAccess(x *TypeChecker,e PExp,abstractMessage string)bool{
    if _,k:=sourceTypeCheckerFields(x);!k||!sourcePNodeOwned(e){return false}
    var call *PCall
    if acc,ok:=e.(*PAccPred);ok{
        // Original separate guard acc.loc.isInstanceOf[PCall]
        // then repeated acc.loc.asInstanceOf[PCall].
        loc,k:=sourceAccPredLocation(acc);if !k{return false}
        if _,isCall:=loc.(*PCall);isCall{
            actual,k:=sourceAccPredLocation(acc);if !k{return false}
            call=actual.(*PCall)
        }
    }else if actual,ok:=e.(*PCall);ok{call=actual}
    if call==nil{return sourceTypeCheckerRecord(x,e,func()(string,bool){return "expected predicate access",true})}
    if _,k:=sourcePCallFields(call);!k{return false}
    // Original repeated idnref getter for each independent
    // source declarations query/filter and diagnostic name.
    declared,k:=sourceIdnUseDecls(call.CallableIdnref());if !k{return false}
    if declared.IsEmpty(){
        return sourceTypeCheckerRecord(x,call.CallableIdnref(),func()(string,bool){return "undeclared predicate `"+call.CallableIdnref().Name()+"`",true})
    }
    empty,k:=sourceIdnUseFilter(call.CallableIdnref(),func(d PDeclarationInner)bool{_,ok:=d.(*PPredicate);return ok});if !k{return false}
    if empty{
        // Exact original omitted closing backtick.
        return sourceTypeCheckerRecord(x,call.CallableIdnref(),func()(string,bool){return "expected predicate access `"+call.CallableIdnref().Name(),true})
    }
    first,k:=sourceIdnUseDecl(call.CallableIdnref());if !k{return false}
    if first.IsEmpty(){
        return sourceTypeCheckerRecord(x,call.CallableIdnref(),func()(string,bool){return "ambiguous predicate access `"+call.CallableIdnref().Name(),true})
    }
    actual,k:=sourceIdnUseDecl(call.CallableIdnref());if !k{return false}
    pred,ok:=actual.Get().(*PPredicate);if !ok{return false}
    o,k:=sourcePPredicateFields(pred);if !k{return false}
    if o.body.IsEmpty(){return sourceTypeCheckerRecord(x,call.CallableIdnref(),func()(string,bool){return abstractMessage,true})}
    return true
}
