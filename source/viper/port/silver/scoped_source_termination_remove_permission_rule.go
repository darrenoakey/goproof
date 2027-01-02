// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FunctionCheck.scala137–190 removeConcretePermissionAmounts.
package silver
import "gobra-direct/viper/deps/sourceoption"
type sourceTerminationPermissionPattern struct{loc ResourceAccess;option sourceoption.Option[Exp]}
func sourceTerminationPermissionCapture(a AccessPredicate)(*sourceTerminationPermissionPattern,bool){
 loc:=a.Loc()
 option,k:=ScopedSourceAccessPermissionOption(a);if !k{return nil,false}
 return &sourceTerminationPermissionPattern{loc,option},true
}
func sourceTerminationPermissionWildcard(a AccessPredicate,p *sourceTerminationPermissionPattern)(AccessPredicate,bool){
 if p==nil{return nil,false}
 switch x:=a.(type){
 case *PredicateAccessPredicate:
    loc,k:=p.loc.(*PredicateAccess);if !k{return nil,false}
    var w Exp=NewWildcardPerm(NoPosition,NoInfo,NoTrafos)
    return ScopedSourceNewPredicateAccessPredicateOption(loc,sourceoption.Some(w),x.Pos(),x.Info(),x.ErrT())
 case *FieldAccessPredicate:
    loc,k:=p.loc.(*FieldAccess);if !k{return nil,false}
    var w Exp=NewWildcardPerm(NoPosition,NoInfo,NoTrafos)
    return ScopedSourceNewFieldAccessPredicateOption(loc,sourceoption.Some(w),x.Pos(),x.Info(),x.ErrT())
 default:return nil,false
 }
}
func sourceTerminationPermissionGuard(a AccessPredicate)(*sourceTerminationPermissionPattern,bool,bool){
 p,k:=sourceTerminationPermissionCapture(a);if !k{return nil,false,false}
 if p.option.IsEmpty(){return p,true,true}
 _,wildcard:=p.option.Get().(*WildcardPerm);return p,!wildcard,true
}
func sourceTerminationRemovePermRuleDefined(n Node)(bool,bool){
 if !sourcePureFunctionNodeOwned(n){return false,false}
 switch x:=n.(type){
 case *Unfold:_,k:=sourceTerminationPermissionCapture(x.Acc());return true,k
 case *Unfolding:acc:=x.Acc();_=x.Body();_,k:=sourceTerminationPermissionCapture(acc);return true,k
 case *PredicateAccessPredicate,*FieldAccessPredicate:
    _,matched,k:=sourceTerminationPermissionGuard(n.(AccessPredicate));return matched,k
 case *Forall:
    opt,k:=sourceQuantifiedPermissionImplies(x);if !k||!opt.IsDefined(){return false,k};i:=opt.Get().implies;_=i.Left();_=i.Right();return true,true
 default:return false,true
 }
}
func sourceTerminationPermissionPositive(p Exp)(Exp,bool){
 none:=NewNoPerm(NoPosition,NoInfo,NoTrafos)
 // Original WildcardPerm=>FullPerm selected Innermost transform.
 rule:=sourcePermissionTransformRule{defined:func(n Node)(bool,bool){_,k:=n.(*WildcardPerm);return k,true},
    apply:func(n Node)(Node,bool){if _,k:=n.(*WildcardPerm);!k{return nil,false};return NewFullPerm(NoPosition,NoInfo,NoTrafos),true}}
 replaced,k:=sourcePermissionRootTransform(p,rule,false);if !k{return nil,false};e,k:=replaced.(Exp);if !k{return nil,false}
 cond:=NewPermLtCmp(none,e,NoPosition,NoInfo,NoTrafos)
 simplified,k:=sourceSimplifySelected(cond,false);if !k{return nil,false};r,k:=simplified.(Exp);return r,k
}
func sourceTerminationRemovePermAccess(x AccessPredicate)(Node,bool){
 pattern,matched,k:=sourceTerminationPermissionGuard(x);if !k||!matched{return nil,false}
 wildcard,k:=sourceTerminationPermissionWildcard(x,pattern);if !k{return nil,false}
 if pattern.option.IsEmpty(){return wildcard,true}
 positive,k:=sourceTerminationPermissionPositive(pattern.option.Get());if !k{return nil,false}
 switch positive.(type){case *TrueLit:return wildcard,true;case *FalseLit:return NewTrueLit(NoPosition,NoInfo,NoTrafos),true}
 return NewImplies(positive,wildcard,x.Pos(),x.Info(),x.ErrT()),true
}
func sourceTerminationRemovePermissionForall(q *Forall,body Exp)(*Forall,bool){
 if ScopedSourceLibraryQuantifierMarked(q){
    o,k:=sourceLibraryQuantifierFields(q);if !k{return nil,false}
    return ScopedSourceNewMixedLibraryForall(o.vars,o.triggers,body,q.Pos(),q.Info(),q.ErrT())
 }
 f,k:=sourceQuantifiedProductFields(q);if !k{return nil,false}
 return sourcePermissionNewForall(f,body,q.Pos(),q.Info(),q.ErrT())
}
func sourceTerminationRemovePermRuleApply(n Node,recurse func(Node)(Node,bool))(Node,bool){
 if !sourcePureFunctionNodeOwned(n)||recurse==nil{return nil,false}
 switch x:=n.(type){
 case *Unfold:
    raw:=x.Acc();pattern,k:=sourceTerminationPermissionCapture(raw);if !k{return nil,false};a,k:=sourceTerminationPermissionWildcard(raw,pattern);if !k{return nil,false}
    acc,k:=a.(*PredicateAccessPredicate);if !k{return nil,false};return NewUnfold(acc,x.Pos(),x.Info(),x.ErrT()),true
 case *Unfolding:
    raw,body:=x.Acc(),x.Body();pattern,k:=sourceTerminationPermissionCapture(raw);if !k{return nil,false};a,k:=sourceTerminationPermissionWildcard(raw,pattern);if !k{return nil,false}
    acc,k:=a.(*PredicateAccessPredicate);if !k{return nil,false};return NewUnfolding(acc,body,x.Pos(),x.Info(),x.ErrT()),true
 case *PredicateAccessPredicate,*FieldAccessPredicate:return sourceTerminationRemovePermAccess(n.(AccessPredicate))
 case *Forall:
    // Original source extractor is invoked again for actual PF apply.
    extracted,k:=sourceQuantifiedPermissionImplies(x);if !k||!extracted.IsDefined(){return nil,false}
    imply:=extracted.Get().implies;lhs,rhs:=imply.Left(),imply.Right()
    transformed,k:=recurse(rhs);if !k{return nil,false};r,k:=transformed.(Exp);if !k{return nil,false}
    var complete Exp
    if i,k:=r.(*Implies);k{
       newLhs,newRhs:=i.Left(),i.Right()
       both:=NewAnd(lhs,newLhs,lhs.Pos(),lhs.Info(),lhs.ErrT())
       complete=NewImplies(both,newRhs,i.Pos(),i.Info(),i.ErrT())
    }else{complete=NewImplies(lhs,r,r.Pos(),r.Info(),r.ErrT())}
    return sourceTerminationRemovePermissionForall(x,complete)
 default:return nil,false
 }
}
