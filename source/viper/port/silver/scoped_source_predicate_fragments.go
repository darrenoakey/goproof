// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Program.scala391–392 and Expressions.scala110–168, actual selected
// source Option fragment branches. No unqualified native fallback.
package silver
import "gobra-direct/viper/deps/sourceoption"
func scopedSourcePredicateFragment(p *Predicate,pure bool)(sourceoption.Option[Exp],bool){
    f,known:=ScopedSourcePredicateFieldsOf(p);if !known{return sourceoption.Option[Exp]{},false}
    if f.Body.IsEmpty(){return sourceoption.None[Exp](),true}
    // Actual body.flatMap returns the callback's Option unchanged.
    return sourcePredicateFragment(f.Body.Get(),pure,make(map[Exp]bool))
}
func sourceFragmentQuantifierCopy(q QuantifiedExp,body Exp)(Exp,bool){
    f,known:=sourceQuantifiedProductFields(q);if !known{return nil,false}
    // Actual copy default vars then triggers, then new body, then
    // repeated metadata. Retain collection family and exact occurrences.
    if f.listMarked{
        vars:=f.variables.values;triggers:=sourceTriggerListValues(f.list)
        var result QuantifiedExp
        switch q.(type){
        case *Forall:result=NewForall(vars,triggers,body,q.Pos(),q.Info(),q.ErrT())
        case *Exists:result=NewExists(vars,triggers,body,q.Pos(),q.Info(),q.ErrT())
        default:return nil,false
        }
        f.body=body
        scope,known:=sourceQuantifiedScope(f.variables,result)
        if !known||!sourceBindRewrittenQuantifierList(result,f,scope){return nil,false}
        return result,true
    }
    var result QuantifiedExp
    switch q.(type){
    case *Forall:result=ScopedSourceNewQuantifierForall(f.variables.values,f.triggers.values,body,q.Pos(),q.Info(),q.ErrT(),f.variables,f.triggers)
    case *Exists:result=ScopedSourceNewQuantifierExists(f.variables.values,f.triggers.values,body,q.Pos(),q.Info(),q.ErrT(),f.variables,f.triggers)
    default:return nil,false
    }
    _,known=sourceQuantifiedProductFields(result)
    return result,known
}
type sourcePredicateFragmentPair struct{left,right sourceoption.Option[Exp]}
func sourcePredicateFragment(e Exp,pure bool,active map[Exp]bool)(sourceoption.Option[Exp],bool){
    var no sourceoption.Option[Exp]
    if !sourcePermissionNodeProductAdmitted(e)||active[e]{return no,false}
    active[e]=true;defer delete(active,e)
    none:=sourceoption.None[Exp]()
    some:=func(x Exp)(sourceoption.Option[Exp],bool){if !sourcePureFunctionNodeOwned(x){return no,false};return sourceoption.Some[Exp](x),true}
    rec:=func(x Exp)(sourceoption.Option[Exp],bool){return sourcePredicateFragment(x,pure,active)}
    one:=func(x Exp,f func(Exp)Exp)(sourceoption.Option[Exp],bool){
        value,known:=rec(x);if !known{return no,false}
        if value.IsEmpty(){return none,true}
        return some(f(value.Get()))
    }
    switch x:=e.(type){
    case AccessPredicate:
        if pure{return none,true};return some(e)
    case *InhaleExhaleExp:
        in,ex:=x.In(),x.Ex()
        left,known:=rec(in);if !known{return no,false}
        if left.IsEmpty(){return none,true}
        a:=left.Get()
        right,known:=rec(ex);if !known{return no,false}
        if right.IsEmpty(){return none,true}
        return some(NewInhaleExhaleExp(a,right.Get(),x.Pos(),x.Info(),x.ErrT()))
    case *Implies:
        left,right:=x.Left(),x.Right()
        return one(right,func(r Exp)Exp{return NewImplies(left,r,x.Pos(),x.Info(),x.ErrT())})
    case *And:
        left,right:=x.Left(),x.Right()
        l,known:=rec(left);if !known{return no,false}
        r,known:=rec(right);if !known{return no,false}
        pair:=&sourcePredicateFragmentPair{l,r}
        if pair.left.IsDefined()&&pair.right.IsDefined(){return some(NewAnd(pair.left.Get(),pair.right.Get(),x.Pos(),x.Info(),x.ErrT()))}
        if pair.left.IsDefined(){return some(pair.left.Get())}
        if pair.right.IsDefined(){return some(pair.right.Get())}
        return none,true
    case *CondExp:
        cond,thn,els:=x.Cond(),x.Thn(),x.Els()
        t,known:=rec(thn);if !known{return no,false}
        f,known:=rec(els);if !known{return no,false}
        pair:=&sourcePredicateFragmentPair{t,f}
        if pair.left.IsDefined()&&pair.right.IsDefined(){return some(NewCondExp(cond,pair.left.Get(),pair.right.Get(),x.Pos(),x.Info(),x.ErrT()))}
        if pair.left.IsDefined(){return some(NewImplies(cond,pair.left.Get(),x.Pos(),x.Info(),x.ErrT()))}
        if pair.right.IsDefined(){return some(NewImplies(NewNot(cond,cond.Pos(),cond.Info(),cond.ErrT()),pair.right.Get(),x.Pos(),x.Info(),x.ErrT()))}
        return none,true
    case *Unfolding:
        acc,body:=x.Acc(),x.Body()
        return one(body,func(b Exp)Exp{return NewUnfolding(acc,b,x.Pos(),x.Info(),x.ErrT())})
    case *Applying:
        wand,body:=x.Wand(),x.Body()
        return one(body,func(b Exp)Exp{return NewApplying(wand,b,x.Pos(),x.Info(),x.ErrT())})
    case *Asserting:
        a,body:=x.A(),x.Body()
        return one(body,func(b Exp)Exp{return NewAsserting(a,b,x.Pos(),x.Info(),x.ErrT())})
    case *Let:
        variable,value,body:=x.Variable(),x.Exp(),x.Body()
        return one(body,func(b Exp)Exp{return NewLet(variable,value,b,x.Pos(),x.Info(),x.ErrT())})
    case *Forall,*Exists:
        q:=e.(QuantifiedExp)
        // Actual extractor has variables/triggers/body; independent copy
        // defaults are demanded only in the matching Some callback.
        fields,known:=sourceQuantifiedProductFields(q);if !known{return no,false}
        body,known:=rec(fields.body);if !known{return no,false}
        if body.IsEmpty(){return none,true}
        copied,known:=sourceFragmentQuantifierCopy(q,body.Get());if !known{return no,false}
        return some(copied)
    case Literal,AbstractLocalVar,BinExp,UnExp,LocationAccess,PermExp,*ForPerm,FuncLikeApp,SeqExp,SetExp,MultisetExp,MapExp:
        if pure{return some(e)};return none,true
    }
    // ExtensionExp and other unknown products remain technical.
    return no,false
}
