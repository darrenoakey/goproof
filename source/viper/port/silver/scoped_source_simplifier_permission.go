// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Simplifier.scala150–218 actual selected ordered permission rules.
package silver
type sourceSimplifierPermConditional struct{condition,thn,els Exp;t,f *sourceSimplifierPermLiteralPair}
func sourceSimplifierPermCond(e Exp)(*sourceSimplifierPermConditional,bool,bool){
 cond,ok:=e.(*CondExp);if !ok{return nil,false,true}
 condition,thn,els:=cond.Cond(),cond.Thn(),cond.Els()
 a,known:=sourceSimplifierPermLiteral(thn);if !known{return nil,false,false}
 if a.IsEmpty(){return nil,false,true}
 b,known:=sourceSimplifierPermLiteral(els);if !known{return nil,false,false}
 if b.IsEmpty(){return nil,false,true}
 return &sourceSimplifierPermConditional{condition,thn,els,a.Get(),b.Get()},true,true
}
func sourceSimplifierPermission(root Exp,assume bool)(Exp,bool,bool){
 if !sourcePermissionNodeProductAdmitted(root){return nil,false,false}
 switch x:=root.(type){
 case *PermMinus:
    if inner,ok:=x.Exp().(*PermMinus);ok{return inner.Exp(),true,true}
 case *PermMul:
    l,r:=x.Left(),x.Right()
    if _,ok:=r.(*FullPerm);ok{return l,true,true}
    if _,ok:=l.(*FullPerm);ok{return r,true,true}
    a,b,matched,known:=sourceSimplifierLiteralPair(l,r);if !known{return nil,false,false}
    if matched{
        q:=sourceSimplifierRational(a).Times(sourceSimplifierRational(b))
        n:=NewIntLit(q.Numerator(),root.Pos(),root.Info(),NoTrafos)
        d:=NewIntLit(q.Denominator(),root.Pos(),root.Info(),NoTrafos)
        return NewFractionalPerm(n,d,root.Pos(),root.Info(),NoTrafos),true,true
    }
    if np,ok:=r.(*NoPerm);ok{yes,known:=sourceSimplifierKnown(l,assume);if !known{return nil,false,false};if yes{return np,true,true}}
    if np,ok:=l.(*NoPerm);ok{yes,known:=sourceSimplifierKnown(r,assume);if !known{return nil,false,false};if yes{return np,true,true}}
    if wc,ok:=l.(*WildcardPerm);ok{yes,known:=sourceSimplifierKnown(r,assume);if !known{return nil,false,false};if yes{return wc,true,true}}
    if wc,ok:=r.(*WildcardPerm);ok{yes,known:=sourceSimplifierKnown(l,assume);if !known{return nil,false,false};if yes{return wc,true,true}}
 case *PermGeCmp,*PermLeCmp,*PermGtCmp,*PermLtCmp:
    binary:=root.(BinExp);a,b:=binary.Left(),binary.Right()
    equal,known:=sourcePermissionNodeProductEqual(a,b);if !known{return nil,false,false}
    if equal{
        yes,known:=sourceSimplifierKnown(a,assume);if !known{return nil,false,false}
        if yes{
            switch root.(type){case *PermGeCmp,*PermLeCmp:return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true;default:return NewFalseLit(root.Pos(),root.Info(),NoTrafos),true,true}
        }
    }
    l,r,matched,known:=sourceSimplifierLiteralPair(a,b);if !known{return nil,false,false}
    if matched{
        left,right:=sourceSimplifierRational(l),sourceSimplifierRational(r)
        cmp:=left.Compare(right)
        var value bool
        switch root.(type){case *PermGeCmp:value=cmp>=0;case *PermLeCmp:value=cmp<=0;case *PermGtCmp:value=cmp>0;case *PermLtCmp:value=cmp<0}
        return BoolLitObj.Apply(value,root.Pos(),root.Info(),NoTrafos),true,true
    }
    if _,ok:=root.(*PermLeCmp);ok{if _,ok:=a.(*NoPerm);ok{if _,ok:=b.(*WildcardPerm);ok{return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true}}}
 case *EqCmp,*NeCmp:
    binary:=root.(BinExp);a,b:=binary.Left(),binary.Right()
    l,r,matched,known:=sourceSimplifierLiteralPair(a,b);if !known{return nil,false,false}
    if matched{
        equal:=sourceSimplifierRational(l).Equals(sourceSimplifierRational(r))
        if _,ok:=root.(*NeCmp);ok{equal=!equal}
        return BoolLitObj.Apply(equal,root.Pos(),root.Info(),NoTrafos),true,true
    }
    if _,ok:=root.(*NeCmp);ok{if _,ok:=a.(*WildcardPerm);ok{if _,ok:=b.(*NoPerm);ok{return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true}}}
 case *DebugPermMin:
    l,r:=x.Left(),x.Right()
    a,b,matched,known:=sourceSimplifierLiteralPair(l,r);if !known{return nil,false,false}
    if matched{if sourceSimplifierRational(a).Compare(sourceSimplifierRational(b))<0{return l,true,true};return r,true,true}
    if _,ok:=l.(*NoPerm);ok{yes,known:=sourceSimplifierKnown(r,assume);if !known{return nil,false,false};if yes{return NewNoPerm(NoPosition,NoInfo,NoTrafos),true,true}}
    if _,ok:=r.(*NoPerm);ok{yes,known:=sourceSimplifierKnown(l,assume);if !known{return nil,false,false};if yes{return NewNoPerm(NoPosition,NoInfo,NoTrafos),true,true}}
    left,known:=sourceSimplifierPermLiteral(l);if !known{return nil,false,false}
    if left.IsDefined(){
        cond,matched,known:=sourceSimplifierPermCond(r);if !known{return nil,false,false}
        if matched{
            thn,els:=cond.thn,cond.els
            if sourceSimplifierRational(left.Get()).Compare(sourceSimplifierRational(cond.t))<0{thn=l}
            if sourceSimplifierRational(left.Get()).Compare(sourceSimplifierRational(cond.f))<0{els=l}
            return NewCondExp(cond.condition,thn,els,root.Pos(),root.Info(),NoTrafos),true,true
        }
    }
    cond,matched,known:=sourceSimplifierPermCond(l);if !known{return nil,false,false}
    if matched{
        right,known:=sourceSimplifierPermLiteral(r);if !known{return nil,false,false}
        if right.IsDefined(){
            thn,els:=cond.thn,cond.els
            if sourceSimplifierRational(right.Get()).Compare(sourceSimplifierRational(cond.t))<0{thn=r}
            if sourceSimplifierRational(right.Get()).Compare(sourceSimplifierRational(cond.f))<0{els=r}
            return NewCondExp(cond.condition,thn,els,root.Pos(),root.Info(),NoTrafos),true,true
        }
    }
 case *PermSub,*PermAdd:
    binary:=root.(BinExp);l,r:=binary.Left(),binary.Right()
    a,b,matched,known:=sourceSimplifierLiteralPair(l,r);if !known{return nil,false,false}
    if matched{
        left,right:=sourceSimplifierRational(a),sourceSimplifierRational(b)
        var q *Common_Rational
        if _,ok:=root.(*PermSub);ok{q=left.Minus(right)}else{q=left.Plus(right)}
        return sourceSimplifierRatToPerm(q,root.Pos(),root.Info(),root.ErrT()),true,true
    }
    if _,ok:=root.(*PermAdd);ok{
        if _,ok:=l.(*NoPerm);ok{return r,true,true}
        if _,ok:=r.(*NoPerm);ok{return l,true,true}
    }else{
        if _,ok:=r.(*NoPerm);ok{return l,true,true}
        if _,ok:=r.(*NoPerm);ok{return l,true,true}
        left,known:=sourceSimplifierPermLiteral(l);if !known{return nil,false,false}
        if left.IsDefined(){
            cond,matched,known:=sourceSimplifierPermCond(r);if !known{return nil,false,false}
            if matched{
                thn:=sourceSimplifierRatToPerm(sourceSimplifierRational(left.Get()).Minus(sourceSimplifierRational(cond.t)),root.Pos(),root.Info(),NoTrafos)
                els:=sourceSimplifierRatToPerm(sourceSimplifierRational(left.Get()).Minus(sourceSimplifierRational(cond.f)),root.Pos(),root.Info(),NoTrafos)
                return NewCondExp(cond.condition,thn,els,root.Pos(),root.Info(),NoTrafos),true,true
            }
        }
        cond,matched,known:=sourceSimplifierPermCond(l);if !known{return nil,false,false}
        if matched{
            right,known:=sourceSimplifierPermLiteral(r);if !known{return nil,false,false}
            if right.IsDefined(){
                thn:=sourceSimplifierRatToPerm(sourceSimplifierRational(cond.t).Minus(sourceSimplifierRational(right.Get())),root.Pos(),root.Info(),NoTrafos)
                els:=sourceSimplifierRatToPerm(sourceSimplifierRational(cond.f).Minus(sourceSimplifierRational(right.Get())),root.Pos(),root.Info(),NoTrafos)
                return NewCondExp(cond.condition,thn,els,root.Pos(),root.Info(),NoTrafos),true,true
            }
        }
    }
 }
 return nil,false,true
}
