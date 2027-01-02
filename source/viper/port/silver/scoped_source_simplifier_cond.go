// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Simplifier.scala92–145 actual conditional and quantifier rules.
package silver
func sourceSimplifierConditional(root Exp,assume bool)(Exp,bool,bool){
 if !sourcePermissionNodeProductAdmitted(root){return nil,false,false}
 switch x:=root.(type){
 case *CondExp:
    c,t,f:=x.Cond(),x.Thn(),x.Els()
    if _,ok:=c.(*TrueLit);ok{return t,true,true}
    if _,ok:=c.(*FalseLit);ok{return f,true,true}
    same,known:=sourcePermissionNodeProductEqual(t,f);if !known{return nil,false,false}
    if same{
        yes,known:=sourceSimplifierKnown(c,assume);if !known{return nil,false,false}
        if yes{yes,known=sourceSimplifierKnown(t,assume);if !known{return nil,false,false};if yes{return t,true,true}}
    }
    if _,ok:=t.(*FalseLit);ok{if _,ok:=f.(*TrueLit);ok{return NewNot(c,root.Pos(),root.Info(),NoTrafos),true,true}}
    if _,ok:=t.(*TrueLit);ok{if _,ok:=f.(*FalseLit);ok{return c,true,true}}
    if _,ok:=t.(*FalseLit);ok{
        not:=NewNot(c,NoPosition,NoInfo,NoTrafos)
        return NewAnd(not,f,root.Pos(),root.Info(),NoTrafos),true,true
    }
    if _,ok:=t.(*TrueLit);ok{
        pure,known:=sourceQuantifiedPure(f);if !known{return nil,false,false}
        if pure{return NewOr(c,f,root.Pos(),root.Info(),NoTrafos),true,true}
        not:=NewNot(c,NoPosition,NoInfo,NoTrafos)
        return NewImplies(not,f,root.Pos(),root.Info(),NoTrafos),true,true
    }
    if _,ok:=f.(*FalseLit);ok{return NewAnd(c,t,root.Pos(),root.Info(),NoTrafos),true,true}
    if _,ok:=f.(*TrueLit);ok{return NewImplies(c,t,root.Pos(),root.Info(),NoTrafos),true,true}
    // Original two independent condition-equality branches, before
    // any cross-branch result equality rewrites.
    if inner,ok:=t.(*CondExp);ok{
        c2,a:=inner.Cond(),inner.Thn()
        same,known:=sourcePermissionNodeProductEqual(c,c2);if !known{return nil,false,false}
        if same{
            equal,known:=sourcePermissionNodeProductEqual(a,f);if !known{return nil,false,false}
            if equal{yes,known:=sourceSimplifierKnown(c,assume);if !known{return nil,false,false};if yes{return a,true,true}}
            return NewCondExp(c,a,f,root.Pos(),root.Info(),NoTrafos),true,true
        }
    }
    if inner,ok:=f.(*CondExp);ok{
        c2,b:=inner.Cond(),inner.Els()
        same,known:=sourcePermissionNodeProductEqual(c,c2);if !known{return nil,false,false}
        if same{
            equal,known:=sourcePermissionNodeProductEqual(t,b);if !known{return nil,false,false}
            if equal{yes,known:=sourceSimplifierKnown(c,assume);if !known{return nil,false,false};if yes{return t,true,true}}
            return NewCondExp(c,t,b,root.Pos(),root.Info(),NoTrafos),true,true
        }
    }
    if inner,ok:=t.(*CondExp);ok{
        c2,a,b:=inner.Cond(),inner.Thn(),inner.Els()
        equal,known:=sourcePermissionNodeProductEqual(a,f);if !known{return nil,false,false}
        if equal{
            not:=NewNot(c2,c2.Pos(),c2.Info(),NoTrafos)
            cond:=NewAnd(c,not,c.Pos(),c.Info(),NoTrafos)
            return NewCondExp(cond,b,a,root.Pos(),root.Info(),NoTrafos),true,true
        }
        // Separate original next pattern guard.
        equal,known=sourcePermissionNodeProductEqual(b,f);if !known{return nil,false,false}
        if equal{
            cond:=NewAnd(c,c2,c.Pos(),c.Info(),NoTrafos)
            return NewCondExp(cond,a,b,root.Pos(),root.Info(),NoTrafos),true,true
        }
    }
    if inner,ok:=f.(*CondExp);ok{
        c2,b,a:=inner.Cond(),inner.Thn(),inner.Els()
        equal,known:=sourcePermissionNodeProductEqual(t,b);if !known{return nil,false,false}
        if equal{
            cond:=NewOr(c,c2,c.Pos(),c.Info(),NoTrafos)
            return NewCondExp(cond,t,a,root.Pos(),root.Info(),NoTrafos),true,true
        }
        equal,known=sourcePermissionNodeProductEqual(t,a);if !known{return nil,false,false}
        if equal{
            not:=NewNot(c2,c2.Pos(),c2.Info(),NoTrafos)
            cond:=NewOr(c,not,c.Pos(),c.Info(),NoTrafos)
            return NewCondExp(cond,t,b,root.Pos(),root.Info(),NoTrafos),true,true
        }
    }
    if inner,ok:=f.(*Implies);ok{
        c2,b:=inner.Left(),inner.Right()
        equal,known:=sourcePermissionNodeProductEqual(t,b);if !known{return nil,false,false}
        if equal{
            cond:=NewOr(c,c2,c.Pos(),c.Info(),NoTrafos)
            return NewImplies(cond,t,root.Pos(),root.Info(),NoTrafos),true,true
        }
    }
    if inner,ok:=t.(*Implies);ok{
        c2,a:=inner.Left(),inner.Right()
        equal,known:=sourcePermissionNodeProductEqual(a,f);if !known{return nil,false,false}
        if equal{
            not:=NewNot(c,c.Pos(),c.Info(),NoTrafos)
            cond:=NewOr(not,c2,c.Pos(),c.Info(),NoTrafos)
            return NewImplies(cond,a,root.Pos(),root.Info(),NoTrafos),true,true
        }
    }
 case *Forall,*Exists:
    q:=root.(QuantifiedExp)
    lit,known:=sourceSimplifierBool(q.Exp());if !known{return nil,false,false}
    if lit.IsDefined(){return BoolLitObj.Apply(lit.Get(),root.Pos(),root.Info(),NoTrafos),true,true}
 }
 return nil,false,true
}
