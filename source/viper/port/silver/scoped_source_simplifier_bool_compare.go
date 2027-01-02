// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Simplifier.scala35–90 actual selected boolean/comparison prefix,
// later permission-literal cases remain independently dispatched.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceSimplifierBool(e Exp)(sourceoption.Option[bool],bool){
 if x,ok:=e.(BoolLit);ok{
    if !sourcePureFunctionNodeOwned(x){return sourceoption.None[bool](),false}
    return sourceoption.Some(x.Value()),true
 }
 return sourceoption.None[bool](),true
}
func sourceSimplifierKnown(e Exp,assume bool)(bool,bool){
 if assume{return true,true}
 return sourceKnownWellDefinedNone(e,make(map[Exp]bool))
}
func sourceSimplifierBooleanPrefix(root Exp,assume bool)(Exp,bool,bool){
 if !sourcePermissionNodeProductAdmitted(root){return nil,false,false}
 switch x:=root.(type){
 case *Not:
    operand:=x.Exp()
    lit,known:=sourceSimplifierBool(operand);if !known{return nil,false,false}
    if lit.IsDefined(){return BoolLitObj.Apply(!lit.Get(),root.Pos(),root.Info(),NoTrafos),true,true}
    switch a:=operand.(type){
    case *Not:return a.Exp(),true,true
    case *EqCmp:return NewNeCmp(a.Left(),a.Right(),root.Pos(),root.Info(),NoTrafos),true,true
    case *NeCmp:return NewEqCmp(a.Left(),a.Right(),root.Pos(),root.Info(),NoTrafos),true,true
    case *GtCmp:return NewLeCmp(a.Left(),a.Right(),root.Pos(),root.Info(),NoTrafos),true,true
    case *GeCmp:return NewLtCmp(a.Left(),a.Right(),root.Pos(),root.Info(),NoTrafos),true,true
    case *LtCmp:return NewGeCmp(a.Left(),a.Right(),root.Pos(),root.Info(),NoTrafos),true,true
    case *LeCmp:return NewGtCmp(a.Left(),a.Right(),root.Pos(),root.Info(),NoTrafos),true,true
    }
 case *And:
    l,r:=x.Left(),x.Right()
    if _,ok:=l.(*TrueLit);ok{return r,true,true}
    if _,ok:=r.(*TrueLit);ok{return l,true,true}
    if _,ok:=l.(*FalseLit);ok{return NewFalseLit(root.Pos(),root.Info(),NoTrafos),true,true}
    if _,ok:=r.(*FalseLit);ok{return NewFalseLit(root.Pos(),root.Info(),NoTrafos),true,true}
    if a,ok:=l.(*FieldAccessPredicate);ok{
        loc1,known:=sourceAssumeFieldLoc(a);if !known{return nil,false,false}
        perm1,known:=ScopedSourceAccessPermissionOption(a);if !known{return nil,false,false}
        if perm1.IsDefined(){
            p1:=perm1.Get()
            if b,ok:=r.(*FieldAccessPredicate);ok{
                loc2,known:=sourceAssumeFieldLoc(b);if !known{return nil,false,false}
                perm2,known:=ScopedSourceAccessPermissionOption(b);if !known{return nil,false,false}
                if perm2.IsDefined(){
                    p2:=perm2.Get()
                    same,known:=sourcePermissionNodeProductEqual(loc1,loc2);if !known{return nil,false,false}
                    if same{
                        p:=NewPermAdd(p1,p2,p1.Pos(),p1.Info(),NoTrafos)
                        option:=sourceoption.Some[Exp](p)
                        result,known:=ScopedSourceNewFieldAccessPredicateOption(loc1,option,a.Pos(),a.Info(),NoTrafos)
                        return result,known,known
                    }
                }
            }
        }
    }
 case *Or:
    l,r:=x.Left(),x.Right()
    if _,ok:=l.(*FalseLit);ok{return r,true,true}
    if _,ok:=r.(*FalseLit);ok{return l,true,true}
    if _,ok:=l.(*TrueLit);ok{return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true}
    if _,ok:=r.(*TrueLit);ok{return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true}
 case *Implies:
    l,r:=x.Left(),x.Right()
    if _,ok:=l.(*FalseLit);ok{return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true}
    if tl,ok:=r.(*TrueLit);ok{yes,known:=sourceSimplifierKnown(l,assume);if !known{return nil,false,false};if yes{return tl,true,true}}
    if _,ok:=l.(*TrueLit);ok{return r,true,true}
    if _,ok:=l.(*FalseLit);ok{return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true}
    if inner,ok:=r.(*Implies);ok{
        il,ir:=inner.Left(),inner.Right()
        same,known:=sourcePermissionNodeProductEqual(l,il);if !known{return nil,false,false}
        if same{return inner,true,true}
        both:=NewAnd(l,il,NoPosition,NoInfo,NoTrafos)
        return NewImplies(both,ir,root.Pos(),root.Info(),NoTrafos),true,true
    }
 case *EqCmp:
    l,r:=x.Left(),x.Right()
    same,known:=sourcePermissionNodeProductEqual(l,r);if !known{return nil,false,false}
    if same{yes,known:=sourceSimplifierKnown(l,assume);if !known{return nil,false,false};if yes{return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true}}
    a,known:=sourceSimplifierBool(l);if !known{return nil,false,false}
    if a.IsDefined(){b,known:=sourceSimplifierBool(r);if !known{return nil,false,false};if b.IsDefined(){return BoolLitObj.Apply(a.Get()==b.Get(),root.Pos(),root.Info(),NoTrafos),true,true}}
    if _,ok:=l.(*FalseLit);ok{return NewNot(r,root.Pos(),root.Info(),NoTrafos),true,true}
    if _,ok:=r.(*FalseLit);ok{return NewNot(l,root.Pos(),root.Info(),NoTrafos),true,true}
    if _,ok:=l.(*TrueLit);ok{return r,true,true}
    if _,ok:=r.(*TrueLit);ok{return l,true,true}
    if a,ok:=l.(*IntLit);ok{if b,ok:=r.(*IntLit);ok{l,r:=a.I(),b.I();if l==nil||r==nil{return nil,false,false};return BoolLitObj.Apply(l.Cmp(r)==0,root.Pos(),root.Info(),NoTrafos),true,true}}
    if _,ok:=l.(*NullLit);ok{if _,ok:=r.(*NullLit);ok{return NewTrueLit(root.Pos(),root.Info(),NoTrafos),true,true}}
 case *NeCmp:
    l,r:=x.Left(),x.Right()
    a,known:=sourceSimplifierBool(l);if !known{return nil,false,false}
    if a.IsDefined(){b,known:=sourceSimplifierBool(r);if !known{return nil,false,false};if b.IsDefined(){return BoolLitObj.Apply(a.Get()!=b.Get(),root.Pos(),root.Info(),NoTrafos),true,true}}
    if _,ok:=l.(*FalseLit);ok{return r,true,true}
    if _,ok:=r.(*FalseLit);ok{return l,true,true}
    if _,ok:=l.(*TrueLit);ok{return NewNot(r,root.Pos(),root.Info(),NoTrafos),true,true}
    if _,ok:=r.(*TrueLit);ok{return NewNot(l,root.Pos(),root.Info(),NoTrafos),true,true}
    if a,ok:=l.(*IntLit);ok{if b,ok:=r.(*IntLit);ok{l,r:=a.I(),b.I();if l==nil||r==nil{return nil,false,false};return BoolLitObj.Apply(l.Cmp(r)!=0,root.Pos(),root.Info(),NoTrafos),true,true}}
    if _,ok:=l.(*NullLit);ok{if _,ok:=r.(*NullLit);ok{return NewFalseLit(root.Pos(),root.Info(),NoTrafos),true,true}}
    same,known:=sourcePermissionNodeProductEqual(l,r);if !known{return nil,false,false}
    if same{yes,known:=sourceSimplifierKnown(l,assume);if !known{return nil,false,false};if yes{return NewFalseLit(root.Pos(),root.Info(),NoTrafos),true,true}}
 }
 return nil,false,true
}
