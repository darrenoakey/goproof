// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Simplifier.scala147–148 and 219–242 original integer simplifications.
package silver
import "math/big"
func sourceSimplifierIntMinus(root Exp)(Exp,bool,bool){
 if !sourcePermissionNodeProductAdmitted(root){return nil,false,false}
 x,ok:=root.(*Minus);if !ok{return nil,false,true}
 operand:=x.Exp()
 if literal,ok:=operand.(*IntLit);ok{
    n:=literal.I();if n==nil{return nil,false,false}
    return NewIntLit(new(big.Int).Neg(n),root.Pos(),root.Info(),NoTrafos),true,true
 }
 if inner,ok:=operand.(*Minus);ok{return inner.Exp(),true,true}
 return nil,false,true
}
func sourceSimplifierIntBinary(root Exp)(Exp,bool,bool){
 if !sourcePermissionNodeProductAdmitted(root){return nil,false,false}
 switch root.(type){case *GeCmp,*GtCmp,*LeCmp,*LtCmp,*Add,*Sub,*Mul,*Div,*Mod:default:return nil,false,true}
 binary:=root.(BinExp)
 l,r:=binary.Left(),binary.Right()
 a,ok:=l.(*IntLit);if !ok{return nil,false,true}
 b,ok:=r.(*IntLit);if !ok{return nil,false,true}
 left,right:=a.I(),b.I();if left==nil||right==nil{return nil,false,false}
 switch root.(type){
 case *GeCmp:return BoolLitObj.Apply(left.Cmp(right)>=0,root.Pos(),root.Info(),NoTrafos),true,true
 case *GtCmp:return BoolLitObj.Apply(left.Cmp(right)>0,root.Pos(),root.Info(),NoTrafos),true,true
 case *LeCmp:return BoolLitObj.Apply(left.Cmp(right)<=0,root.Pos(),root.Info(),NoTrafos),true,true
 case *LtCmp:return BoolLitObj.Apply(left.Cmp(right)<0,root.Pos(),root.Info(),NoTrafos),true,true
 case *Add:return NewIntLit(new(big.Int).Add(left,right),root.Pos(),root.Info(),NoTrafos),true,true
 case *Sub:return NewIntLit(new(big.Int).Sub(left,right),root.Pos(),root.Info(),NoTrafos),true,true
 case *Mul:return NewIntLit(new(big.Int).Mul(left,right),root.Pos(),root.Info(),NoTrafos),true,true
 case *Div:
    if left.Cmp(Simplifier.sourceZero)>=0&&right.Cmp(Simplifier.sourceZero)>0{
        return NewIntLit(new(big.Int).Quo(left,right),root.Pos(),root.Info(),NoTrafos),true,true
    }
 case *Mod:
    if left.Cmp(Simplifier.sourceZero)>=0&&right.Cmp(Simplifier.sourceZero)>0{
        return NewIntLit(new(big.Int).Rem(left,right),root.Pos(),root.Info(),NoTrafos),true,true
    }
 }
 return nil,false,true
}
