// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Simplifier.scala274–295 original BigInt zero/one, AnyPermLiteral
// Option extractor and ratToPerm actual constructors.
package silver
import(
 "math/big"
 "gobra-direct/viper/deps/sourceoption"
)
type sourceSimplifierPermLiteralPair struct{numerator,denominator *big.Int}
func sourceSimplifierPermLiteral(e Exp)(sourceoption.Option[*sourceSimplifierPermLiteralPair],bool){
 no:=sourceoption.None[*sourceSimplifierPermLiteralPair]()
 if !sourcePureFunctionNodeOwned(e)||Simplifier.sourceZero==nil||Simplifier.sourceOne==nil{return no,false}
 switch x:=e.(type){
 case *FullPerm:return sourceoption.Some(&sourceSimplifierPermLiteralPair{Simplifier.sourceOne,Simplifier.sourceOne}),true
 case *NoPerm:return sourceoption.Some(&sourceSimplifierPermLiteralPair{Simplifier.sourceZero,Simplifier.sourceOne}),true
 case *FractionalPerm:
    l,r:=x.Left(),x.Right()
    a,ok:=l.(*IntLit);if !ok{return no,true}
    b,ok:=r.(*IntLit);if !ok{return no,true}
    n,d:=a.I(),b.I();if n==nil||d==nil{return no,false}
    return sourceoption.Some(&sourceSimplifierPermLiteralPair{n,d}),true
 }
 return no,true
}
func sourceSimplifierLiteralPair(a,b Exp)(*sourceSimplifierPermLiteralPair,*sourceSimplifierPermLiteralPair,bool,bool){
 l,known:=sourceSimplifierPermLiteral(a);if !known{return nil,nil,false,false}
 if l.IsEmpty(){return nil,nil,false,true}
 r,known:=sourceSimplifierPermLiteral(b);if !known{return nil,nil,false,false}
 if r.IsEmpty(){return nil,nil,false,true}
 return l.Get(),r.Get(),true,true
}
func sourceSimplifierRational(v *sourceSimplifierPermLiteralPair)*Common_Rational{
 return NewCommon_Rational(v.numerator,v.denominator)
}
func sourceSimplifierRatToPerm(q *Common_Rational,pos Position,info Info,errT ErrorTrafo)Exp{
 if q.Equals(Common_RationalObj.Zero()){return NewNoPerm(pos,info,errT)}
 if q.Equals(Common_RationalObj.One()){return NewFullPerm(pos,info,errT)}
 numerator:=NewIntLit(q.Numerator(),pos,info,errT)
 denominator:=NewIntLit(q.Denominator(),pos,info,errT)
 return NewFractionalPerm(numerator,denominator,pos,info,errT)
}
