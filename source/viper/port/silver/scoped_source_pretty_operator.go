// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala430–459/927–957 actual bracket algorithm,
// original deferred fixity getters and selected source operators.
package silver
type sourcePrettyFixitySide struct{fixity Fixity;side Associativity}
func sourcePrettyFixityKnown(f Fixity)bool{
    switch x:=f.(type){
    case *PrefixT:return x==Prefix
    case *PostfixT:return x==Postfix
    case *Infix:
        if x==nil||x.Self()!=x{return false}
        a:=x.Assoc()
        return a==LeftAssociative||a==RightAssociative||a==NonAssociative
    default:return false
    }
}
func sourcePrettyFixityEqual(a,b Fixity)(bool,bool){
    if !sourcePrettyFixityKnown(a)||!sourcePrettyFixityKnown(b){return false,false}
    if a==b{return true,true}
    x,ok:=a.(*Infix);if !ok{return false,true}
    y,ok:=b.(*Infix);if !ok{return false,true}
    return x.Assoc()==y.Assoc(),true
}
func sourcePrettyNoParens(inner,outer PrettyOperatorExpression,side Associativity)(bool,bool){
    a,ok:=inner.(Exp);if !ok||!sourceParsedProductAdmitted(a){return false,false}
    b,ok:=outer.(Exp);if !ok||!sourceParsedProductAdmitted(b){return false,false}
    pi:=inner.Priority()
    po:=outer.Priority()
    // Original lazy fi/fo: neither demanded on priority short-circuit.
    if pi>po{return true,true}
    fi:=inner.Fixity()
    if !sourcePrettyFixityKnown(fi){return false,false}
    pair:=&sourcePrettyFixitySide{fi,side}
    if pair.fixity==Postfix&&pair.side==LeftAssociative{return true,true}
    if pair.fixity==Prefix&&pair.side==RightAssociative{return true,true}
    if infix,ok:=pair.fixity.(*Infix);ok{
        assoc:=infix.Assoc()
        if assoc==LeftAssociative&&pair.side==LeftAssociative{
            if pi!=po{return false,true}
            fo:=outer.Fixity()
            return sourcePrettyFixityEqual(fo,NewInfix(LeftAssociative))
        }
        if assoc==RightAssociative&&pair.side==RightAssociative{
            if pi!=po{return false,true}
            fo:=outer.Fixity()
            return sourcePrettyFixityEqual(fo,NewInfix(RightAssociative))
        }
    }
    if pair.side==NonAssociative{return sourcePrettyFixityEqual(fi,outer.Fixity())}
    if pair.side!=LeftAssociative&&pair.side!=RightAssociative{return false,false}
    return false,true
}
func sourcePrettyBracket(inner,outer PrettyOperatorExpression,side Associativity,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
    arg,ok:=inner.(Exp);if !ok{return nil,false}
    d,k:=show(arg);if !k{return nil,false}
    no,k:=sourcePrettyNoParens(inner,outer,side);if !k{return nil,false}
    if no{return d,true}
    return sourcePrettyParens(d),true
}
func sourcePrettyBinary(b PrettyBinaryExpression,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
    l:=b.Left()
    var ld *sourcePrettyDoc
    var k bool
    if op,ok:=l.(PrettyOperatorExpression);ok{ld,k=sourcePrettyBracket(op,b,LeftAssociative,show)}else{ld,k=show(l)}
    if !k{return nil,false}
    r:=b.Right()
    var rd *sourcePrettyDoc
    if op,ok:=r.(PrettyOperatorExpression);ok{rd,k=sourcePrettyBracket(op,b,RightAssociative,show)}else{rd,k=show(r)}
    if !k{return nil,false}
    return sourcePrettyGroup(sourcePrettyBreak(sourcePrettySpaced(ld,sourcePrettyText(b.Op())),rd)),true
}
func sourcePrettyUnary(u PrettyUnaryExpression,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
    arg:=u.Exp2()
    var ed *sourcePrettyDoc
    var k bool
    if op,ok:=arg.(PrettyOperatorExpression);ok{
        ed,k=sourcePrettyBracket(op,u,NonAssociative,show)
    }else{
        // Original independent repeated u.exp in nonoperator branch.
        repeated,ok:=u.Exp2().(Exp);if !ok{return nil,false}
        ed,k=show(repeated)
    }
    if !k{return nil,false}
    fixity:=u.Fixity()
    same,k:=sourcePrettyFixityEqual(fixity,Prefix);if !k{return nil,false}
    if same{return sourcePrettyConcat(sourcePrettyText(u.Op()),ed),true}
    return sourcePrettyConcat(ed,sourcePrettyText(u.Op())),true
}
func sourcePrettyOperatorExp(e Exp,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool,bool){
    // Original explicit DebugPermMin case before generic binary.
    if x,ok:=e.(*DebugPermMin);ok{
        left,right:=x.Left(),x.Right()
        prefix:=sourcePrettyText("min")
        a,k:=show(left);if !k{return nil,true,false}
        ld:=sourcePrettyConcat(a,sourcePrettyText(","))
        b,k:=show(right);if !k{return nil,true,false}
        return sourcePrettyConcat(prefix,sourcePrettyParens(sourcePrettySpaced(ld,b))),true,true
    }
    switch x:=e.(type){
    case PrettyUnaryExpression:v,k:=sourcePrettyUnary(x,show);return v,true,k
    case PrettyBinaryExpression:v,k:=sourcePrettyBinary(x,show);return v,true,k
    }
    return nil,false,true
}
