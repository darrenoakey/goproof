// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala35 actual selected field inverse equalities.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceInverseSeqLength[A any](s SourceDomainSeq[A])(int,bool){
 if !s.known(){return 0,false}
 if s.list.Known(){return s.list.Len(),true}
 return s.vector.Len(),true
}
func sourceInverseSeqIndex[A any](s SourceDomainSeq[A],index int)(A,bool){
 var no A
 if !s.known()||index<0{return no,false}
 if s.list.Known(){
    a:=s.list
    for j:=0;j<index;j++{if a.IsEmpty(){return no,false};a=sourcewriterlist.DropOne(a)}
    if a.IsEmpty(){return no,false}
    return sourcewriterlist.Head(a),true
 }
 if index>=s.vector.Len(){return no,false}
 return s.vector.At(index),true
}
func sourceInverseFieldEqualities(p *sourceInverseFieldPrefix)(Exp,bool){
 if p==nil||p.acc==nil{return nil,false}
 // Original Range construction receiver demands invs.length before
 // the fresh foldLeft initial true expression.
 count,known:=sourceInverseSeqLength(p.invs);if !known{return nil,false}
 var result Exp=NewTrueLit(NoPosition,NoInfo,NoTrafos)
 for i:=0;i<count;i++{
    inv,known:=sourceInverseSeqIndex(p.invs,i);if !known{return nil,false}
    loc,ok:=p.acc.Loc().(*FieldAccess);if !ok||loc==nil||loc.Self()!=loc{return nil,false}
    receiver:=loc.Rcv()
    args:=sourcewriterlist.Cons[Exp](receiver,sourcewriterlist.Nil[Exp]())
    types:=ScopedSourceEmptyDomainMapN()
    app,known:=ScopedSourceDomainAppMapNApply(inv,SourceDomainSeqList(args),types,p.pos,p.info,p.errT)
    if !known{return nil,false}
    v,known:=sourceInverseSeqIndex(p.qvars,i);if !known||v==nil||v.Self()!=v{return nil,false}
    ref:=v.LocalVar()
    eq:=NewEqCmp(app,ref,p.pos,p.info,p.errT)
    result=NewAnd(result,eq,p.pos,p.info,p.errT)
 }
 return result,true
}
