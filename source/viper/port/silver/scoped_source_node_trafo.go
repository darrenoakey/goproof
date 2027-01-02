// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Ast.scala270–299/331–333 actual selected NodeTrafo and Trafos
// empty error/reason Lists, retained original node Option.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceErrorTrafoFields struct{
    errors sourcewriterlist.List[*sourceErrorPF]
    reasons sourcewriterlist.List[*sourceReasonPF]
    node sourceoption.Option[ErrorNode]
}
type sourceNodeTrafoOwner struct{self *NodeTrafo;fields sourceErrorTrafoFields}
type sourceTrafosOwner struct{self *Trafos;fields sourceErrorTrafoFields}
func sourceTrafoNodeMatches(n sourceoption.Option[ErrorNode],native rt.Option[ErrorNode])bool{
    if !n.Known()||n.IsEmpty()!=native.IsEmpty(){return false}
    if n.IsEmpty(){return true}
    v:=n.Get();return sourcePureFunctionNodeOwned(v)&&native.Get()==v
}
func newSourceNodeTrafo(node ErrorNode)(*NodeTrafo,bool){
    if !sourcePureFunctionNodeOwned(node){return nil,false}
    x:=NewNodeTrafo(node)
    // Original eager val fields in source case class definition order.
    fields:=sourceErrorTrafoFields{sourcewriterlist.Nil[*sourceErrorPF](),sourcewriterlist.Nil[*sourceReasonPF](),sourceoption.Some(node)}
    x.sourceNodeTrafo=&sourceNodeTrafoOwner{x,fields}
    return x,true
}
func sourceSelectedTrafoFields(x ErrorTrafo)(sourceErrorTrafoFields,bool){
    var no sourceErrorTrafoFields
    switch v:=x.(type){
    case *NoTrafosT:
        if v!=NoTrafos{return no,false}
        return sourceErrorTrafoFields{sourcewriterlist.Nil[*sourceErrorPF](),sourcewriterlist.Nil[*sourceReasonPF](),sourceoption.None[ErrorNode]()},true
    case *NodeTrafo:
        if v==nil||v.sourceNodeTrafo==nil{return no,false}
        o:=v.sourceNodeTrafo;f:=o.fields
        if o.self!=v||!f.errors.Known()||!f.errors.IsEmpty()||!f.reasons.Known()||!f.reasons.IsEmpty()||
           !f.node.Known()||f.node.IsEmpty()||f.node.Get()!=v.node||!sourcePureFunctionNodeOwned(v.node){return no,false}
        return f,true
    case *ErrTrafo:
        o,k:=sourceErrTrafoFields(v);if !k{return no,false}
        return sourceErrorTrafoFields{o.eTransformations,o.rTransformations,o.nTransformations},true
    case *ReTrafo:
        o,k:=sourceReTrafoFields(v);if !k{return no,false}
        return sourceErrorTrafoFields{o.eTransformations,o.rTransformations,o.nTransformations},true
    case *Trafos:
        if v==nil||v.sourceTrafos==nil{return no,false}
        o:=v.sourceTrafos;f:=o.fields
        if o.self!=v||!sourceErrorTrafoListsKnown(f)||
           len(v.error_)!=0||len(v.reason)!=0||!sourceTrafoNodeMatches(f.node,v.node){return no,false}
        return f,true
    default:return no,false
    }
}
func newSourceTrafos(f sourceErrorTrafoFields)(*Trafos,bool){
    if !sourceErrorTrafoListsKnown(f)||!f.node.Known(){return nil,false}
    node:=rt.None[ErrorNode]()
    if f.node.IsDefined(){v:=f.node.Get();if !sourcePureFunctionNodeOwned(v){return nil,false};node=rt.Some(v)}
    x:=NewTrafos(nil,nil,node)
    x.sourceTrafos=&sourceTrafosOwner{x,f}
    _,known:=sourceSelectedTrafoFields(x);return x,known
}
func sourceSelectedTrafoPlus(left,right ErrorTrafo)(*Trafos,bool){
    l,k:=sourceSelectedTrafoFields(left);if !k{return nil,false}
    r,k:=sourceSelectedTrafoFields(right);if !k{return nil,false}
    // Original Trafos(eTransformations ++ t.eTransformations,
    // rTransformations ++ t.rTransformations, if (t.nTransformations
    // .isDefined) t.nTransformations else nTransformations).
    errors:=sourcewriterlist.Concat(l.errors,r.errors)
    l,k=sourceSelectedTrafoFields(left);if !k{return nil,false}
    r,k=sourceSelectedTrafoFields(right);if !k{return nil,false}
    reasons:=sourcewriterlist.Concat(l.reasons,r.reasons)
    r,k=sourceSelectedTrafoFields(right);if !k{return nil,false}
    var node sourceoption.Option[ErrorNode]
    if r.node.IsDefined(){
        // Independent repeated original getter of selected right.
        repeated,k:=sourceSelectedTrafoFields(right);if !k{return nil,false};node=repeated.node
    }else{
        repeated,k:=sourceSelectedTrafoFields(left);if !k{return nil,false};node=repeated.node
    }
    return newSourceTrafos(sourceErrorTrafoFields{errors,reasons,node})
}

func sourceErrorTrafoListsKnown(f sourceErrorTrafoFields)bool{
    if !f.errors.Known()||!f.reasons.Known(){return false}
    return sourcewriterlist.Forall(f.errors,sourceErrorPFKnown)&&sourcewriterlist.Forall(f.reasons,sourceReasonPFKnown)
}
func sourceErrorTrafoMarked(x ErrorTrafo)bool{
 switch v:=x.(type){
 case *ErrTrafo:return v!=nil&&v.sourceOwner!=nil
 case *ReTrafo:return v!=nil&&v.sourceOwner!=nil
 case *NodeTrafo:return v!=nil&&v.sourceNodeTrafo!=nil
 case *Trafos:return v!=nil&&v.sourceTrafos!=nil
 }
 return false
}
func sourceErrorTrafoPair(first,second ErrorTrafo)(ErrorTrafo,bool){
 if _,k:=sourceSelectedTrafoFields(first);!k{return nil,false}
 if first==NoTrafos{if _,k:=sourceSelectedTrafoFields(second);!k{return nil,false};return second,true}
 if _,k:=sourceSelectedTrafoFields(second);!k{return nil,false}
 if second==NoTrafos{return first,true}
 return sourceSelectedTrafoPlus(first,second)
}
