// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala61–63 actual predicate inverse substitution and conjunction.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/deps/scalachamp"
)
func sourceInverseReplaceLocalMap(e Exp,m scalachamp.Map[*LocalVar,*DomainFuncApp])(Exp,bool){
 // Actual Ast.replace(Map) original isEmpty bypasses Strategy.
 if m.Len()==0{return e,true}
 rule:=sourcePermissionTransformRule{
    defined:func(n Node)(bool,bool){
        // Actual ClassTag[LocalVar] extractor before contains.
        v,ok:=n.(*LocalVar);if !ok{return false,true}
        return m.Contains(v)
    },
    apply:func(n Node)(Node,bool){
        v,ok:=n.(*LocalVar);if !ok{return nil,false}
        same,known:=m.Contains(v);if !known||!same{return nil,false}
        value,present,known:=m.Get(v);return value,known&&present
    },
 }
 n,known:=sourcePermissionRootTransform(e,rule,false);if !known{return nil,false}
 out,ok:=n.(Exp);return out,ok
}
func sourceInversePredicateInvArgs1(p *sourceInversePredicatePrefix,m scalachamp.Map[*LocalVar,*DomainFuncApp])(SourceDomainSeq[Exp],bool){
 var no SourceDomainSeq[Exp]
 args,known:=sourceInversePredicateActualArgs(p);if !known{return no,false}
 indexed,known:=sourceInverseZipWithIndex(args);if !known{return no,false}
 return sourceLibrarySeqMap(indexed,func(v *sourceInverseIndexed[Exp])(Exp,bool){
    if v==nil{return nil,false}
    actual,known:=sourceInverseReplaceLocalMap(v.value,m);if !known{return nil,false}
    formal,known:=sourceInverseSeqIndex(p.args,int(v.index));if !known||formal==nil||formal.Self()!=formal{return nil,false}
    return NewEqCmp(actual,formal.LocalVar(),p.pos,p.info,p.errT),true
 })
}
func sourceInverseArgsConjunction(v SourceDomainSeq[Exp],pos Position,info Info,errT ErrorTrafo)(Exp,bool){
 if !v.known(){return nil,false}
 // Actual tail receiver demand before head, then original foldLeft.
 if v.list.Known(){
    if v.list.IsEmpty(){return nil,false}
    tail:=sourcewriterlist.DropOne(v.list)
    result:=sourcewriterlist.Head(v.list)
    tail.Each(func(e Exp){result=NewAnd(result,e,pos,info,errT)})
    return result,true
 }
 tail,known:=sourcewritervec.Tail(v.vector);if !known{return nil,false}
 result:=v.vector.At(0)
 for i:=0;i<tail.Len();i++{result=NewAnd(result,tail.At(i),pos,info,errT)}
 return result,true
}
