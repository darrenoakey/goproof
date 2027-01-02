// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationASTExtension.scala56–65/82–89/106–110 actual
// lazy prettyPrint using qualified original PrettyPrinter primitives.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
func sourceDecreasesPrettyFields(x DecreasesClause)(SourceDomainSeq[Exp],sourceoption.Option[Exp],*rt.Lazy[any],**sourcePrettyDoc,bool){
 var no SourceDomainSeq[Exp];var noCond sourceoption.Option[Exp]
 if w,k:=x.(*DecreasesWildcard);k&&w.sourceGlobalWildcard!=nil{
   if !sourceGlobalWildcardKnown(w){return no,noCond,nil,nil,false}
   o:=w.sourceGlobalWildcard
   return no,o.condition,&w.prettyPrint,&o.prettyDoc,true
 }
 o,k:=sourceDecreasesFields(x);if !k{return no,noCond,nil,nil,false}
 switch v:=x.(type){
 case *DecreasesTuple:return o.tuple,o.cond,&v.prettyPrint,&o.prettyDoc,true
 case *DecreasesWildcard:return no,o.cond,&v.prettyPrint,&o.prettyDoc,true
 case *DecreasesStar:return no,o.cond,&v.prettyPrint,&o.prettyDoc,true
 }
 return no,noCond,nil,nil,false
}
func sourceDecreasesPrettyDoc(x DecreasesClause,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
 tuple,cond,cell,retained,k:=sourceDecreasesPrettyFields(x);if !k||show==nil{return nil,false}
 raw,k:=cell.GetQualified(func()(any,bool){
   var result *sourcePrettyDoc
   condDoc:=func()(*sourcePrettyDoc,bool){
     if cond.IsEmpty(){return sourcePrettyNilDoc,true}
     prefix:=sourcePrettyConcat(sourcePrettySpace(),sourcePrettyText("if"))
     d,k:=show(cond.Get());if !k{return nil,false}
     return sourcePrettySpaced(prefix,d),true
   }
   switch x.(type){
   case *DecreasesTuple:
      prefix:=sourcePrettyText("decreases")
      tupleDoc:=sourcePrettyNilDoc
      if !tuple.known(){return nil,false}
      nonempty:=false;if tuple.list.Known(){nonempty=!tuple.list.IsEmpty()}else{nonempty=tuple.vector.Len()!=0}
      if nonempty{
         space:=sourcePrettySpace()
         mapped,k:=sourcePrettyMapExp(tuple,show);if !k{return nil,false}
         sep:=sourcePrettyConcat(sourcePrettyChar(','),sourcePrettySpace())
         docs,k:=sourcePrettySSep(mapped,sep);if !k{return nil,false}
         tupleDoc=sourcePrettyConcat(space,docs)
      }
      left:=sourcePrettyConcat(prefix,tupleDoc)
      c,k:=condDoc();if !k{return nil,false}
      result=sourcePrettyConcat(left,c)
   case *DecreasesWildcard:
      prefix:=sourcePrettyText("decreases _")
      c,k:=condDoc();if !k{return nil,false};result=sourcePrettyConcat(prefix,c)
   case *DecreasesStar:result=sourcePrettyText("decreases *")
   default:return nil,false
   }
   *retained=result;return result,true
 },func(v any)bool{d,k:=v.(*sourcePrettyDoc);return k&&d!=nil&&d==*retained})
 if !k{return nil,false};return raw.(*sourcePrettyDoc),true
}
