// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ParseAst.scala1720/1729 and ParseAstKeyword.scala17/82–89/350
// selected PSpecs/PSpecification/ND product and PDelimited custom equality.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourcePSpecReservedKnown(x *PReserved)bool{
 if !sourcePNodeOwned(x){return false}
 switch x.Rs(){case Requires,Ensures,Invariant,PDecreasesKeyword,Semi,True,False:return true}
 return false
}
func sourcePSpecReservedEqual(a,b *PReserved)(bool,bool){
 if !sourcePSpecReservedKnown(a)||!sourcePSpecReservedKnown(b){return false,false}
 if a==b{return true,true}
 return a.Rs()==b.Rs(),true
}
func sourcePSpecNDProductEqual(a,b *ND[rt.Option[*PReserved]])(bool,bool){
 if !sourceParserNDKnown(a)||!sourceParserNDKnown(b){return false,false}
 if a==b{return true,true}
 return sourceParserDomainOptionEqual(a.sourceDelimiter.value,b.sourceDelimiter.value,sourcePSpecReservedEqual)
}
func sourcePSpecificationProductEqual(a,b *PSpecification,eqExp func(PExp,PExp)(bool,bool))(bool,bool){
 if !sourcePNodeOwned(a)||!sourcePNodeOwned(b)||eqExp==nil{return false,false}
 if a==b{return true,true}
 same,known:=sourcePSpecReservedEqual(a.K(),b.K());if !known||!same{return same,known}
 return eqExp(a.E(),b.E())
}
func sourcePDelimitedProductEqual[T,D any](a,b *PDelimited[T,D],eqTerm func(T,T)(bool,bool),eqDelimiter func(D,D)(bool,bool))(bool,bool){
 x,xk:=sourcePDelimitedFields(a);y,yk:=sourcePDelimitedFields(b)
 if !xk||!yk||eqTerm==nil||eqDelimiter==nil{return false,false}
 if a==b{return true,true}
 // Original custom equals first == then inner == then end ==.
 same,known:=sourceParserDomainOptionEqual(x.first,y.first,eqTerm);if !known||!same{return same,known}
 same,known=sourcewriterlist.Equal(x.inner,y.inner,func(a,b *sourcePDelimitedPair[T,D])(bool,bool){
  if a==nil||b==nil{return false,false}
  if a==b{return true,true}
  same,known:=eqDelimiter(a.delimiter,b.delimiter);if !known||!same{return same,known}
  return eqTerm(a.term,b.term)
 });if !known||!same{return same,known}
 return sourceParserDomainOptionEqual(x.end,y.end,eqDelimiter)
}
func sourcePSpecsProductEqual(a,b *PSpecs,eqExp func(PExp,PExp)(bool,bool))(bool,bool){
 x,xk:=sourcePSpecsFields(a);y,yk:=sourcePSpecsFields(b);if !xk||!yk||eqExp==nil{return false,false}
 if a==b{return true,true}
 return sourcePDelimitedProductEqual(x.specs,y.specs,func(a,b *PSpecification)(bool,bool){return sourcePSpecificationProductEqual(a,b,eqExp)},sourcePSpecNDProductEqual)
}
