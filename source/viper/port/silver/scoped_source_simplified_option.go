// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expression.scala18 original fresh Exp trait mutable Option initialized None.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
func(b *expBase)sourceInitSimplified(e Exp){
 if b.Self()!=e{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Exp trait constructor"})}
 b.sourceSimplifiedOwner=e
 b.sourceSimplified=sourceoption.None[Exp]()
}
func sourceReadSimplified(e Exp)(sourceoption.Option[Exp],bool){
 var no sourceoption.Option[Exp]
 if !sourcePureFunctionNodeOwned(e){return no,false}
 owner,ok:=e.(interface{sourceParsedExpBase()*expBase});if !ok{return no,false}
 b:=owner.sourceParsedExpBase()
 if b==nil||b.Self()!=e||b.sourceSimplifiedOwner!=e||!b.sourceSimplified.Known(){return no,false}
 native,present:=b.simplified.Unpack()
 if present!=b.sourceSimplified.IsDefined(){return no,false}
 if present&&(native!=b.sourceSimplified.Get()||!sourcePureFunctionNodeOwned(native)){return no,false}
 return b.sourceSimplified,true
}
func sourceSetSimplified(e Exp,value sourceoption.Option[Exp])bool{
 if _,known:=sourceReadSimplified(e);!known||!value.Known(){return false}
 native:=rt.None[Exp]()
 if value.IsDefined(){v:=value.Get();if !sourcePureFunctionNodeOwned(v){return false};native=rt.Some(v)}
 b:=e.(interface{sourceParsedExpBase()*expBase}).sourceParsedExpBase()
 b.sourceSimplified=value;b.simplified=native
 return true
}
