// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala2910–2929 selected actual singleton TreeSeqMap Let.
// Original arbitrary Map/Let transformations held.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/scala21318treeseqmap";"gobra-direct/viper/deps/scalavalue")
type sourceLetMembers struct{bindings scala21318treeseqmap.SourceTypedTreeSeqMap[*Var,Term];body Term}
type sourceLetOwner struct{self *Let;members *sourceLetMembers;sort Sort;key *Var;value Term;stringKnown bool}
func sourceLetKnown(x *Let)bool{
 if x==nil||x.Self()!=x||x.sourceLet==nil{return false};o:=x.sourceLet
 if o.self!=x||o.members==nil||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.members||o.members.body!=x.body||x.body==x||!sourceSelectedTermKnown(x.body)||o.sort!=x.sort||!sourceSortKnown(o.sort)||x.bindings.Len()!=0||!sourceVarKnown(o.key)||!sourceSelectedTermKnown(o.value){return false}
 key,value,k:=o.members.bindings.SingletonRetained(func(a,b *Var)bool{return a==b});return k&&key==o.key&&value==o.value
}
func(x *Let)requireSourceLet(){if !sourceLetKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source Let"})}}
func(o *LetObjT)requireOrdinaryLetFactory(){sourceSelectedFactoryNativeGuard(o.sourceModule);o.sourceNativeLet=true}
func(o *LetObjT)Unapply(x *Let)rt.Option[rt.Tuple2[rt.Map[*Var,Term],Term]]{o.requireOrdinaryLetFactory();sourceTermNativeGuard(x);return o.condFlyweightFactoryBase.Unapply(x)}
func sourceLetApply(module *LetObjT,bindings scala21318treeseqmap.SourceTypedTreeSeqMap[*Var,Term],body Term,w *sourceSelectedFactoryWitness,assertPredef func()bool)(Term,bool){
 if !sourceSelectedFactoryKnown(module,w)||!bindings.Known()||!sourceSelectedTermKnown(body)||assertPredef==nil{return nil,false}
 // Original incoming primary tuple before destructure and empty check.
 input:=&sourceLetMembers{bindings,body};n,k:=input.bindings.Size();if !k{return nil,false};if n==0{return input.body,true};if n!=1{return nil,false}
 fly,k:=w.useFlyweight();if !k||fly{return nil,false}
 // Technical reciprocal singleton view; no fabricated identity.
 key,value,k:=bindings.SingletonRetained(func(a,b *Var)bool{return a==b});if !k||!sourceVarKnown(key)||!sourceSelectedTermKnown(value){return nil,false}
 x:=&Let{body:input.body};x.InitSelf(x)
 // Original constructor assertion bindings.nonEmpty before body.sort,
 // then independent fresh equality tuple.
 if !assertPredef()||n==0{return nil,false};x.sort=x.body.Sort();if !sourceSortKnown(x.sort){return nil,false}
 members:=&sourceLetMembers{input.bindings,input.body};x.initCF(x,members)
 x.sourceLet=&sourceLetOwner{self:x,members:members,sort:x.sort,key:key,value:value}
 return x,sourceLetKnown(x)
}
func sourceLetHash(x *Let,w *sourceTermKeyEffects)(uint32,bool){
 if !sourceLetKnown(x){return 0,false};m:=x.sourceLet.members
 return sourceCFKeyHash(&x.CondFlyweight,x,"Let",w,func()(uint32,bool){
  // Original TreeSeqMap default Map.hashCode and foreachEntry uses
  // actual iterator; fresh pair then tuple hash of key and value.
  it,k:=m.bindings.Iterator();if !k{return 0,false}
  var hashes []uint32
  for{more,k:=it.HasNext();if !k{return 0,false};if !more{break};pair,k:=it.Next();if !k{return 0,false};key,k:=sourceTermKeyVarHash(pair.Key,w);if !k{return 0,false};value,k:=sourceTermKeyHash(pair.Value,w);if !k{return 0,false};h,k:=scalavalue.ScalaCaseClassValueHash("Tuple2",key,value);if !k{return 0,false};hashes=append(hashes,h)}
  mapHash:=scalavalue.ScalaMapValueHash(hashes)
  body,k:=sourceTermKeyHash(m.body,w);if !k{return 0,false}
  return scalavalue.ScalaCaseClassValueHash("Tuple2",mapHash,body)
 })
}
func sourceLetMembersEqual(a,b *Let,w *sourceTermKeyEffects)(bool,bool){
 if !sourceLetKnown(a)||!sourceLetKnown(b){return false,false};x,y:=a.sourceLet.members,b.sourceLet.members
 if x.bindings!=y.bindings{
  // Original Map.equals distinct reference, canEqual/size selected
  // same concrete singleton, actual left iterator then right.getOrElse.
  nx,k:=x.bindings.Size();if !k{return false,false};ny,k:=y.bindings.Size();if !k||nx!=ny{return false,k}
  it,k:=x.bindings.Iterator();if !k{return false,false}
  for{more,k:=it.HasNext();if !k{return false,false};if !more{break};pair,k:=it.Next();if !k{return false,false}
   right,k:=y.bindings.Get(pair.Key);if !k{return false,false};if right.IsEmpty(){return false,true}
   same,k:=sourceTermKeyEqual(right.Get(),pair.Value,w);if !k||!same{return same,k}}
 }
 return sourceTermKeyEqual(x.body,y.body,w)
}
