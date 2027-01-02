// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Edge.scala13–18 and Scala Enumeration named Value constructor.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/rt")
type ScopedSourceCfgKindWitness struct{
 self *ScopedSourceCfgKindWitness
 module func(*KindT)(first,known bool)
 enumerationClass,valClass func()bool
}
type sourceCfgKindValue struct{outer *sourceCfgKindOwner;id int32;name string;raw KindValue}
type sourceCfgKindOwner struct{
 self *KindT;w *ScopedSourceCfgKindWitness
 vmap *scalachamp.SourceMutableLookupMap[int32,*sourceCfgKindValue]
 nmap *scalachamp.SourceMutableLookupMap[int32,string]
 nextId,topId,bottomId int32;vsetDefined bool;vset,nextName any
 values [4]*sourceCfgKindValue
}
func sourceCfgKindKnown(x *KindT,w *ScopedSourceCfgKindWitness)bool{
 if x!=Kind||w==nil||w.self!=w||x.sourceKind==nil||x.sourceNativeKind{return false}
 o:=x.sourceKind;if o.self!=x||o.w!=w||o.vmap==nil||o.nmap==nil||o.nextId!=4||o.topId!=4||o.bottomId!=0||o.vsetDefined||o.vset!=nil||o.nextName!=nil{return false}
 raws:=[4]KindValue{x.normal,x.in,x.out,x.unknown};names:=[4]string{"normal","in","out","unknown"}
 for i,v:=range o.values{if v==nil||v.outer!=o||v.id!=int32(i)||v.name!=names[i]||v.raw!=raws[i]||v.raw==nil{return false}}
 return true
}
func sourceCfgKindAccess(w *ScopedSourceCfgKindWitness)(*sourceCfgKindOwner,bool){
 if w==nil||w.self!=w||w.module==nil||w.enumerationClass==nil||w.valClass==nil{return nil,false}
 x:=Kind;first,k:=w.module(x);if !k{return nil,false}
 if !first{return x.sourceKind,sourceCfgKindKnown(x,w)}
 if x.sourceKind!=nil||x.sourceNativeKind||!w.enumerationClass(){return nil,false}
 keys,k:=scalachamp.NewOps(func(a int32)(uint32,bool){return uint32(a),true},func(a,b int32)(bool,bool){return a==b,true},func(a,b int32)(bool,bool){return a==b,true});if !k{return nil,false}
 o:=&sourceCfgKindOwner{self:x,w:w}
 o.vmap,k=scalachamp.NewSourceMutableLookupMap[int32,*sourceCfgKindValue](keys);if !k{return nil,false}
 o.nmap,k=scalachamp.NewSourceMutableLookupMap[int32,string](keys);if !k{return nil,false}
 // Original Value(name) uses nextId and literal name, then new Val(id,name).
 raws:=[4]KindValue{x.normal,x.in,x.out,x.unknown}
 for i,name:=range [4]string{"normal","in","out","unknown"}{
  id:=o.nextId;if !w.valClass(){return nil,false}
  v:=&sourceCfgKindValue{outer:o,id:id,name:name,raw:raws[i]}
  found,k:=o.vmap.Contains(id);if !k||found||!o.vmap.AddOne(id,v){return nil,false}
  o.vsetDefined=false;o.nextId=id+1;if o.nextId>o.topId{o.topId=o.nextId};if id<o.bottomId{o.bottomId=id}
  o.values[i]=v
 }
 x.sourceKind=o;return o,sourceCfgKindKnown(x,w)
}
func ScopedSourceCfgKindNormal(w *ScopedSourceCfgKindWitness)(KindValue,bool){o,k:=sourceCfgKindAccess(w);if !k{return nil,false};return o.values[0].raw,true}
func(x *KindT)requireOrdinaryCfgKind(){if x.sourceKind!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"selected cfg.Kind native use held"})};x.sourceNativeKind=true}
func(x *KindT)NewValue(name string)*rt.EnumValue{x.requireOrdinaryCfgKind();return x.Enumeration.NewValue(name)}
func(x *KindT)NewValueId(id int,name string)*rt.EnumValue{x.requireOrdinaryCfgKind();return x.Enumeration.NewValueId(id,name)}
func(x *KindT)Values()[]*rt.EnumValue{x.requireOrdinaryCfgKind();return x.Enumeration.Values()}
func(x *KindT)WithName(name string)*rt.EnumValue{x.requireOrdinaryCfgKind();return x.Enumeration.WithName(name)}
