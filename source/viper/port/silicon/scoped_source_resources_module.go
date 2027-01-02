// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Resources companion eager resourceDescriptions ordered Map,
// actual ResourceID case-object owners and stateless descriptions.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceResourcesWitness struct{
 self *sourceResourcesWitness
 module func(*ResourcesT)(first,known bool)
 idModule func(ResourceID)(first,known bool)
 class func(string)bool
 mapModule,predef func()bool
 arrowAssoc func(ResourceID)bool
 wrap func(*scala21318treeseqmap.SourceTypedTreeSeqPair[ResourceID,ResourceDescription],*scala21318treeseqmap.SourceTypedTreeSeqPair[ResourceID,ResourceDescription],*scala21318treeseqmap.SourceTypedTreeSeqPair[ResourceID,ResourceDescription])bool
}
func(w *sourceResourcesWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.idModule!=nil&&w.class!=nil&&w.mapModule!=nil&&w.predef!=nil&&w.arrowAssoc!=nil&&w.wrap!=nil}
type sourceResourceIDOwner struct{self ResourceID;w *sourceResourcesWitness;name string}
func sourceResourceIDFields(id ResourceID)(**sourceResourceIDOwner,*bool,string,bool){
 switch x:=id.(type){
 case *PredicateIDT:if x==PredicateID{return &x.sourceResourceID,&x.sourceNative,"PredicateID",true}
 case *FieldIDT:if x==FieldID{return &x.sourceResourceID,&x.sourceNative,"FieldID",true}
 case *MagicWandIDT:if x==MagicWandID{return &x.sourceResourceID,&x.sourceNative,"MagicWandID",true}
 }
 return nil,nil,"",false
}
func sourceResourceIDKnown(id ResourceID,w *sourceResourcesWitness)bool{
 field,native,name,k:=sourceResourceIDFields(id);return k&&w.known()&&!*native&&*field!=nil&&(*field).self==id&&(*field).w==w&&(*field).name==name
}
func sourceResourceIDNative(id ResourceID){
 field,native,_,k:=sourceResourceIDFields(id);if !k{return}
 if *field!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ResourceID native product held"})};*native=true
}
func sourceResourceIDModule(id ResourceID,w *sourceResourcesWitness)bool{
 if !w.known(){return false};field,native,name,k:=sourceResourceIDFields(id);if !k{return false}
 first,k:=w.idModule(id);if !k{return false};if first{if *field!=nil||*native{return false};*field=&sourceResourceIDOwner{self:id,w:w,name:name}}
 return sourceResourceIDKnown(id,w)
}
type sourceResourceDescriptionOwner struct{self ResourceDescription;id ResourceID;w *sourceResourcesWitness}
func sourceResourceDescriptionKnown(x ResourceDescription,id ResourceID,w *sourceResourcesWitness)bool{
 if !sourceResourceIDKnown(id,w){return false}
 var o *sourceResourceDescriptionOwner
 switch actual:=x.(type){
 case *PredicateDescription:if actual==nil||actual.Self()!=actual||id!=PredicateID{return false};o=actual.sourceDescription
 case *FieldDescription:if actual==nil||actual.Self()!=actual||id!=FieldID{return false};o=actual.sourceDescription
 case *MagicWandDescription:if actual==nil||actual.Self()!=actual||id!=MagicWandID{return false};o=actual.sourceDescription
 }
 return o!=nil&&o.self==x&&o.id==id&&o.w==w
}
func(b *BasicDescriptionBase)requireOrdinaryResourceDescription(){if b.sourceDescription!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ResourceDescription native method held"})}}
func(x *MagicWandDescription)requireOrdinaryResourceDescription(){if x.sourceDescription!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ResourceDescription native method held"})}}
func sourceNewResourceDescription(id ResourceID,w *sourceResourcesWitness)(ResourceDescription,bool){
 if !sourceResourceIDKnown(id,w){return nil,false}
 switch id{
 case PredicateID:if !w.class("PredicateDescription"){return nil,false};x:=NewPredicateDescription();x.sourceDescription=&sourceResourceDescriptionOwner{self:x,id:id,w:w};return x,sourceResourceDescriptionKnown(x,id,w)
 case FieldID:if !w.class("FieldDescription"){return nil,false};x:=NewFieldDescription();x.sourceDescription=&sourceResourceDescriptionOwner{self:x,id:id,w:w};return x,sourceResourceDescriptionKnown(x,id,w)
 case MagicWandID:if !w.class("MagicWandDescription"){return nil,false};x:=NewMagicWandDescription();x.sourceDescription=&sourceResourceDescriptionOwner{self:x,id:id,w:w};return x,sourceResourceDescriptionKnown(x,id,w)
 }
 return nil,false
}
type sourceResourcesOwner struct{self *ResourcesT;w *sourceResourcesWitness;mapOwner scala21318treeseqmap.SourceTypedTreeSeqMap[ResourceID,ResourceDescription];descriptions [3]ResourceDescription}
func sourceResourcesKnown(o *sourceResourcesOwner,w *sourceResourcesWitness)bool{
 if o==nil||o.self!=Resources||o.self.sourceResources!=o||o.self.sourceNative||o.w!=w||!w.known()||!o.mapOwner.Known(){return false}
 ids:=[3]ResourceID{PredicateID,FieldID,MagicWandID}
 for i,id:=range ids{if !sourceResourceDescriptionKnown(o.descriptions[i],id,w){return false}}
 return true
}
func sourceResourcesModule(w *sourceResourcesWitness)(*sourceResourcesOwner,bool){
 if !w.known(){return nil,false};x:=Resources
 first,k:=w.module(x);if !k{return nil,false};if !first{return x.sourceResources,sourceResourcesKnown(x.sourceResources,w)}
 if x.sourceNative||x.sourceResources!=nil{return nil,false}
 // Actual ResourceID case-object hash = class prefix String.hashCode,
 // reference equality; independently actual source module authority.
 keys,k:=scalachamp.NewOps(func(id ResourceID)(uint32,bool){if !sourceResourceIDKnown(id,w){return 0,false};_,_,name,_:=sourceResourceIDFields(id);return scalavalue.ScalaUTF16StringHash(name)},func(a,b ResourceID)(bool,bool){return a==b,sourceResourceIDKnown(a,w)&&sourceResourceIDKnown(b,w)},func(a,b ResourceID)(bool,bool){return a==b,sourceResourceIDKnown(a,w)&&sourceResourceIDKnown(b,w)});if !k{return nil,false}
 o:=&sourceResourcesOwner{self:x,w:w}
 ids:=[3]ResourceID{PredicateID,FieldID,MagicWandID}
 // Original actual Map module before three independent Predef ArrowAssoc
 // receivers, ID module, conversion and new concrete description.
 actual,k:=scala21318treeseqmap.NewSourceTypedTreeSeqTripleLiteral(keys,w.mapModule,func(i int)(*scala21318treeseqmap.SourceTypedTreeSeqPair[ResourceID,ResourceDescription],bool){
  if i<0||i>=3||!w.predef(){return nil,false};id:=ids[i]
  if !sourceResourceIDModule(id,w)||!w.arrowAssoc(id){return nil,false}
  desc,k:=sourceNewResourceDescription(id,w);if !k{return nil,false};o.descriptions[i]=desc
  return &scala21318treeseqmap.SourceTypedTreeSeqPair[ResourceID,ResourceDescription]{Key:id,Value:desc},true
 },w.wrap);if !k{return nil,false}
 o.mapOwner=actual;x.sourceResources=o
 return o,sourceResourcesKnown(o,w)
}
