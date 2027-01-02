// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Chunks.scala MagicWandIdentifier companion, case-class
// primary plus curried hash field, and retained String Lazy.
package silicon
import("strconv";"gobra-direct/viper/silver";"gobra-direct/viper/rt")
type sourceMagicWandIdentifierModuleWitness struct{
 self *sourceMagicWandIdentifierModuleWitness
 access func()(first,known bool)
 class func()bool
}
func(w *sourceMagicWandIdentifierModuleWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.class!=nil}
func sourceMagicWandIdentifierModule(w *sourceMagicWandIdentifierModuleWitness)(*MagicWandIdentifierObjT,bool){
 if !w.known(){return nil,false};first,k:=w.access();if !k{return nil,false};o:=MagicWandIdentifierObj
 if first{if o.sourceNativeAccess||o.sourceWandModule!=nil{return nil,false};o.sourceWandModule=w}
 return o,o!=nil&&o.sourceWandModule==w&&!o.sourceNativeAccess
}
type sourceMagicWandIdentifierOwner struct{
 self *MagicWandIdentifier;wand *silver.MagicWand;hash int32
 p *silver.Program;structure *silver.ScopedSourceMagicWandStructureWitness
 module *sourceMagicWandIdentifierModuleWitness
 stringLazy rt.Lazy[string];stringKnown bool
}
func sourceMagicWandIdentifierKnown(x *MagicWandIdentifier)bool{
 if x==nil||x.sourceWandIdentifier==nil{return false};o:=x.sourceWandIdentifier
 return o.self==x&&o.wand!=nil&&o.wand==x.ghostFreeWand&&int(o.hash)==x.hashCode&&o.structure.Known(o.p)&&o.module.known()&&MagicWandIdentifierObj.sourceWandModule==o.module
}
func sourceMagicWandIdentifierApply(m *MagicWandIdentifierObjT,wand *silver.MagicWand,p *silver.Program,structure *silver.ScopedSourceMagicWandStructureWitness,w *sourceMagicWandIdentifierModuleWitness)(*MagicWandIdentifier,bool){
 if m==nil||m!=MagicWandIdentifierObj||!w.known()||m.sourceWandModule!=w||!structure.Known(p){return nil,false}
 // Original first independent wand.structure and Program lazy getter,
 // then actual indexOf. Negative index (not found) retained as source.
 v,k:=structure.Structure(wand,p);if !k{return nil,false}
 hash,k:=silver.ScopedSourceMagicWandStructureIndex(p,v,structure);if !k{return nil,false}
 // Original generated case-class apply after independent module
 // occurrence, then fresh primary and curried hash fields.
 generated,k:=sourceMagicWandIdentifierModule(w);if !k||generated!=m||!w.class(){return nil,false}
 x:=&MagicWandIdentifier{ghostFreeWand:wand,hashCode:int(hash)}
 x.sourceWandIdentifier=&sourceMagicWandIdentifierOwner{self:x,wand:wand,hash:hash,p:p,structure:structure,module:w}
 return x,sourceMagicWandIdentifierKnown(x)
}
func sourceMagicWandIdentifierEqual(a,b *MagicWandIdentifier)(bool,bool){
 if !sourceMagicWandIdentifierKnown(a)||!sourceMagicWandIdentifierKnown(b){return false,false}
 return a.HashCode()==b.HashCode(),true
}
func sourceMagicWandIdentifierHash(x *MagicWandIdentifier)(uint32,bool){if !sourceMagicWandIdentifierKnown(x){return 0,false};return uint32(x.HashCode()),true}
func sourceMagicWandIdentifierString(x *MagicWandIdentifier)(string,bool){
 if !sourceMagicWandIdentifierKnown(x){return "",false};o:=x.sourceWandIdentifier
 return o.stringLazy.GetQualified(func()(string,bool){s:="wand@"+strconv.FormatInt(int64(x.HashCode()),10);o.stringKnown=true;return s,true},func(string)bool{return o.stringKnown})
}
