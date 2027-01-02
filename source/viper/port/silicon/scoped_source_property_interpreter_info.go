// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original NonQuantifiedPropertyInterpreter.Info(Map.empty, resourceID)
// selected empty map only, with actual nested companion tied to interpreter.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourcePropertyInfoWitness struct{
 self *sourcePropertyInfoWitness
 interpreter *NonQuantifiedPropertyInterpreter
 properties *sourceDelayedPropertyWitness
 module,class func(*NonQuantifiedPropertyInterpreter)bool
 mapModule func()bool
}
func(w *sourcePropertyInfoWitness)known(n *NonQuantifiedPropertyInterpreter)bool{return w!=nil&&w.self==w&&w.interpreter==n&&sourceEmptyPropertyInterpreterKnown(n)&&w.properties.known()&&w.module!=nil&&w.class!=nil&&w.mapModule!=nil}
type sourcePropertyInfoOwner struct{
 self *Info;w *sourcePropertyInfoWitness;resource ResourceID
 pm scala21318treeseqmap.SourceTypedTreeSeqMap[ChunkPlaceholder,GeneralChunk]
}
func sourcePropertyInfoNative(x *Info){if x!=nil&&x.sourcePropertyInfo!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected interpreter Info native map held"})}}
func sourcePropertyInfoNativeID(id ResourceID){field,_,_,k:=sourceResourceIDFields(id);if k&&*field!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ResourceID in native interpreter Info held"})}}
func sourcePropertyInfoKnown(x *Info,w *sourcePropertyInfoWitness)bool{
 if x==nil||w==nil||!w.known(w.interpreter)||x.sourcePropertyInfo==nil{return false}
 o:=x.sourcePropertyInfo;if o.self!=x||o.w!=w||o.resource!=x.resourceID||!sourceResourceIDKnown(o.resource,w.properties.resources)||!o.pm.Known(){return false}
 n,k:=o.pm.Size();return k&&n==0
}
func sourcePropertyPlaceholderOps(w *sourcePropertyPlaceholderWitness)(*scalachamp.Ops[ChunkPlaceholder],bool){
 if !w.known(){return nil,false}
 eq:=func(a,b ChunkPlaceholder)(bool,bool){
  if !sourcePropertyPlaceholderKnown(a,w)||!sourcePropertyPlaceholderKnown(b,w){return false,false}
  if a==b{return true,true}
  switch x:=a.(type){
  case *This:_,same:=b.(*This);return same,true
  case *ChunkVariable:y,same:=b.(*ChunkVariable);return same&&x.name==y.name,true
  }
  return false,false
 }
 return scalachamp.NewOps(func(x ChunkPlaceholder)(uint32,bool){
  if !sourcePropertyPlaceholderKnown(x,w){return 0,false}
  switch a:=x.(type){
  case *This:return scalavalue.ScalaCaseClassValueHash("This")
  case *ChunkVariable:h,k:=scalavalue.ScalaUTF16StringHash(a.name);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("ChunkVariable",h)
  }
  return 0,false
 },eq,eq)
}
func sourcePropertyInfoEmpty(n *NonQuantifiedPropertyInterpreter,id ResourceID,w *sourcePropertyInfoWitness)(*Info,bool){
 if !w.known(n)||!w.module(n){return nil,false}
 // Original Info companion before Map.empty argument, then independently
 // retained resourceID and nested fresh class.
 if !w.mapModule(){return nil,false}
 keys,k:=sourcePropertyPlaceholderOps(w.properties.each.operators.cases);if !k{return nil,false}
 pm,k:=scala21318treeseqmap.NewEmptySourceTypedTreeSeqMap[ChunkPlaceholder,GeneralChunk](keys);if !k||!sourceResourceIDKnown(id,w.properties.resources)||!w.class(n){return nil,false}
 x:=&Info{resourceID:id};x.sourcePropertyInfo=&sourcePropertyInfoOwner{self:x,w:w,resource:id,pm:pm}
 return x,sourcePropertyInfoKnown(x,w)
}
