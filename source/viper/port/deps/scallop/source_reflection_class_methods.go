// Selected JDK21+35 Class privateGetDeclaredMethods/privateGetPublicMethods.
// OpenJDK GPLv2 Classpath Exception; publication held.
// Actual Class hierarchy and VM declared method roots, reflectionData
// SoftReference/redefinition and class initialization are witnesses.
package scallop
type sourceScallopMethodReflectionData struct{
 self *sourceScallopMethodReflectionData
 publicMethods,declaredPublicMethods,declaredMethods *sourceScallopReflectMethodRootArray
}
type sourceScallopClassMethodData struct{
 self *sourceScallopClassMethodData
 clazz *SourceScallopReflectClass
 reflectionData func()(*sourceScallopMethodReflectionData,bool)
 declaredMethods0 func(bool)(*sourceScallopReflectMethodRootArray,bool)
 superclass func()(*sourceScallopClassMethodData,bool)
 // Actual Class.getInterfaces(false) retained direct interface order.
 interfacesNoClone func()([]*sourceScallopClassMethodData,bool)
 filterLaw sourceScallopMethodFilterLaw
 keyLaw sourceScallopMethodKeyLaw
 classLaw sourceScallopMethodClassLaw
 securityManagerAbsent func()(bool,bool)
 factory func()bool
}
func(x *sourceScallopClassMethodData)known()bool{
 return x!=nil&&x.self==x&&x.clazz!=nil&&x.clazz.self==x.clazz&&x.reflectionData!=nil&&x.declaredMethods0!=nil
}
func(x *sourceScallopClassMethodData)privateGetDeclaredMethods(publicOnly bool)(*sourceScallopReflectMethodRootArray,bool){
 if !x.known(){return nil,false}
 rd,known:=x.reflectionData();if !known{return nil,false}
 var res *sourceScallopReflectMethodRootArray
 if rd!=nil{
  if rd.self!=rd{return nil,false}
  if publicOnly{res=rd.declaredPublicMethods}else{res=rd.declaredMethods}
  if res!=nil{return res,sourceScallopMethodRootArrayKnown(res)}
 }
 // Original actual VM getDeclaredMethods0(publicOnly), then filter.
 raw,known:=x.declaredMethods0(publicOnly);if !known{return nil,false}
 res,known=sourceScallopReflectionFilterMethods(x.clazz,raw,x.filterLaw);if !known{return nil,false}
 if rd!=nil{
  if publicOnly{rd.declaredPublicMethods=res}else{rd.declaredMethods=res}
 }
 return res,true
}
func(x *sourceScallopClassMethodData)privateGetPublicMethods(active map[*SourceScallopReflectClass]bool)(*sourceScallopReflectMethodRootArray,bool){
 if !x.known()||active==nil||active[x.clazz]||x.superclass==nil||x.interfacesNoClone==nil{return nil,false}
 active[x.clazz]=true
 defer delete(active,x.clazz)
 rd,known:=x.reflectionData();if !known{return nil,false}
 if rd!=nil{
  if rd.self!=rd{return nil,false}
  res:=rd.publicMethods;if res!=nil{return res,sourceScallopMethodRootArrayKnown(res)}
 }
 // Original fresh PublicMethods before actual private declared getter.
 pms:=sourceScallopNewPublicMethods(x.keyLaw,x.classLaw)
 declared,known:=x.privateGetDeclaredMethods(true);if !known{return nil,false}
 for _,m:=range declared.values{if !pms.merge(m){return nil,false}}
 // Original superclass callback only after all local methods merged.
 sc,known:=x.superclass();if !known{return nil,false}
 if sc!=nil{
  parent,known:=sc.privateGetPublicMethods(active);if !known{return nil,false}
  for _,m:=range parent.values{if !pms.merge(m){return nil,false}}
 }
 // Original getInterfaces(false) and ordered recursion on each actual
 // direct interface before independent Modifier.isStatic filtering.
 interfaces,known:=x.interfacesNoClone();if !known{return nil,false}
 for _,intf:=range interfaces{
  inherited,known:=intf.privateGetPublicMethods(active);if !known{return nil,false}
  for _,m:=range inherited.values{
   if !sourceScallopReflectMethodRootKnown(m){return nil,false}
   if m.modifiers&0x00000008==0{if !pms.merge(m){return nil,false}}
  }
 }
 res,known:=pms.toArray();if !known{return nil,false}
 if rd!=nil{rd.publicMethods=res}
 return res,true
}
func(x *sourceScallopClassMethodData)getMethods()([]*SourceScallopReflectMethod,bool){
 if !x.known(){return nil,false}
 return sourceScallopClassGetMethods(x.securityManagerAbsent,func()(*sourceScallopReflectMethodRootArray,bool){return x.privateGetPublicMethods(make(map[*SourceScallopReflectClass]bool))},x.factory)
}
