// Selected source JDK21+35 Class.privateGetDeclaredConstructors.
// Original OpenJDK GPLv2 with Classpath Exception; publication held.
package silver
type sourceJavaConstructorReflectionData struct{
 self *sourceJavaConstructorReflectionData
 publicConstructors,declaredConstructors *sourceJavaConstructorRootArray
}
type sourceJavaConstructorRoots struct{
 self *sourceJavaConstructorRoots
 clazz *sourcePluginReflectClass
 reflectionData func()(*sourceJavaConstructorReflectionData,bool)
 isInterface func()(bool,bool)
 // Actual VM getDeclaredConstructors0 callback must supply source roots.
 vmDeclared func(bool)(*sourceJavaConstructorRootArray,bool)
}
func sourceJavaConstructorRootArrayKnown(x *sourceJavaConstructorRootArray)bool{
 return x!=nil&&x.self==x
}
func sourceJavaPrivateGetDeclaredConstructors(o *sourceJavaConstructorRoots,publicOnly bool)(*sourceJavaConstructorRootArray,bool){
 if o==nil||o.self!=o||!sourcePluginClassKnown(o.clazz)||o.reflectionData==nil||o.isInterface==nil||o.vmDeclared==nil{return nil,false}
 rd,known:=o.reflectionData();if !known{return nil,false}
 var res *sourceJavaConstructorRootArray
 if rd!=nil{
  if rd.self!=rd{return nil,false}
  if publicOnly{res=rd.publicConstructors}else{res=rd.declaredConstructors}
  if res!=nil{return res,sourceJavaConstructorRootArrayKnown(res)}
 }
 isInterface,known:=o.isInterface();if !known{return nil,false}
 if isInterface{
  // Original fresh zero-length Constructor[] on uncached interface.
  res=&sourceJavaConstructorRootArray{values:make([]*sourceJavaPublicConstructor,0)}
  res.self=res
 }else{
  res,known=o.vmDeclared(publicOnly);if !known||!sourceJavaConstructorRootArrayKnown(res){return nil,false}
 }
 if rd!=nil{
  if publicOnly{rd.publicConstructors=res}else{rd.declaredConstructors=res}
 }
 return res,true
}
