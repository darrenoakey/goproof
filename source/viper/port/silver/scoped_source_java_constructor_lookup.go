// Selected source JDK 21+35 Class.getConstructor and Constructor.copy.
// OpenJDK original GPLv2 with Classpath Exception; publication/licensing held.
// Actual class metadata, VM roots, ReflectionFactory, access and invocation
// providers remain mandatory witnesses; no reflected Go type inference.
package silver

type sourceJavaConstructorRootArray struct{
 self *sourceJavaConstructorRootArray
 values []*sourceJavaPublicConstructor
}
type sourceJavaPublicConstructor struct{
 self *sourceJavaPublicConstructor
 clazz *sourcePluginReflectClass
 parameterTypes,exceptionTypes []*sourcePluginReflectClass
 modifiers,slot int32
 signature *string
 annotations,parameterAnnotations []byte
 root *sourceJavaPublicConstructor
 constructorAccessor any
}
type sourceJavaConstructorLookup struct{
 self *sourceJavaConstructorLookup
 clazz *sourcePluginReflectClass
 securityManagerAbsent func()(bool,bool)
 reflectionFactory func()bool
 // Actual privateGetDeclaredConstructors(true) must supply the actual
 // cached/VM root array, not a list inferred from Go constructors.
 publicRoots func()(*sourceJavaConstructorRootArray,bool)
 // Actual newInstance of fresh copy: accessibility, accessor acquisition,
 // conversions/exceptions and native invocation all held unless bound.
 invoke func(*sourceJavaPublicConstructor,[]any)(any,sourcePluginLookupKind)
}
func sourceJavaConstructorKnown(x *sourceJavaPublicConstructor)bool{
 return x!=nil&&x.self==x&&sourcePluginClassKnown(x.clazz)
}
func sourceJavaConstructorParameterEqual(a,b []*sourcePluginReflectClass)(bool,bool){
 // Class.arrayContentsEq: null is equivalent only to null or zero length.
 if a==nil{return b==nil||len(b)==0,true}
 if b==nil{return len(a)==0,true}
 if len(a)!=len(b){return false,true}
 for i:=0;i<len(a);i++{
  if a[i]!=nil&&!sourcePluginClassKnown(a[i])||b[i]!=nil&&!sourcePluginClassKnown(b[i]){return false,false}
  if a[i]!=b[i]{return false,true}
 }
 return true,true
}
func sourceJavaCopyConstructor(x *sourceJavaPublicConstructor)(*sourceJavaPublicConstructor,bool){
 if !sourceJavaConstructorKnown(x)||x.root!=nil{return nil,false}
 // Original new Constructor retaining the same arrays and signature.
 y:=&sourceJavaPublicConstructor{clazz:x.clazz,parameterTypes:x.parameterTypes,exceptionTypes:x.exceptionTypes,modifiers:x.modifiers,slot:x.slot,signature:x.signature,annotations:x.annotations,parameterAnnotations:x.parameterAnnotations}
 y.self=y
 y.root=x
 y.constructorAccessor=x.constructorAccessor
 return y,true
}
func sourceJavaLookupPublicConstructor(o *sourceJavaConstructorLookup,params []*sourcePluginReflectClass)(*sourcePluginReflectConstructor,sourcePluginLookupKind){
 if o==nil||o.self!=o||!sourcePluginClassKnown(o.clazz)||o.securityManagerAbsent==nil||o.reflectionFactory==nil||o.publicRoots==nil||o.invoke==nil{return nil,sourcePluginLookupTechnical}
 absent,known:=o.securityManagerAbsent();if !known||!absent{return nil,sourcePluginLookupTechnical}
 // Outer reflection factory receiver before inner getConstructor0;
 // repeated inner ReflectionFactory getter before actual root array.
 if !o.reflectionFactory(){return nil,sourcePluginLookupTechnical}
 if !o.reflectionFactory(){return nil,sourcePluginLookupTechnical}
 roots,known:=o.publicRoots();if !known||roots==nil||roots.self!=roots{return nil,sourcePluginLookupTechnical}
 for _,root:=range roots.values{
  if !sourceJavaConstructorKnown(root)||root.root!=nil||root.clazz!=o.clazz{return nil,sourcePluginLookupTechnical}
  same,known:=sourceJavaConstructorParameterEqual(params,root.parameterTypes)
  if !known{return nil,sourcePluginLookupTechnical}
  if same{
   copy,known:=sourceJavaCopyConstructor(root);if !known{return nil,sourcePluginLookupTechnical}
   result:=&sourcePluginReflectConstructor{newInstance:func(args []any)(any,sourcePluginLookupKind){return o.invoke(copy,args)}}
   result.self=result
   return result,sourcePluginLookupSuccess
  }
 }
 // Class.getConstructor0 original NoSuchMethodException selected tag.
 // methodToString/exception physical construction and access/error paths held.
 return nil,sourcePluginLookupNoSuchMethod
}
