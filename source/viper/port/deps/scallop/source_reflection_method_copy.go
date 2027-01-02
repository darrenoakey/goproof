// Selected JDK21+35 Method.copy, Class.copyMethods and getMethods.
// OpenJDK GPLv2 Classpath Exception, publication held.
// Actual VM roots, security/access and callable method witness held.
package scallop

type sourceScallopReflectMethodRoot struct{
 self *sourceScallopReflectMethodRoot
 metadata *SourceScallopReflectMethod
 exceptionTypes []*SourceScallopReflectClass
 modifiers,slot int32
 signature *string
 annotations,parameterAnnotations,annotationDefault []byte
 root *sourceScallopReflectMethodRoot
 accessor any
 invoke func(*sourceScallopReflectMethodRoot)(SourceScallopReflectedOption,bool)
 setAccessible func(*sourceScallopReflectMethodRoot,bool)bool
}
type sourceScallopReflectMethodRootArray struct{
 self *sourceScallopReflectMethodRootArray
 values []*sourceScallopReflectMethodRoot
}
func sourceScallopReflectMethodRootKnown(x *sourceScallopReflectMethodRoot)bool{
 return x!=nil&&x.self==x&&x.metadata.known()
}
func sourceScallopCopyMethod(x *sourceScallopReflectMethodRoot)(*sourceScallopReflectMethodRoot,bool){
 if !sourceScallopReflectMethodRootKnown(x)||x.root!=nil||x.invoke==nil||x.setAccessible==nil{return nil,false}
 m:=x.metadata
 // Original new Method retains same declaring class, interned name,
 // parameter and exception arrays, return type, modifiers and slot.
 newMetadata:=&SourceScallopReflectMethod{declaring:m.declaring,name:m.name,returnType:m.returnType,parameterTypes:m.parameterTypes}
 newMetadata.self=newMetadata
 y:=&sourceScallopReflectMethodRoot{metadata:newMetadata,exceptionTypes:x.exceptionTypes,modifiers:x.modifiers,slot:x.slot,signature:x.signature,annotations:x.annotations,parameterAnnotations:x.parameterAnnotations,annotationDefault:x.annotationDefault,invoke:x.invoke,setAccessible:x.setAccessible}
 y.self=y
 y.root=x
 y.accessor=x.accessor
 // Actual copy-specific access and invocation callbacks, not the root's
 // accessible bit; fresh Method initially inherits false.
 newMetadata.invoke=func()(SourceScallopReflectedOption,bool){return y.invoke(y)}
 newMetadata.setAccessible=func(v bool)bool{return y.setAccessible(y,v)}
 return y,true
}
func sourceScallopCopyMethods(arg *sourceScallopReflectMethodRootArray,factory func()bool)([]*SourceScallopReflectMethod,bool){
 if arg==nil||arg.self!=arg||factory==nil{return nil,false}
 // Original fresh Method[] before independent ReflectionFactory getter.
 out:=make([]*SourceScallopReflectMethod,len(arg.values))
 if !factory(){return nil,false}
 for i,x:=range arg.values{
  y,known:=sourceScallopCopyMethod(x);if !known{return nil,false}
  out[i]=y.metadata
 }
 return out,true
}
func sourceScallopClassGetMethods(securityManagerAbsent func()(bool,bool),privateGetPublicMethods func()(*sourceScallopReflectMethodRootArray,bool),factory func()bool)([]*SourceScallopReflectMethod,bool){
 if securityManagerAbsent==nil||privateGetPublicMethods==nil||factory==nil{return nil,false}
 absent,known:=securityManagerAbsent();if !known||!absent{return nil,false}
 // Original getMethods invokes privateGetPublicMethods before copying.
 roots,known:=privateGetPublicMethods();if !known{return nil,false}
 return sourceScallopCopyMethods(roots,factory)
}
