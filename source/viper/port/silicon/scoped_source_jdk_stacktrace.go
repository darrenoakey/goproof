// OpenJDK21+35 StackTraceElement.java470–506,560–588 and
// Throwable.java851–867. Oracle GPLv2 Classpath exception.
// Logical retained selected arrays/fields; physical VM/monitor/class/
// module and static witness backing remains unbound.
package silicon
type sourceJavaStackTraceElement struct{
 self *sourceJavaStackTraceElement
 declaringClassObject any
 classLoaderName,moduleName,moduleVersion,declaringClass,methodName,fileName *string
 lineNumber int32
 format byte
}
type sourceJavaStackTraceArray struct{self *sourceJavaStackTraceArray;elements []*sourceJavaStackTraceElement}
func(a *sourceJavaStackTraceArray)known()bool{
 if a==nil||a.self!=a{return false}
 for _,e:=range a.elements{if e==nil||e.self!=e{return false}};return true
}
type sourceJavaStackTraceNative struct{
 self *sourceJavaStackTraceNative
 throwableNative *sourceJavaThrowableNative
 initStackTraceElements func(*sourceJavaStackTraceArray,any,int32)bool
 monitor func(*sourceJavaStackTraceElement,func()bool)bool
 getClassLoader0 func(any)(any,bool)
 getModule func(any)(any,bool)
 isBuiltinClassLoader func(any)(bool,bool)
 isHashedInJavaBase func(any)(bool,bool)
}
func(w *sourceJavaStackTraceNative)known()bool{return w!=nil&&w.self==w&&w.throwableNative.known()&&w.initStackTraceElements!=nil&&w.monitor!=nil&&w.getClassLoader0!=nil&&w.getModule!=nil&&w.isBuiltinClassLoader!=nil&&w.isHashedInJavaBase!=nil}
func sourceJavaStackTraceComputeFormat(e *sourceJavaStackTraceElement,w *sourceJavaStackTraceNative)bool{
 if e==nil||e.self!=e||!w.known(){return false}
 return w.monitor(e,func()bool{
  defer func(){e.declaringClassObject=nil}() // actual original finally
  cls:=e.declaringClassObject;if cls==nil{return false}
  loader,k:=w.getClassLoader0(cls);if !k{return false}
  module,k:=w.getModule(cls);if !k||module==nil{return false}
  bits:=byte(0)
  builtin,k:=w.isBuiltinClassLoader(loader);if !k{return false};if builtin{bits|=0x1}
  hashed,k:=w.isHashedInJavaBase(module);if !k{return false};if hashed{bits|=0x2}
  e.format=bits;return true
 })
}
func sourceJavaStackTraceOf(backtrace any,depth int32,w *sourceJavaStackTraceNative)(*sourceJavaStackTraceArray,bool){
 if !w.known()||backtrace==nil||depth<0||depth>1048576{return nil,false}
 a:=&sourceJavaStackTraceArray{elements:make([]*sourceJavaStackTraceElement,int(depth))};a.self=a
 for i:=range a.elements{e:=&sourceJavaStackTraceElement{};e.self=e;a.elements[i]=e}
 if !w.initStackTraceElements(a,backtrace,depth)||!a.known(){return nil,false}
 // Original StackTraceElement.of(array) after actual VM fills every
 // frame, independently computes format on each original element.
 for _,e:=range a.elements{if !sourceJavaStackTraceComputeFormat(e,w){return nil,false}}
 return a,true
}
func(x *sourceJavaThrowable)getOurStackTrace(w *sourceJavaStackTraceNative)(*sourceJavaStackTraceArray,bool){
 if !x.known()||!w.known()||w.throwableNative!=x.native{return nil,false}
 sentinel,k:=x.native.statics.unassignedStack.(*sourceJavaStackTraceArray);if !k||!sentinel.known()||len(sentinel.elements)!=0{return nil,false}
 var result *sourceJavaStackTraceArray
 ok:=x.native.monitor(x,func()bool{
  var current *sourceJavaStackTraceArray
  if x.stackTrace!=nil{var k bool;current,k=x.stackTrace.(*sourceJavaStackTraceArray);if !k||!current.known(){return false}}
  if current==sentinel||current==nil{
   if x.backtrace!=nil{a,k:=sourceJavaStackTraceOf(x.backtrace,x.depth,w);if !k{return false};x.stackTrace=a;current=a}else{result=sentinel;return true}
  }
  result=current;return true
 })
 return result,ok
}
func(x *sourceJavaThrowable)getStackTrace(w *sourceJavaStackTraceNative)(*sourceJavaStackTraceArray,bool){
 a,k:=x.getOurStackTrace(w);if !k||!a.known(){return nil,false}
 // Original clone after monitor returns, fresh logical array even
 // length zero, retains exact original StackTraceElement references.
 out:=&sourceJavaStackTraceArray{elements:make([]*sourceJavaStackTraceElement,len(a.elements))};out.self=out;copy(out.elements,a.elements)
 return out,true
}
