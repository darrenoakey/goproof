// OpenJDK 21+35 Throwable.java selected inherited constructor,
// fillInStackTrace, getCause, getMessage and toString.
// Oracle GPLv2 Classpath exception. Actual static/VM/class/monitor
// witnesses mandatory; physical stack backing and publication held.
package silicon
type sourceJavaThrowableStatic struct{
 self *sourceJavaThrowableStatic
 unassignedStack any
 suppressedSentinel any
}
type sourceJavaThrowableNative struct{
 self *sourceJavaThrowableNative
 statics *sourceJavaThrowableStatic
 monitor func(*sourceJavaThrowable,func()bool)bool
 fillInStackTrace0 func(*sourceJavaThrowable,int32)bool
 className func(*sourceJavaThrowable)(string,bool)
}
type sourceJavaThrowable struct{
 self *sourceJavaThrowable
 native *sourceJavaThrowableNative
 backtrace any
 detailMessage *string // logical nullable String; physical String held
 cause *sourceJavaThrowable
 stackTrace any
 depth int32
 suppressedExceptions any
}
func(n *sourceJavaThrowableNative)known()bool{return n!=nil&&n.self==n&&n.statics!=nil&&n.statics.self==n.statics&&n.statics.unassignedStack!=nil&&n.statics.suppressedSentinel!=nil&&n.monitor!=nil&&n.fillInStackTrace0!=nil&&n.className!=nil}
func(x *sourceJavaThrowable)known()bool{return x!=nil&&x.self==x&&x.native.known()}
func(x *sourceJavaThrowable)fillInStackTrace()bool{
 if !x.known(){return false}
 n:=x.native
 return n.monitor(x,func()bool{
  if x.stackTrace!=nil||x.backtrace!=nil{
   if !n.fillInStackTrace0(x,0){return false};x.stackTrace=n.statics.unassignedStack
  }
  return true
 })
}
func sourceNewJavaThrowable(n *sourceJavaThrowableNative,message *string,cause *sourceJavaThrowable,explicitCause bool)(*sourceJavaThrowable,bool){
 if !n.known()||cause!=nil&&!cause.known(){return nil,false}
 // Original zero/null fields, cause=this before retained static array
 // and suppressed sentinel (actual static class initialization held).
 x:=&sourceJavaThrowable{native:n};x.self=x;x.cause=x;x.stackTrace=n.statics.unassignedStack;x.depth=0;x.suppressedExceptions=n.statics.suppressedSentinel
 // Inherited Throwable(String) or (String,Throwable) virtual method
 // selected default fill before independent detail and cause assignment.
 if !x.fillInStackTrace(){return nil,false};x.detailMessage=message
 if explicitCause{x.cause=cause}
 return x,true
}
func(x *sourceJavaThrowable)getCause()(*sourceJavaThrowable,bool){
 if !x.known(){return nil,false};var cause *sourceJavaThrowable
 ok:=x.native.monitor(x,func()bool{if x.cause!=x{cause=x.cause};return true})
 return cause,ok
}
func(x *sourceJavaThrowable)getMessage()(*string,bool){if !x.known(){return nil,false};return x.detailMessage,true}
func(x *sourceJavaThrowable)getLocalizedMessage()(*string,bool){return x.getMessage()}
func(x *sourceJavaThrowable)toString()(string,bool){
 if !x.known(){return "",false};name,k:=x.native.className(x);if !k{return "",false}
 message,k:=x.getLocalizedMessage();if !k{return "",false}
 if message!=nil{return name+": "+*message,true};return name,true
}
