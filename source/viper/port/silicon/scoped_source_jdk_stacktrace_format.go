// OpenJDK21+35 StackTraceElement.java362–405,498–506.
// Oracle GPLv2 Classpath exception. Selected logical UTF16 value and
// original StringBuilder append order; physical Java backing held.
package silicon
import("strconv";"strings";"unicode/utf8")
func sourceJavaNullableStringLength(s *string)(int32,bool){
 if s==nil{return 0,true};if !utf8.ValidString(*s){return 0,false}
 var n int32;for _,r:=range *s{if r>0xffff{n+=2}else{n++}};return n,true
}
type sourceStackTraceStringBuilder struct{capacity int32;value strings.Builder;length int32}
func(b *sourceStackTraceStringBuilder)append(s string){
 b.value.WriteString(s);for _,r:=range s{if r>0xffff{b.length+=2}else{b.length++}}
}
func(e *sourceJavaStackTraceElement)toString()(string,bool){
 if e==nil||e.self!=e||e.declaringClass==nil||e.methodName==nil{return "",false}
 loader,k:=sourceJavaNullableStringLength(e.classLoaderName);if !k{return "",false}
 module,k:=sourceJavaNullableStringLength(e.moduleName);if !k{return "",false}
 version,k:=sourceJavaNullableStringLength(e.moduleVersion);if !k{return "",false}
 declaring,k:=sourceJavaNullableStringLength(e.declaringClass);if !k{return "",false}
 method,k:=sourceJavaNullableStringLength(e.methodName);if !k{return "",false}
 file,k:=sourceJavaNullableStringLength(e.fileName);if !k{return "",false}
 // Original estimatedLength exact signed Int sum and max(UNKNOWN_SOURCE.length, file.length).
 maxFile:=int32(14);if file>maxFile{maxFile=file}
 estimated:=loader+1+module+1+version+1+declaring+1+method+1+maxFile+1+12
 if estimated<0{return "",false}
 sb:=&sourceStackTraceStringBuilder{capacity:estimated}
 if e.format&0x1!=0x1&&e.classLoaderName!=nil&&*e.classLoaderName!=""{sb.append(*e.classLoaderName);sb.append("/")}
 if e.moduleName!=nil&&*e.moduleName!=""{
  sb.append(*e.moduleName)
  if e.format&0x2!=0x2&&e.moduleVersion!=nil&&*e.moduleVersion!=""{sb.append("@");sb.append(*e.moduleVersion)}
 }
 if sb.length>0{sb.append("/")}
 sb.append(*e.declaringClass);sb.append(".");sb.append(*e.methodName);sb.append("(")
 if e.lineNumber==-2{sb.append("Native Method")}else if e.fileName==nil{sb.append("Unknown Source")}else{
  sb.append(*e.fileName)
  if e.lineNumber>=0{sb.append(":");sb.append(strconv.FormatInt(int64(e.lineNumber),10))}
 }
 sb.append(")")
 return sb.value.String(),true
}
