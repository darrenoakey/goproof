// Selected JDK21+35 Paths.get -> Path.of -> FileSystems.getDefault ->
// UnixFileSystem.getPath and UnixPath.normalizeAndCheck/encode.
// OpenJDK GPLv2 Classpath Exception; publication held.
// Actual default filesystem, native normalization and JNU charset
// remain required witnesses. Selected normalized non-NUL ASCII only.
package rt
import "strings"
type SourceUnixDefaultFileSystem struct{
 self *SourceUnixDefaultFileSystem
 normalizeNativePath func(string)(string,bool)
 jnuEncoding func()(any,bool)
 getBytesNoRepl func(string,any)([]byte,bool)
 decodeJavaString func([]byte,any)(string,bool)
 normalizeJavaPath func(string)(string,bool)
}
type SourceDefaultUnixPaths struct{
 self *SourceDefaultUnixPaths
 moduleSystemInited func()(bool,bool)
 defaultHolder func()(*SourceUnixDefaultFileSystem,bool)
 platformDefault func()(*SourceUnixDefaultFileSystem,bool)
}
type sourceUnixPathFields struct{
 self *Path
 fs *SourceUnixDefaultFileSystem
 bytes []byte
 offsets []int
 stringValue *string
}
func sourceUnixFileSystemKnown(x *SourceUnixDefaultFileSystem)bool{return x!=nil&&x.self==x&&x.normalizeNativePath!=nil&&x.jnuEncoding!=nil&&x.getBytesNoRepl!=nil}
func sourceUnixPathNormalize(input string,n,off int)(string,bool){
 if n==0{return input,true}
 for n>0&&input[n-1]=='/'{n--}
 if n==0{return "/",true}
 var b strings.Builder
 b.Grow(len(input))
 if off>0{b.WriteString(input[:off])}
 var prev byte
 for i:=off;i<n;i++{
  c:=input[i]
  if c=='/'&&prev=='/'{continue}
  if c==0||c>0x7f{return "",false}
  b.WriteByte(c);prev=c
 }
 return b.String(),true
}
func sourceUnixPathNormalizeAndCheck(input string)(string,bool){
 n:=len(input)
 var prev byte
 for i:=0;i<n;i++{
  c:=input[i]
  if c=='/'&&prev=='/'{return sourceUnixPathNormalize(input,n,i-1)}
  if c==0||c>0x7f{return "",false}
  prev=c
 }
 if prev=='/'{return sourceUnixPathNormalize(input,n,n-1)}
 return input,true
}
func sourceUnixPathGet(fs *SourceUnixDefaultFileSystem,first string,more []string)(*Path,bool){
 if !sourceUnixFileSystemKnown(fs){return nil,false}
 // Original non-null first (Go selected String input), independent
 // no-varargs path retains first; otherwise original builder ordering.
 path:=first
 if len(more)>0{
  var b strings.Builder
  b.WriteString(first)
  for _,segment:=range more{
   if segment!=""{
    if b.Len()>0{b.WriteByte('/')}
    b.WriteString(segment)
   }
  }
  path=b.String()
 }
 normalized,known:=sourceUnixPathNormalizeAndCheck(path);if !known{return nil,false}
 // UnixPath.encode: original filesystem-native normalize, encoding
 // getter, then JLA.getBytesNoRepl. No native fallback.
 native,known:=fs.normalizeNativePath(normalized);if !known||native!=normalized{return nil,false}
 encoding,known:=fs.jnuEncoding();if !known||encoding==nil{return nil,false}
 encoded,known:=fs.getBytesNoRepl(native,encoding);if !known||encoded==nil||string(encoded)!=native{return nil,false}
 result:=&Path{p:native}
 result.sourceUnix=&sourceUnixPathFields{self:result,fs:fs,bytes:encoded}
 return result,true
}
func SourceDefaultUnixPathMarkedKnown(p *Path)bool{
 return p!=nil&&p.sourceUnix!=nil&&p.sourceUnix.self==p&&p.fs==nil&&sourceUnixFileSystemKnown(p.sourceUnix.fs)&&p.sourceUnix.bytes!=nil&&string(p.sourceUnix.bytes)==p.p
}
func SourceDefaultUnixPathGet(o *SourceDefaultUnixPaths,first string,more []string)(*Path,bool){
 if o==nil||o.self!=o||o.moduleSystemInited==nil||o.defaultHolder==nil||o.platformDefault==nil{return nil,false}
 // Original FileSystems.getDefault module system branch before actual
 // filesystem getPath. Holder and platform providers remain deferred.
 inited,known:=o.moduleSystemInited();if !known{return nil,false}
 var fs *SourceUnixDefaultFileSystem
 if inited{fs,known=o.defaultHolder()}else{fs,known=o.platformDefault()}
 if !known{return nil,false}
 return sourceUnixPathGet(fs,first,more)
}
