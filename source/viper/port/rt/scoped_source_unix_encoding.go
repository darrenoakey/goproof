// Selected JDK21+35 MacOSXFileSystem.normalizeNativePath,
// Util.jnuEncoding and String.getBytesNoRepl selected Latin1 ASCII.
// OpenJDK GPLv2 Classpath Exception; publication held.
// Actual retained Java String backing and Charset singleton identity
// required. No Go byte conversion or guessed charset.
package rt
type sourceJavaStringEncodingOwner struct{
 self *sourceJavaStringEncodingOwner
 value []byte
 coder byte
}
type sourceJavaCharsetOwner struct{self *sourceJavaCharsetOwner}
type sourceJavaNoReplEncoding struct{
 self *sourceJavaNoReplEncoding
 utf8,latin1,ascii *sourceJavaCharsetOwner
}
func sourceJavaCharsetKnown(x *sourceJavaCharsetOwner)bool{return x!=nil&&x.self==x}
func sourceJavaCountPositives(a []byte,off,n int)(int,bool){
 if a==nil||off<0||n<0||off>len(a)||n>len(a)-off{return 0,false}
 limit:=off+n
 for i:=off;i<limit;i++{if int8(a[i])<0{return i-off,true}}
 return n,true
}
func sourceJavaStringGetBytesNoRepl(x *sourceJavaStringEncodingOwner,cs *sourceJavaCharsetOwner,law *sourceJavaNoReplEncoding)([]byte,bool){
 if x==nil||x.self!=x||x.value==nil||law==nil||law.self!=law||!sourceJavaCharsetKnown(cs)||!sourceJavaCharsetKnown(law.utf8)||!sourceJavaCharsetKnown(law.latin1)||!sourceJavaCharsetKnown(law.ascii){return nil,false}
 val:=x.value;coder:=x.coder // original ordered actual String getters
 if cs==law.utf8{
  if coder==0{
   positives,known:=sourceJavaCountPositives(val,0,len(val));if !known{return nil,false}
   if positives==len(val){return val,true}
  }
  // Actual UTF8 encoding non-ASCII/UTF16 held, no native substitute.
  return nil,false
 }
 if cs==law.latin1{
  if coder==0{return val,true}
  return nil,false
 }
 if cs==law.ascii&&coder==0{
  positives,known:=sourceJavaCountPositives(val,0,len(val));if !known{return nil,false}
  if positives==len(val){return val,true}
 }
 return nil,false
}
func sourceMacNormalizeNativePath(path string,normalizeFilePaths bool)(string,bool){
 if normalizeFilePaths{
  // Selected actual ASCII path: original charAt loop checks >0x80;
  // Unicode native normalization callback remains held.
  for i:=0;i<len(path);i++{if path[i]>0x7f{return "",false}}
 }
 return path,true
}
func sourceNewUnixFileSystemEncoding(normalizeFilePaths func()(bool,bool),jnuEncoding func()(*sourceJavaCharsetOwner,bool),stringOwner func(string)(*sourceJavaStringEncodingOwner,bool),law *sourceJavaNoReplEncoding)(*SourceUnixDefaultFileSystem,bool){
 if normalizeFilePaths==nil||jnuEncoding==nil||stringOwner==nil||law==nil||law.self!=law{return nil,false}
 fs:=&SourceUnixDefaultFileSystem{
  normalizeNativePath:func(path string)(string,bool){mode,known:=normalizeFilePaths();if !known{return "",false};return sourceMacNormalizeNativePath(path,mode)},
  jnuEncoding:func()(any,bool){cs,known:=jnuEncoding();return cs,known&&sourceJavaCharsetKnown(cs)},
  getBytesNoRepl:func(path string,charset any)([]byte,bool){
   cs,ok:=charset.(*sourceJavaCharsetOwner);if !ok{return nil,false}
   x,known:=stringOwner(path);if !known||x==nil||x.self!=x||x.coder!=0||x.value==nil||string(x.value)!=path{return nil,false}
   return sourceJavaStringGetBytesNoRepl(x,cs,law)
  },
 }
 fs.self=fs
 return fs,true
}
