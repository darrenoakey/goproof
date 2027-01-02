// Selected JDK21+35 UnixPath.initOffsets/getFileName/toString.
// OpenJDK GPLv2 Classpath Exception; publication held.
// Logical selected byte-array and actual decode/normalize witnesses.
package rt
func sourceUnixPathOffsets(p *Path)([]int,bool){
 if !SourceDefaultUnixPathMarkedKnown(p){return nil,false}
 o:=p.sourceUnix
 if o.offsets==nil{
    count,index:=0,0
    if len(o.bytes)==0{count=1}else{
       for index<len(o.bytes){
          c:=o.bytes[index];index++
          if c!='/'{count++;for index<len(o.bytes)&&o.bytes[index]!='/'{index++}}
       }
    }
    result:=make([]int,count)
    count,index=0,0
    for index<len(o.bytes){
       c:=o.bytes[index]
       if c=='/'{index++}else{
          result[count]=index;count++;index++
          for index<len(o.bytes)&&o.bytes[index]!='/'{index++}
       }
    }
    // Selected single-threaded logical owner; actual synchronized
    // publication/physical JVM array semantics remain held.
    if o.offsets==nil{o.offsets=result}
 }
 return o.offsets,true
}
func SourceUnixPathFileName(p *Path)(*Path,bool){
 offsets,k:=sourceUnixPathOffsets(p);if !k{return nil,false}
 o:=p.sourceUnix
 count:=len(offsets)
 if count==0{return nil,true}
 if count==1&&len(o.bytes)>0&&o.bytes[0]!='/'{return p,true}
 last:=offsets[count-1];if last<0||last>len(o.bytes){return nil,false}
 length:=len(o.bytes)-last
 result:=make([]byte,length);copy(result,o.bytes[last:])
 n:=&Path{p:string(result)}
 n.sourceUnix=&sourceUnixPathFields{self:n,fs:o.fs,bytes:result}
 return n,true
}
func sourceBindUnixJavaPathString(fs *SourceUnixDefaultFileSystem,decode func([]byte,any)(string,bool),normalize func(string)(string,bool))bool{
 if !sourceUnixFileSystemKnown(fs)||decode==nil||normalize==nil||fs.decodeJavaString!=nil||fs.normalizeJavaPath!=nil{return false}
 fs.decodeJavaString=decode;fs.normalizeJavaPath=normalize;return true
}
func SourceUnixPathString(p *Path)(string,bool){
 if !SourceDefaultUnixPathMarkedKnown(p){return "",false}
 o:=p.sourceUnix
 if o.stringValue==nil{
    fs:=o.fs
    if fs.decodeJavaString==nil||fs.normalizeJavaPath==nil{return "",false}
    // Original Util.toString(path): JNU encoding then actual
    // String(byte[],charset) before normalizeJavaPath.
    charset,k:=fs.jnuEncoding();if !k||charset==nil{return "",false}
    decoded,k:=fs.decodeJavaString(o.bytes,charset);if !k{return "",false}
    value,k:=fs.normalizeJavaPath(decoded);if !k{return "",false}
    // Selected original admitted ASCII equal value, no inference of
    // native/Java normalization or string identity.
    if value!=p.p{return "",false}
    o.stringValue=&value
 }
 return *o.stringValue,true
}
