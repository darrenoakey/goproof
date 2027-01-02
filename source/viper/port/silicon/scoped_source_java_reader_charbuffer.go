// Selected OpenJDK21 Reader.read(CharBuffer)/StringReader.read(char[]).
// GPL2+Classpath original; physical monitor/array/source String held.
package silicon
type sourceReaderCharArray struct{self *sourceReaderCharArray;length func()(int32,bool)}
func(a *sourceReaderCharArray)known()bool{return a!=nil&&a.self==a&&a.length!=nil}
type sourceStringReaderEffects struct{
 self *sourceStringReaderEffects;reader *sourceJavaStringReader
 monitor func(*sourceJavaStringReader,func()bool)bool
 getChars func(*sourceJavaStringReader,int32,int32,*sourceReaderCharArray,int32)bool
}
func(w *sourceStringReaderEffects)known(r *sourceJavaStringReader)bool{return w!=nil&&w.self==w&&w.reader==r&&sourceJavaStringReaderKnown(r)&&w.monitor!=nil&&w.getChars!=nil}
func sourceStringReaderRead(r *sourceJavaStringReader,array *sourceReaderCharArray,offset,length int32,w *sourceStringReaderEffects)(int32,bool){
 if !w.known(r)||!array.known(){return 0,false}
 var result int32;called,completed:=false,false
 ok:=w.monitor(r.lock,func()bool{
  if called{return false};called=true
  // Original synchronized(lock), ensureOpen, checkFromIndexSize.
  if !sourceJavaStringReaderKnown(r)||r.closed{return false}
  capacity,k:=array.length();if !k||offset<0||length<0||offset>capacity||length>capacity-offset{return false}
  if length==0{result=0;completed=true;return true}
  if r.next>=r.length{result= -1;completed=true;return true}
  n:=r.length-r.next;if length<n{n=length}
  if !w.getChars(r,r.next,r.next+n,array,offset){return false};r.next+=n;result=n;completed=true;return true
 });return result,ok&&called&&completed
}
type sourceReaderCharBufferEffects struct{
 self *sourceReaderCharBufferEffects;reader *sourceJavaStringReader;stringReader *sourceStringReaderEffects
 isReadOnly,hasArray func(any)(bool,bool)
 array func(any)(*sourceReaderCharArray,bool)
 position,limit,arrayOffset,remaining func(any)(int32,bool)
 setPosition func(any,int32)bool
 newArray func(int32)(*sourceReaderCharArray,bool)
 put func(any,*sourceReaderCharArray,int32,int32)bool
}
func(w *sourceReaderCharBufferEffects)known(r *sourceJavaStringReader)bool{return w!=nil&&w.self==w&&w.reader==r&&w.stringReader.known(r)&&w.isReadOnly!=nil&&w.hasArray!=nil&&w.array!=nil&&w.position!=nil&&w.limit!=nil&&w.arrayOffset!=nil&&w.remaining!=nil&&w.setPosition!=nil&&w.newArray!=nil&&w.put!=nil}
func sourceReaderReadCharBuffer(r *sourceJavaStringReader,target any,w *sourceReaderCharBufferEffects)(int32,bool){
 if !w.known(r)||target==nil{return 0,false}
 readonly,k:=w.isReadOnly(target);if !k||readonly{return 0,false}
 hasArray,k:=w.hasArray(target);if !k{return 0,false}
 if hasArray{
  array,k:=w.array(target);if !k||!array.known(){return 0,false}
  position,k:=w.position(target);if !k{return 0,false};limit,k:=w.limit(target);if !k{return 0,false};rem:=limit-position;if rem<0{rem=0}
  offset,k:=w.arrayOffset(target);if !k{return 0,false};offset+=position
  n,k:=sourceStringReaderRead(r,array,offset,rem,w.stringReader);if !k{return 0,false}
  if n>0&&!w.setPosition(target,position+n){return 0,false};return n,true
 }
 length,k:=w.remaining(target);if !k{return 0,false};array,k:=w.newArray(length);if !k||!array.known(){return 0,false}
 n,k:=sourceStringReaderRead(r,array,0,length,w.stringReader);if !k{return 0,false}
 if n>0&&!w.put(target,array,0,n){return 0,false};return n,true
}
