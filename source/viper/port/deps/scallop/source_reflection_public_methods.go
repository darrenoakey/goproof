// Selected JDK21+35 PublicMethods.merge/toArray and LinkedHashMap
// values/forward iterator, original actual root Method objects retained.
// OpenJDK GPLv2 Classpath Exception; publication/licensing held.
package scallop
type sourceScallopMethodMapValues struct{
 owner *sourceScallopMethodMap
 reversed bool
}
type sourceScallopMethodValueIterator struct{
 owner *sourceScallopMethodMap
 next,current *sourceScallopMethodMapEntry
 expectedModCount int32
 reversed bool
}
func(m *sourceScallopMethodMap)valuesView()(*sourceScallopMethodMapValues,bool){
 if !m.known(){return nil,false}
 vs:=m.values
 if vs==nil{vs=&sourceScallopMethodMapValues{owner:m,reversed:false};m.values=vs}
 return vs,vs.owner==m&&!vs.reversed
}
func(v *sourceScallopMethodMapValues)iterator()(*sourceScallopMethodValueIterator,bool){
 if v==nil||!v.owner.known()||v.reversed{return nil,false}
 return &sourceScallopMethodValueIterator{owner:v.owner,next:v.owner.head,expectedModCount:v.owner.modCount,reversed:false},true
}
func(i *sourceScallopMethodValueIterator)hasNext()bool{return i.next!=nil}
func(i *sourceScallopMethodValueIterator)nextValue()(*sourceScallopPublicMethodList,bool){
 e:=i.next
 if i.owner.modCount!=i.expectedModCount||e==nil{return nil,false}
 i.current=e
 i.next=e.after
 return e.value,true
}
type sourceScallopPublicMethods struct{
 self *sourceScallopPublicMethods
 methods *sourceScallopMethodMap
 methodCount int32
 classLaw sourceScallopMethodClassLaw
}
func sourceScallopNewPublicMethods(keyLaw sourceScallopMethodKeyLaw,classLaw sourceScallopMethodClassLaw)*sourceScallopPublicMethods{
 x:=&sourceScallopPublicMethods{methods:sourceScallopNewMethodMap(keyLaw),classLaw:classLaw}
 x.self=x
 return x
}
func(x *sourceScallopPublicMethods)known()bool{return x!=nil&&x.self==x&&x.methods.known()}
func(x *sourceScallopPublicMethods)merge(method *sourceScallopReflectMethodRoot)bool{
 if !x.known()||!sourceScallopReflectMethodRootKnown(method)||method.root!=nil{return false}
 key,known:=sourceScallopNewPublicMethodKey(method.metadata,x.methods.law);if !known{return false}
 existing,known:=x.methods.get(key);if !known{return false}
 xLen:=int32(0)
 if existing!=nil{xLen=sourceScallopMethodListLength(existing)}
 merged,known:=sourceScallopMethodListMerge(existing,method,x.classLaw)
 if !known||merged==nil{return false}
 x.methodCount+=sourceScallopMethodListLength(merged)-xLen
 // Original replacement only when head identity changed.
 if merged!=existing{if _,known=x.methods.put(key,merged);!known{return false}}
 return true
}
func(x *sourceScallopPublicMethods)toArray()(*sourceScallopReflectMethodRootArray,bool){
 if !x.known()||x.methodCount<0||x.methodCount>1<<20{return nil,false}
 // Actual new Method[methodCount] occurs before values view/iterator.
 array:=&sourceScallopReflectMethodRootArray{values:make([]*sourceScallopReflectMethodRoot,int(x.methodCount))}
 array.self=array
 i:=0
 values,known:=x.methods.valuesView();if !known{return nil,false}
 iter,known:=values.iterator();if !known{return nil,false}
 for iter.hasNext(){
  ml,known:=iter.nextValue();if !known{return nil,false}
  for ;ml!=nil;ml=ml.next{
   if i>=len(array.values)||!sourceScallopReflectMethodRootKnown(ml.method)||ml.method.root!=nil{return nil,false}
   array.values[i]=ml.method;i++
  }
 }
 return array,i==len(array.values)
}
