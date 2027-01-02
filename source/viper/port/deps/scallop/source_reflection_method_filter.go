// Selected JDK21+35 Reflection.filterMethods/filter.
// OpenJDK GPLv2 Classpath Exception; publication held.
// Actual filter map/set and reflective component-class allocation
// witnesses must be supplied from original source, not guessed.
package scallop
type sourceScallopMethodFilterNames struct{
 contains func(string)(bool,bool)
}
type sourceScallopMethodFilterMap struct{
 get func(*SourceScallopReflectClass)(*sourceScallopMethodFilterNames,bool)
}
type sourceScallopMethodFilterLaw struct{
 filterMap func()(*sourceScallopMethodFilterMap,bool)
 // Actual members[0].getClass() and Array.newInstance(memberType,n)
 // selected Method[] root owner allocation delegated to actual witness.
 memberType func(*sourceScallopReflectMethodRoot)(*SourceScallopReflectClass,bool)
 newArray func(*SourceScallopReflectClass,int)(*sourceScallopReflectMethodRootArray,bool)
}
func sourceScallopMethodRootArrayKnown(x *sourceScallopReflectMethodRootArray)bool{return x!=nil&&x.self==x}
func sourceScallopReflectionFilterMethods(clazz *SourceScallopReflectClass,methods *sourceScallopReflectMethodRootArray,law sourceScallopMethodFilterLaw)(*sourceScallopReflectMethodRootArray,bool){
 if clazz==nil||clazz.self!=clazz||!sourceScallopMethodRootArrayKnown(methods)||law.filterMap==nil{return nil,false}
 // Original methodFilterMap null bootstrap returns actual input.
 first,known:=law.filterMap();if !known{return nil,false}
 if first==nil{return methods,true}
 // Original second static methodFilterMap read before get(clazz).
 next,known:=law.filterMap();if !known||next==nil||next.get==nil{return nil,false}
 names,known:=next.get(clazz);if !known{return nil,false}
 if names==nil||len(methods.values)==0{return methods,true}
 if names.contains==nil||law.memberType==nil||law.newArray==nil{return nil,false}
 memberType,known:=law.memberType(methods.values[0]);if !known||memberType==nil||memberType.self!=memberType{return nil,false}
 wildcard,known:=names.contains("*");if !known{return nil,false}
 if wildcard{
  out,known:=law.newArray(memberType,0)
  return out,known&&sourceScallopMethodRootArrayKnown(out)&&len(out.values)==0
 }
 count:=0
 for _,member:=range methods.values{
  if !sourceScallopReflectMethodRootKnown(member){return nil,false}
  filtered,known:=names.contains(member.metadata.name.value);if !known{return nil,false}
  if !filtered{count++}
 }
 out,known:=law.newArray(memberType,count);if !known||!sourceScallopMethodRootArrayKnown(out)||len(out.values)!=count{return nil,false}
 i:=0
 for _,member:=range methods.values{
  if !sourceScallopReflectMethodRootKnown(member){return nil,false}
  filtered,known:=names.contains(member.metadata.name.value);if !known{return nil,false}
  if !filtered{
   if i>=len(out.values){return nil,false}
   out.values[i]=member;i++
  }
 }
 return out,i==count
}
