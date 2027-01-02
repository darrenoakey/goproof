// Selected JDK21+35 PublicMethods.Key and Java Arrays.
// OpenJDK GPLv2 Classpath Exception; publication held.
// Actual interned name/class hash and retained array identity witnesses
// are mandatory; no fabricated ordinal/name hash or native map fallback.
package scallop
type sourceScallopPublicMethodKey struct{
 name *SourceScallopReflectName
 ptypes []*SourceScallopReflectClass
}
type sourceScallopMethodKeyLaw struct{
 // Key companion static ReflectionFactory, actual class initialization
 // and original retained shared parameter array identity held.
 factory func()bool
 sameArray func([]*SourceScallopReflectClass,[]*SourceScallopReflectClass)(bool,bool)
 nameIdentityHash func(*SourceScallopReflectName)(int32,bool)
 classHash func(*SourceScallopReflectClass)(int32,bool)
}
func sourceScallopNewPublicMethodKey(m *SourceScallopReflectMethod,law sourceScallopMethodKeyLaw)(*sourceScallopPublicMethodKey,bool){
 if !m.known()||law.factory==nil||!law.factory(){return nil,false}
 // Original Key.getName then ReflectionFactory shared parameter types.
 return &sourceScallopPublicMethodKey{name:m.name,ptypes:m.parameterTypes},true
}
func sourceScallopMethodKeyEqual(a,b *sourceScallopPublicMethodKey,law sourceScallopMethodKeyLaw)(bool,bool){
 if a==nil||b==nil||law.sameArray==nil{return false,false}
 if a==b{return true,true}
 if a.name!=b.name{return false,true}
 // Arrays.equals(Object[]): reference identity, null, then lengths.
 same,known:=law.sameArray(a.ptypes,b.ptypes);if !known{return false,false}
 if same{return true,true}
 if a.ptypes==nil||b.ptypes==nil{return false,true}
 if len(a.ptypes)!=len(b.ptypes){return false,true}
 for i,x:=range a.ptypes{
  y:=b.ptypes[i]
  // Actual selected Class objects retain java.lang.Object reference
  // equality, including null element for generic Arrays.equals.
  if x!=nil&&x.self!=x||y!=nil&&y.self!=y{return false,false}
  if x!=y{return false,true}
 }
 return true,true
}
func sourceScallopMethodKeyHash(k *sourceScallopPublicMethodKey,law sourceScallopMethodKeyLaw)(int32,bool){
 if k==nil||k.name==nil||k.name.self!=k.name||law.nameIdentityHash==nil||law.classHash==nil{return 0,false}
 // Original System.identityHashCode(name) before Arrays.hashCode(ptypes).
 h,known:=law.nameIdentityHash(k.name);if !known{return 0,false}
 result:=int32(0)
 if k.ptypes!=nil{
  result=1
  for _,element:=range k.ptypes{
   elemHash:=int32(0)
   if element!=nil{
    if element.self!=element{return 0,false}
    elemHash,known=law.classHash(element);if !known{return 0,false}
   }
   result=31*result+elemHash
  }
 }
 return h+31*result,true
}
