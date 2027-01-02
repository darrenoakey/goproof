// Selected JDK21+35 PublicMethods.MethodList.merge.
// OpenJDK GPLv2 Classpath Exception; publication held.
// Original Class.isInterface/isAssignableFrom callbacks require actual
// class metadata; no inferred Go hierarchy.
package scallop
type sourceScallopPublicMethodList struct{
 method *sourceScallopReflectMethodRoot
 next *sourceScallopPublicMethodList
}
type sourceScallopMethodClassLaw struct{
 isInterface func(*SourceScallopReflectClass)(bool,bool)
 isAssignableFrom func(*SourceScallopReflectClass,*SourceScallopReflectClass)(bool,bool)
}
func sourceScallopMethodListMerge(head *sourceScallopPublicMethodList,method *sourceScallopReflectMethodRoot,law sourceScallopMethodClassLaw)(*sourceScallopPublicMethodList,bool){
 if !sourceScallopReflectMethodRootKnown(method)||method.root!=nil||law.isInterface==nil||law.isAssignableFrom==nil{return nil,false}
 dclass,rtype:=method.metadata.declaring,method.metadata.returnType
 var prev *sourceScallopPublicMethodList
 for l:=head;l!=nil;l=l.next{
  xmethod:=l.method
  if !sourceScallopReflectMethodRootKnown(xmethod)||xmethod.root!=nil{return nil,false}
  if rtype==xmethod.metadata.returnType{
   xdclass:=xmethod.metadata.declaring
   a,known:=law.isInterface(dclass);if !known{return nil,false}
   b,known:=law.isInterface(xdclass);if !known{return nil,false}
   if a==b{
    yes,known:=law.isAssignableFrom(dclass,xdclass);if !known{return nil,false}
    if yes{return head,true}
    yes,known=law.isAssignableFrom(xdclass,dclass);if !known{return nil,false}
    if yes{
     if prev!=nil{prev.next=l.next}else{head=l.next}
    }else{prev=l}
   }else{
    // Original else-if independently repeats dclass.isInterface.
    isInterface,known:=law.isInterface(dclass);if !known{return nil,false}
    if isInterface{return head,true}
    if prev!=nil{prev.next=l.next}else{head=l.next}
   }
  }else{prev=l}
 }
 added:=&sourceScallopPublicMethodList{method:method}
 if prev==nil{head=added}else{prev.next=added}
 return head,true
}
func sourceScallopMethodListLength(head *sourceScallopPublicMethodList)int32{
 // Actual nonnull MethodList.length: starts at one then next.
 n:=int32(1)
 for ml:=head.next;ml!=nil;ml=ml.next{n++}
 return n
}
