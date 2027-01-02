// Scala 2.13.18 Predef.wrapRefArray: actual fresh selected three
// reference varargs, same logical ArraySeq.ofRef backing.
package sourcearrayseq
func WrapSourceRefTriple[A any](a,b,c A,witness func(A,A,A)bool)(ArraySeq[A],bool){
 if witness==nil||!witness(a,b,c){return ArraySeq[A]{},false}
 return ArraySeq[A]{owner:&sourceArray{values:[]any{a,b,c}}},true
}
