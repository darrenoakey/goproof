// Scala2.13.18 mutable JSetWrapper / JListWrapper, Set and
// MurmurHash3; EPFL/Lightbend Apache 2.0. JDK21+35 Vector/HashSet
// logical source iteration, physical backing/publication held.
package silver
import("math/bits";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourceoption")

type sourceHeightSCCWrapper struct{
    self *sourceHeightSCCWrapper
    underlying *sourceSCCJavaSet[sourceHeightString]
    law *sourceSCCJavaKeyLaw[sourceHeightString]
}
func sourceHeightNewSCCWrapper(s *sourceSCCJavaSet[sourceHeightString],law *sourceSCCJavaKeyLaw[sourceHeightString])(*sourceHeightSCCWrapper,bool){
    if s==nil||s.m==nil||s.present==nil||law==nil||s.m.law!=law{return nil,false}
    w:=&sourceHeightSCCWrapper{underlying:s,law:law};w.self=w;return w,true
}
func sourceHeightSCCWrapperKnown(w *sourceHeightSCCWrapper)bool{return w!=nil&&w.self==w&&w.underlying!=nil&&w.underlying.m!=nil&&w.underlying.present!=nil&&w.law!=nil&&w.underlying.m.law==w.law}
func(w *sourceHeightSCCWrapper)each(f func(sourceHeightString)bool)bool{
    if !sourceHeightSCCWrapperKnown(w)||f==nil{return false}
    // Original JSetWrapper.iterator underlying HashSet.iterator.asScala,
    // actual cached keySet and independent forward hash iterator.
    return w.underlying.m.keysView().each(f)
}
func(w *sourceHeightSCCWrapper)contains(v sourceHeightString)(bool,bool){
    if !sourceHeightSCCWrapperKnown(w){return false,false};return w.underlying.m.containsKey(v)
}
func sourceHeightSCCWrapperHash(w *sourceHeightSCCWrapper)(uint32,bool){
    if !sourceHeightSCCWrapperKnown(w){return 0,false}
    // Actual Set.hashCode->MurmurHash3.setHash/unorderedHash, complete
    // ordered source iterator hash demands and exact signed-wrap arithmetic.
    h,k:=scalavalue.ScalaUTF16StringHash("Set");if !k{return 0,false}
    var a,b,n uint32;c:=uint32(1)
    if !w.each(func(v sourceHeightString)bool{
        h,k:=w.law.hash(v);if !k{return false};a+=h;b^=h;c*=h|1;n++;return true
    }){return 0,false}
    h=scalavalue.ScalaProductMix(h,a);h=scalavalue.ScalaProductMix(h,b)
    h^=bits.RotateLeft32(c*0xcc9e2d51,15)*0x1b873593
    return scalavalue.ScalaProductAvalanche(h^n),true
}
func sourceHeightSCCWrapperEqual(a,b *sourceHeightSCCWrapper)(bool,bool){
    if !sourceHeightSCCWrapperKnown(a)||!sourceHeightSCCWrapperKnown(b){return false,false}
    if a==b{return true,true}
    // Original collection.Set.canEqual selected same actual wrapper type,
    // this.size then other.size, then this.subsetOf(other).
    if a.underlying.m.size!=b.underlying.m.size{return false,true}
    known,same:=true,true
    complete:=a.each(func(v sourceHeightString)bool{
        found,k:=b.contains(v);if !k{known=false;return false};if !found{same=false;return false};return true
    })
    if !complete&&same&&known{return false,false}
    return same,known
}
func sourceHeightSCCKeyLaw()*sourceSCCJavaKeyLaw[*sourceHeightSCCWrapper]{
    return &sourceSCCJavaKeyLaw[*sourceHeightSCCWrapper]{hash:sourceHeightSCCWrapperHash,same:func(a,b *sourceHeightSCCWrapper)(bool,bool){return a==b,sourceHeightSCCWrapperKnown(a)&&sourceHeightSCCWrapperKnown(b)},equal:sourceHeightSCCWrapperEqual}
}
func sourceHeightFindCondensation(w *sourceSCCScalaJListWrapper[sourceHeightString],v sourceHeightString,law *sourceSCCJavaKeyLaw[sourceHeightString])(*sourceHeightSCCWrapper,bool){
    if w==nil||w.underlying==nil||law==nil{return nil,false}
    // Original JListWrapper.find Java Vector iterator, each distinct
    // Java set.contains demand until first match; original Some/get
    // then a fresh JSetWrapper for that same retained underlying set.
    vec:=w.underlying;expected:=vec.modCount;var cursor int32;lastRet:=int32(-1)
    var found sourceoption.Option[*sourceSCCJavaSet[sourceHeightString]]=sourceoption.None[*sourceSCCJavaSet[sourceHeightString]]()
    for cursor!=vec.count{
        if expected!=vec.modCount||cursor>=vec.count{return nil,false}
        i:=cursor;cursor=i+1;lastRet=i;s:=vec.elements[lastRet]
        if s==nil||s.m==nil||s.m.law!=law{return nil,false}
        contains,k:=s.m.containsKey(v);if !k{return nil,false}
        if contains{found=sourceoption.Some(s);break}
    }
    if found.IsEmpty(){return nil,false}
    return sourceHeightNewSCCWrapper(found.Get(),law)
}
