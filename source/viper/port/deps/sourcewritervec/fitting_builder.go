// Scala 2.13.18 Vector.scala1397–1428,1460–1480,1567–1572,
// 1701–1722,1804–1827,1891–1899 selected actual fitting builder.
// Copyright EPFL and Lightbend. Apache 2.0. Physical array identity
// and advancing to Vector2+ held; no native arbitrary vector promotion.
package sourcewritervec
type SourceFittingVectorBuilder[A any]struct{
    self *SourceFittingVectorBuilder[A]
    canonical any
    a1 []A
    len1,lenRest,offset,depth int
    prefixRightAligned,sealed bool
}
func NewSourceFittingVectorBuilder[A,B any](receiver SourceWriterEffectVector[A])(*SourceFittingVectorBuilder[B],bool){
    if !receiver.Known()||receiver.Len()>32{return nil,false}
    b:=&SourceFittingVectorBuilder[B]{canonical:receiver.canonical,a1:make([]B,32),depth:1};b.self=b;return b,true
}
func(b *SourceFittingVectorBuilder[A])known()bool{return b!=nil&&b.self==b&&!b.sealed&&CanonicalKnown(b.canonical)&&b.depth==1&&b.lenRest==0&&b.offset==0&&!b.prefixRightAligned&&len(b.a1)==32&&b.len1>=0&&b.len1<=32}
func(b *SourceFittingVectorBuilder[A])AddOne(v A)bool{
    if !b.known()||b.len1==32{return false}
    // Original advance only on full; fitting retained cell assignment
    // then independent len1 increment.
    b.a1[b.len1]=v;b.len1++;return true
}
func(b *SourceFittingVectorBuilder[A])AddVector(v SourceWriterEffectVector[A])bool{
    if !b.known()||!v.Known()||v.Len()>32{return false}
    // Original addAll(v:Vector) -> initFrom on completely empty,
    // otherwise addVector, Vector0 sliceCount0.
    dl:=v.Len()
    if b.len1==0{
        if dl==0{return true}
        b.depth=1;b.len1=dl&31;b.lenRest=dl-b.len1
        // copyOrUse original prefix1 to width32. Actual physical
        // same-array case at length32 held, retained logical fields exact.
        a:=make([]A,32);for i:=0;i<dl;i++{a[i]=v.At(i)};b.a1=a
        if b.len1==0&&b.lenRest>0{b.len1=32;b.lenRest-=32}
        return true
    }
    if dl==0{return true}
    // Original addArr1 min(32-len1,dl), first copy then increment;
    // copy2/advance into a larger vector remains held.
    if b.len1==32||dl>32-b.len1{return false}
    pos:=b.len1;for i:=0;i<dl;i++{b.a1[pos+i]=v.At(i)}
    b.len1+=dl;return true
}
func(b *SourceFittingVectorBuilder[A])Result()(SourceWriterEffectVector[A],bool){
    if !b.known(){return SourceWriterEffectVector[A]{},false}
    b.sealed=true
    size:=b.len1+b.lenRest-b.offset
    // Original Vector.empty or new Vector1(copyIfDifferentSize).
    // FromMappedResult retains logical contents and canonical zero.
    return FromMappedResult(b.canonical,b.a1[:size]),true
}
func CollectFittingVectorIterator[A,B any](v SourceWriterEffectVector[A],applyOrElse func(A)(B,bool,bool))(SourceWriterEffectVector[B],bool){
    var no SourceWriterEffectVector[B]
    if applyOrElse==nil{return no,false}
    b,k:=NewSourceFittingVectorBuilder[A,B](v);if !k{return no,false}
    // Vector0.iterator canonical empty; no fresh positive iterator.
    if v.Len()==0{return b.Result()}
    it,k:=NewSourceFittingVectorIterator(v);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{break};a,k:=it.Next();if !k{return no,false};x,matched,k:=applyOrElse(a);if !k||matched&&!b.AddOne(x){return no,false}}
    return b.Result()
}
