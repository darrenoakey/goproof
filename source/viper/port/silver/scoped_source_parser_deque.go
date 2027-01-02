// Scala 2.13.18 mutable ArrayDeque selected actual constructor,
// addOne/ensureSize/clear and strict collection builder path.
// Apache License 2.0; copyright EPFL/Lightbend. Source-only.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceParserDeque[A any]struct{
    self *sourceParserDeque[A]
    array []A
    start,end int
}
func sourceNewParserDeque[A any]()*sourceParserDeque[A]{
    // Original new ArrayDeque() alloc(DefaultInitialSize=16):
    // next power of two strictly greater than length, i.e. 32.
    q:=&sourceParserDeque[A]{array:make([]A,32)}
    q.self=q;return q
}
func(q *sourceParserDeque[A])known()bool{
    if q==nil||q.self!=q{return false}
    n:=len(q.array)
    return n>=32&&n&(n-1)==0&&q.start>=0&&q.start<n&&q.end>=0&&q.end<n
}
func(q *sourceParserDeque[A])length()int{return (q.end-q.start)&(len(q.array)-1)}
func(q *sourceParserDeque[A])at(i int)A{return q.array[(q.start+i)&(len(q.array)-1)]}
func(q *sourceParserDeque[A])ensureSize(hint int)bool{
    if !q.known()||hint<0||hint>=1<<30{return false}
    n:=q.length()
    if hint<=n||hint<len(q.array){return true}
    size:=32;for size<=hint{size*=2}
    a:=make([]A,size)
    // Actual copy original logical elements then reset start/end.
    for i:=0;i<n;i++{a[i]=q.at(i)}
    q.array,q.start,q.end=a,0,n
    return true
}
func(q *sourceParserDeque[A])append(v A)bool{
    if !q.known()||!q.ensureSize(q.length()+1){return false}
    q.array[q.end]=v
    q.end=(q.end+1)&(len(q.array)-1)
    return true
}
func(q *sourceParserDeque[A])clear()bool{
    if !q.known(){return false}
    var no A
    // Original while(nonEmpty) removeHeadAssumingNonEmpty
    // without shrink, never reset the ring unless resizing.
    for q.start!=q.end{
        q.array[q.start]=no
        q.start=(q.start+1)&(len(q.array)-1)
    }
    return true
}
func(q *sourceParserDeque[A])toList()(sourcewriterlist.List[A],bool){
    if !q.known(){return sourcewriterlist.List[A]{},false}
    i,n:=0,q.length()
    return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){
        var no A
        if !q.known()||q.length()!=n{return no,false,false}
        if i==n{return no,false,true}
        v:=q.at(i);i++;return v,true,true
    })
}
func sourceParserDequeMap[A,B any](q *sourceParserDeque[A],f func(A)(B,bool))(*sourceParserDeque[B],bool){
    if !q.known()||f==nil{return nil,false}
    out:=sourceNewParserDeque[B]()
    n:=q.length()
    for i:=0;i<n;i++{
        v,known:=f(q.at(i));if !known||!out.append(v){return nil,false}
    }
    return out,true
}
func sourceParserDequeFilter[A any](q *sourceParserDeque[A],f func(A)(bool,bool))(*sourceParserDeque[A],bool){
    if !q.known()||f==nil{return nil,false}
    out:=sourceNewParserDeque[A]()
    n:=q.length()
    for i:=0;i<n;i++{
        v:=q.at(i)
        found,known:=f(v);if !known{return nil,false}
        if found&&!out.append(v){return nil,false}
    }
    return out,true
}
