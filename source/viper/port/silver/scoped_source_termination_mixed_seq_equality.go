// Scala 2.13.18 collection.Seq/SeqOps.sameElements and immutable
// IndexedSeq fallback, Apache License 2.0. Selected List/Vector.
package silver
import("gobra-direct/viper/deps/sourcewriterlist")
func sourceTerminationSeqKnownSize[A any](s SourceDomainSeq[A])int{
 if s.list.Known(){if s.list.IsEmpty(){return 0};return -1}
 return s.vector.Len()
}
func sourceTerminationMixedSeqEqual[A any](a,b SourceDomainSeq[A],eq func(A,A)(bool,bool))(bool,bool){
 if !a.known()||!b.known()||eq==nil{return false,false}
 if a.list.Known()&&b.list.Known(){return sourcewriterlist.Equal(a.list,b.list,eq)}
 if a.vector.Known()&&b.vector.Known(){return scopedSourceMethodCallVectorEqual(a.vector,b.vector,eq)}
 // Original cross List/Vector equals uses Seq.canEqual and
 // SeqOps.sameElements. Vector's IndexedSeq canEqual against
 // non-IndexedSeq falls through; both are actual immutable Seq.
 ka:=sourceTerminationSeqKnownSize(a)
 if ka!=-1{
    kb:=sourceTerminationSeqKnownSize(b)
    if kb!=-1{if ka!=kb{return false,true};if ka==0{return true,true}}
 }
 // Original iterator.sameElements: hasNext left then right,
 // actual next left then right, ordered comparison; final right
 // hasNext only when left exhausted. No length shortcut here.
 al,bl:=a.list,b.list
 i,j:=0,0
 hasA:=func()bool{if al.Known(){return !al.IsEmpty()};return i<a.vector.Len()}
 hasB:=func()bool{if bl.Known(){return !bl.IsEmpty()};return j<b.vector.Len()}
 nextA:=func()A{if al.Known(){v:=sourcewriterlist.Head(al);al=sourcewriterlist.DropOne(al);return v};v:=a.vector.At(i);i++;return v}
 nextB:=func()A{if bl.Known(){v:=sourcewriterlist.Head(bl);bl=sourcewriterlist.DropOne(bl);return v};v:=b.vector.At(j);j++;return v}
 for hasA(){
    if !hasB(){return false,true}
    same,k:=eq(nextA(),nextB());if !k||!same{return same,k}
 }
 return !hasB(),true
}
func sourceTerminationSeqnAnyFields(x *Seqn)(sourceTerminationSeqnFieldsValue,bool){
 if x==nil{return sourceTerminationSeqnFieldsValue{},false}
 if x.sourceTerminationSeqn!=nil{o,k:=sourceTerminationSeqnFields(x);if !k{return sourceTerminationSeqnFieldsValue{},false};return o.fields,true}
 f,k:=sourceParsedSeqnFieldsOf(x);if !k{return sourceTerminationSeqnFieldsValue{},false}
 return sourceTerminationSeqnFieldsValue{SourceDomainSeqList(f.statements),SourceDomainSeqList(f.declarations)},true
}
func sourceTerminationSeqnEqual(a,b *Seqn,eq func(Node,Node)(bool,bool))(bool,bool){
 if eq==nil{return false,false}
 x,xk:=sourceTerminationSeqnAnyFields(a);y,yk:=sourceTerminationSeqnAnyFields(b);if !xk||!yk{return false,false}
 same,k:=sourceTerminationMixedSeqEqual(x.statements,y.statements,func(l,r Stmt)(bool,bool){return eq(l,r)});if !k||!same{return same,k}
 return sourceTerminationMixedSeqEqual(x.declarations,y.declarations,func(l,r Declaration)(bool,bool){
   a,ak:=l.(Node);b,bk:=r.(Node);if !ak||!bk{return false,false};return eq(a,b)
 })
}
