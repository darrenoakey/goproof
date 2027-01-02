// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Ast.scala68–76 actual Node.iterator builds mutable.Queue
// completely before obtaining its iterator. Queue extends ArrayDeque.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceProgramNodeQueue struct{ring *sourceParserDeque[Node]}
type sourceProgramNodeIterator struct{queue *sourceProgramNodeQueue;index int;size int}
func sourceProgramIterator(root Node)(*sourceProgramNodeIterator,bool){
 queue:=&sourceProgramNodeQueue{ring:sourceNewParserDeque[Node]()}
 // Actual foreach visits current before its child family.
 if !sourceProgramPreorder(root,func(n Node)bool{return queue.ring.append(n)},make(map[Node]bool)){return nil,false}
 return &sourceProgramNodeIterator{queue:queue,size:queue.ring.length()},true
}
func(i *sourceProgramNodeIterator)next()(Node,bool,bool){
 if i==nil||i.queue==nil||!i.queue.ring.known()||i.queue.ring.length()!=i.size||i.index<0||i.index>i.size{return nil,false,false}
 if i.index==i.size{return nil,false,true}
 n:=i.queue.ring.at(i.index);i.index++;return n,true,true
}
// Original Consistency.sameLength and strict List.zip, followed by
// independent forall; actual typed subtype left then right Typ.
type sourceProgramTypedPair struct{left,right Typed}
func sourceProgramAreAssignable[A,B Typed](a sourcewriterlist.List[A],b sourcewriterlist.List[B])(bool,bool){
 if !a.Known()||!b.Known(){return false,false}
 if a.Len()!=b.Len(){return false,true}
 pairs:=sourcewriterlist.ZipWith(a,b,func(x A,y B)*sourceProgramTypedPair{return &sourceProgramTypedPair{x,y}})
 known:=true
 result:=sourcewriterlist.Forall(pairs,func(p *sourceProgramTypedPair)bool{
    left:=p.left.Typ();right:=p.right.Typ()
    var same bool;same,known=sourceSingletonDomainSubtype(left,right);return known&&same
 })
 return result,known
}

// Original sameLength then strict receiver-family zip. Each tuple is
// built before the later independent forall and source subtype calls.
type sourceProgramAssignableIterator[A Typed]struct{v SourceDomainSeq[A];index int}
func(i *sourceProgramAssignableIterator[A])hasNext()bool{
 if i.v.list.Known(){return !i.v.list.IsEmpty()};return i.index<i.v.vector.Len()
}
func(i *sourceProgramAssignableIterator[A])next()A{
 if i.v.list.Known(){v:=sourcewriterlist.Head(i.v.list);i.v.list=sourcewriterlist.DropOne(i.v.list);return v}
 v:=i.v.vector.At(i.index);i.index++;return v
}
func sourceProgramAssignableSize[A Typed](v SourceDomainSeq[A])int{if v.list.Known(){return v.list.Len()};return v.vector.Len()}
func sourceProgramAreAssignableSeq[A,B Typed](a SourceDomainSeq[A],b SourceDomainSeq[B])(bool,bool){
 if !a.known()||!b.known(){return false,false}
 if a.list.Known()&&b.list.Known(){return sourceProgramAreAssignable(a.list,b.list)}
 if sourceProgramAssignableSize(a)!=sourceProgramAssignableSize(b){return false,true}
 left:=&sourceProgramAssignableIterator[A]{v:a}
 right:=&sourceProgramAssignableIterator[B]{v:b}
 next:=func()(*sourceProgramTypedPair,bool,bool){
    if !left.hasNext()||!right.hasNext(){return nil,false,true}
    x:=left.next();y:=right.next();return &sourceProgramTypedPair{x,y},true,true
 }
 test:=func(p *sourceProgramTypedPair)(bool,bool){l:=p.left.Typ();r:=p.right.Typ();return sourceSingletonDomainSubtype(l,r)}
 if a.list.Known(){
    pairs,k:=sourcewriterlist.FromIteratorQualified(next);if !k{return false,false}
    known:=true;result:=sourcewriterlist.Forall(pairs,func(p *sourceProgramTypedPair)bool{var same bool;same,known=test(p);return known&&same})
    return result,known
 }
 var values []*sourceProgramTypedPair
 for{p,found,k:=next();if !k{return false,false};if !found{break};values=append(values,p)}
 pairs,k:=sourcewritervec.BuildFrom(a.vector,values);if !k{return false,false}
 for i:=0;i<pairs.Len();i++{same,k:=test(pairs.At(i));if !k||!same{return same,k}}
 return true,true
}
