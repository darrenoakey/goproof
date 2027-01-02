// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Ast.scala215–221, ScalaRunTime.typedProductIterator and Iterator.flatMap:
// source List ++ actual lazy product iterator, strict builder prefix first.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTransitivePrefixIterator struct{
 prefix sourceTransitivePrefix
 index int
}
func(i *sourceTransitivePrefixIterator)next()(*ConsistencyError,bool,bool){
 if i.prefix.legacyKnown{
    v:=i.prefix.legacy;if v==nil{return nil,false,true}
    i.prefix.legacy=v.tail;return v.head,true,true
 }
 if i.prefix.vector.Known(){if i.index>=i.prefix.vector.Len(){return nil,false,true};v:=i.prefix.vector.At(i.index);i.index++;return v,true,true}
 v:=i.prefix.list;if !v.Known(){return nil,false,false}
 if v.IsEmpty(){return nil,false,true}
 head:=sourcewriterlist.Head(v);i.prefix.list=sourcewriterlist.DropOne(v)
 return head,true,true
}
type sourceTransitiveProductIterator struct{
 slots []sourceTransitiveSlot
 index,arity int
}
func(i *sourceTransitiveProductIterator)hasNext()bool{return i.index<i.arity}
func(i *sourceTransitiveProductIterator)next()sourceTransitiveSlot{
 v:=i.slots[i.index];i.index++;return v
}
type sourceTransitiveFlatIterator struct{
 self *sourceTransitiveProductIterator
 rec sourceTransitiveRec
 cur SourceDomainSeq[*ConsistencyError]
 index int
 has int // Scala Iterator.flatMap -1 unknown, 0 exhausted, 1 available.
}
func(i *sourceTransitiveFlatIterator)curEmpty()bool{if i.cur.list.Known(){return i.cur.list.IsEmpty()};return i.index>=i.cur.vector.Len()}
func(i *sourceTransitiveFlatIterator)hasNext()(bool,bool){
 if i.has!=-1{return i.has==1,true}
 for i.curEmpty(){
    if !i.self.hasNext(){i.has=0;i.cur=sourceTransitiveNil();i.index=0;return false,true}
    i.cur=sourceTransitiveNil();i.index=0
    // Each source product element is demanded once when reaching
    // this slot; actual Seq.flatMap has completed before its iterator.
    slot:=i.self.next();v,k:=slot(i.rec);if !k||!v.known(){return false,false}
    i.cur=v;i.index=0;i.has=-1
 }
 i.has=1;return true,true
}
func(i *sourceTransitiveFlatIterator)next()(*ConsistencyError,bool,bool){
 found,k:=i.hasNext();if !k||!found{return nil,found,k}
 i.has=-1
 if i.cur.list.Known(){v:=sourcewriterlist.Head(i.cur.list);i.cur.list=sourcewriterlist.DropOne(i.cur.list);return v,true,true}
 v:=i.cur.vector.At(i.index);i.index++;return v,true,true
}
func sourceCheckTransitivelyAny(n Node,active map[Node]bool)(SourceDomainSeq[*ConsistencyError],bool){
 var no SourceDomainSeq[*ConsistencyError]
 if !sourcePureFunctionNodeOwned(n)||active[n]{return no,false}
 carrier,k:=n.(interface{sourceNodeBase()*NodeBase});if !k{return no,false};base:=carrier.sourceNodeBase()
 if base==nil||base.Self()!=n{return no,false}
 active[n]=true;defer delete(active,n)
 _,known:=base.checkTransitively.GetQualified(func()([]*ConsistencyError,bool){
    // The original left operand is demanded before constructing the
    // right product iterator. No Nodes traversal, no native nil promotion.
    prefix,k:=sourceTransitiveCheckPrefix(n);if !k{return nil,false}
    slots,k:=sourceTransitiveSlots(n);if !k{return nil,false}
    product:=&sourceTransitiveProductIterator{slots:slots,arity:len(slots)}
    suffix:=&sourceTransitiveFlatIterator{self:product,rec:func(child Node)(SourceDomainSeq[*ConsistencyError],bool){return sourceCheckTransitivelyAny(child,active)},cur:sourceTransitiveNil(),has:-1}
    left:=&sourceTransitivePrefixIterator{prefix:prefix}
    first:=true
    // List.appendedAll(non-List) strictOptimizedConcat: a fresh
    // source builder consumes all left then lazy right, even if empty.
    next:=func()(*ConsistencyError,bool,bool){
       if first{v,found,k:=left.next();if !k||found{return v,found,k};first=false}
       return suffix.next()
    }
    if prefix.vector.Known(){
        // Vector.appendedAll suffix.knownSize=-1 -> strict optimized
        // concat builder, positive fresh outer even empty suffix.
        var values []*ConsistencyError
        for{v,found,k:=next();if !k{return nil,false};if !found{break};values=append(values,v)}
        result,k:=sourcewritervec.BuildFrom(prefix.vector,values);if !k{return nil,false}
        base.sourceTransitiveCheckVector=result;return result.Values(),true
    }
    result,k:=sourcewriterlist.FromIteratorQualified(next);if !k{return nil,false}
    base.sourceTransitiveCheck=result;return result.Values(),true
 },func(v []*ConsistencyError)bool{
    _,admitted:=sourceTransitiveSlots(n)
    stored:=SourceDomainSeq[*ConsistencyError]{list:base.sourceTransitiveCheck,vector:base.sourceTransitiveCheckVector}
    return admitted&&stored.matches(v)
 })
 return SourceDomainSeq[*ConsistencyError]{list:base.sourceTransitiveCheck,vector:base.sourceTransitiveCheckVector},known
}
func sourceCheckTransitively(n Node,active map[Node]bool)(sourcewriterlist.List[*ConsistencyError],bool){
 v,k:=sourceCheckTransitivelyAny(n,active)
 return v.list,k&&v.known()&&v.list.Known()
}
