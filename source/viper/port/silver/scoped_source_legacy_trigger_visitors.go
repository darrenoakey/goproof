// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Nodes.scala Trigger and Visitor.scala actual generated retained List.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
// Original List.flatten of the completed legacy mapped result. The
// strict builder consumes each concrete List/Vector iterator in order.
func sourceLegacyVisitorFlatten[A any](remaining *scopedSourceTriggerList[SourceDomainSeq[A]])(SourceDomainSeq[A],bool){
 var no SourceDomainSeq[A]
 inner:=SourceDomainSeqList(sourcewriterlist.Nil[A]());index:=0
 next:=func()(A,bool,bool){
    var zero A
    for{
       if inner.list.Known(){
          if !inner.list.IsEmpty(){v:=sourcewriterlist.Head(inner.list);inner.list=sourcewriterlist.DropOne(inner.list);return v,true,true}
       }else if index<inner.vector.Len(){v:=inner.vector.At(index);index++;return v,true,true}
       if remaining==nil{return zero,false,true}
       if !remaining.head.known(){return zero,false,false}
       inner=remaining.head;remaining=remaining.tail;index=0
    }
 }
 result,k:=sourcewriterlist.FromIteratorQualified(next);if !k{return no,false}
 return SourceDomainSeqList(result),true
}
func sourceLegacyTriggerForeach(x *Trigger,visit func(Node)bool)bool{
 terms,k:=sourceGeneratedTriggerTerms(x);if !k||visit==nil{return false}
 for cell:=terms;cell!=nil;cell=cell.tail{if !visit(cell.head){return false}}
 return true
}

// Original List.flatMap (not map followed by flatten): complete each
// recursive result and consume its entries before next outer callback.
func sourceLegacyVisitorFlatMap[A,B any](remaining *scopedSourceTriggerList[A],f func(A)(SourceDomainSeq[B],bool))(sourcewriterlist.List[B],bool){
 inner:=SourceDomainSeqList(sourcewriterlist.Nil[B]());index:=0
 next:=func()(B,bool,bool){
    var zero B
    for{
       if inner.list.Known(){if !inner.list.IsEmpty(){v:=sourcewriterlist.Head(inner.list);inner.list=sourcewriterlist.DropOne(inner.list);return v,true,true}
       }else if index<inner.vector.Len(){v:=inner.vector.At(index);index++;return v,true,true}
       if remaining==nil{return zero,false,true}
       v,k:=f(remaining.head);if !k||!v.known(){return zero,false,false}
       inner=v;remaining=remaining.tail;index=0
    }
 }
 return sourcewriterlist.FromIteratorQualified(next)
}
