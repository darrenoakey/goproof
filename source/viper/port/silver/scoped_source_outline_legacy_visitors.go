// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Nodes.scala63 actual retained Outline Seqn Vector and local collect.
package silver
import "gobra-direct/viper/deps/sourcewritervec"
// The selected Nodes result is either the exact old statement Vector
// by covariance or a fresh lower result of the original concat.
type sourceOutlineVisitorNodes struct{
 legacy *scopedSourceOutlineSeqnVectors
 vector sourcewritervec.SourceWriterEffectVector[Node]
}
func sourceOutlineVisitorMarked(n Node)(*Seqn,bool){x,ok:=n.(*Seqn);return x,ok&&x!=nil&&x.sourceOutlineVectors!=nil}
func sourceOutlineVisitorChildren(x *Seqn)(sourceOutlineVisitorNodes,bool){
 var no sourceOutlineVisitorNodes
 o,k:=sourceTransitiveOutlineLegacyFields(x);if !k{return no,false}
 // Actual declarations.collect { case LocalVarDecl => it }, complete
 // fresh Vector strict builder before concatenating original ss.
 var values []*LocalVarDecl
 for _,d:=range o.declarations.values{if local,ok:=d.(*LocalVarDecl);ok{values=append(values,local)}}
 collected,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*LocalVarDecl](),values);if !k{return no,false}
 if collected.Len()==0{return sourceOutlineVisitorNodes{legacy:o},true}
 suffix,k:=sourcewritervec.CovariantView[*LocalVarDecl,Node](collected);if !k{return no,false}
 if len(o.statements.values)==0{return sourceOutlineVisitorNodes{vector:suffix},true}
 if len(o.statements.values)+suffix.Len()>32{return no,false}
 var nodes []Node
 for _,s:=range o.statements.values{nodes=append(nodes,s)}
 for i:=0;i<suffix.Len();i++{nodes=append(nodes,suffix.At(i))}
 result,k:=sourcewritervec.BuildFrom(suffix,nodes);return sourceOutlineVisitorNodes{vector:result},k
}
func(v sourceOutlineVisitorNodes)len()int{if v.legacy!=nil{return len(v.legacy.statements.values)};return v.vector.Len()}
func(v sourceOutlineVisitorNodes)at(i int)Node{if v.legacy!=nil{return v.legacy.statements.values[i]};return v.vector.At(i)}
func sourceOutlineVisitorForeach(x *Seqn,f func(Node)bool)bool{
 v,k:=sourceOutlineVisitorChildren(x);if !k{return false}
 for i:=0;i<v.len();i++{if !f(v.at(i)){return false}}
 return true
}
func sourceOutlineVisitorMap[A any](x *Seqn,f func(Node)(A,bool))(sourcewritervec.SourceWriterEffectVector[A],bool){
 var no sourcewritervec.SourceWriterEffectVector[A]
 v,k:=sourceOutlineVisitorChildren(x);if !k{return no,false}
 var values []A
 for i:=0;i<v.len();i++{a,k:=f(v.at(i));if !k{return no,false};values=append(values,a)}
 // Fresh strict map result, not a reconstructed input Vector.
 return sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[A](),values)
}
func sourceOutlineVisitorFlatMap[A any](x *Seqn,f func(Node)(SourceDomainSeq[A],bool))(sourcewritervec.SourceWriterEffectVector[A],bool){
 var no sourcewritervec.SourceWriterEffectVector[A]
 v,k:=sourceOutlineVisitorChildren(x);if !k{return no,false}
 var values []A
 for i:=0;i<v.len();i++{
    a,k:=f(v.at(i));if !k||!a.known(){return no,false}
    if a.list.Known(){a.list.Each(func(e A){values=append(values,e)})}else{for j:=0;j<a.vector.Len();j++{values=append(values,a.vector.At(j))}}
 }
 return sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[A](),values)
}
