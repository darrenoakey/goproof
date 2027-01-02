// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala1146–1156 SCC.compute, selected List edge family.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue")
type sourceChopperValueLaw[A any]struct{
 self *sourceChopperValueLaw[A]
 ops *scalachamp.Ops[A]
 hash func(A)(uint32,bool)
 equal,same func(A,A)(bool,bool)
}
func sourceNewChopperValueLaw[A any](hash func(A)(uint32,bool),equal,same func(A,A)(bool,bool))(*sourceChopperValueLaw[A],bool){
 ops,k:=scalachamp.NewOps(hash,equal,same);if !k{return nil,false}
 o:=&sourceChopperValueLaw[A]{ops:ops,hash:hash,equal:equal,same:same};o.self=o;return o,true
}
func sourceChopperValueLawKnown[A any](o *sourceChopperValueLaw[A])bool{return o!=nil&&o.self==o&&o.ops!=nil&&o.hash!=nil&&o.equal!=nil&&o.same!=nil}
func sourceChopperComponentEqual[A any](l,r *Component[A],law *sourceChopperValueLaw[A])(bool,bool){
 if !sourceChopperValueLawKnown(law){return false,false}
 a,k:=sourceChopperComponentFields(l,law.same);if !k{return false,false}
 b,k:=sourceChopperComponentFields(r,law.same);if !k{return false,false}
 if l==r{return true,true}
 return sourcewriterlist.Equal(a,b,law.equal)
}
func sourceChopperComponentHash[A any](c *Component[A],law *sourceChopperValueLaw[A])(uint32,bool){
 if !sourceChopperValueLawKnown(law){return 0,false}
 nodes,k:=sourceChopperComponentFields(c,law.same);if !k{return 0,false}
 h,k:=sourcewriterlist.Hash(nodes,law.hash);if !k{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("Component",h)
}
type sourceChopperComponentBinding[A any]struct{node A;component *Component[A]}
type sourceChopperComputeResult[A any]struct{
 components sourcewritervec.SourceWriterEffectVector[*Component[A]]
 inverse scalachamp.Map[A,*Component[A]]
 edges SourceDomainSeq[*sourceChopperEdge[*Component[A]]]
}
func sourceChopperCompute[A any](nodes SourceDomainSeq[A],edges SourceDomainSeq[*sourceChopperEdge[A]],law *sourceChopperValueLaw[A])(*sourceChopperComputeResult[A],bool){
 if !sourceChopperValueLawKnown(law)||!edges.known()||!edges.list.Known(){return nil,false}
 cs,k:=sourceChopperComponents(nodes,edges,law.ops,law.same);if !k{return nil,false}
 // Original cs.flatMap(c => c.nodes.map(_ -> c)): each actual
 // inner List.map fully complete before strict Vector builder.
 var values []*sourceChopperComponentBinding[A]
 for i:=0;i<cs.Len();i++{
    c:=cs.At(i);list,k:=sourceChopperComponentFields(c,law.same);if !k{return nil,false}
    pairs,k:=sourcewriterlist.MapQualified(list,func(n A)(*sourceChopperComponentBinding[A],bool){
       return &sourceChopperComponentBinding[A]{n,c},true
    });if !k{return nil,false}
    pairs.Each(func(p *sourceChopperComponentBinding[A]){values=append(values,p)})
 }
 bindings,k:=sourcewritervec.BuildFrom(cs,values);if !k{return nil,false}
 ops,k:=scalachamp.NewMapOps(law.ops,func(a,b *Component[A])(bool,bool){return a==b,true});if !k{return nil,false}
 builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return nil,false}
 for i:=0;i<bindings.Len();i++{p:=bindings.At(i);if !builder.Add(p.node,p.component){return nil,false}}
 inv:=builder.Result()
 // Original edges.map, then independent filter, then distinct.
 mapped,k:=sourcewriterlist.MapQualified(edges.list,func(e *sourceChopperEdge[A])(*sourceChopperEdge[*Component[A]],bool){
    if e==nil||e.self!=e{return nil,false}
    l,k:=inv.ApplyQualified(e.left);if !k{return nil,false}
    r,k:=inv.ApplyQualified(e.right);if !k{return nil,false}
    return sourceNewChopperEdge(l,r),true
 });if !k{return nil,false}
 filtered,k:=sourcewriterlist.FilterQualified(mapped,func(e *sourceChopperEdge[*Component[A]])(bool,bool){
    eq,k:=sourceChopperComponentEqual(e.left,e.right,law);return !eq,k
 });if !k{return nil,false}
 edgeTypeOps,k:=scalachamp.NewOps(
    func(e *sourceChopperEdge[*Component[A]])(uint32,bool){
       if e==nil||e.self!=e{return 0,false}
       a,k:=sourceChopperComponentHash(e.left,law);if !k{return 0,false}
       b,k:=sourceChopperComponentHash(e.right,law);if !k{return 0,false}
       return scalavalue.ScalaCaseClassValueHash("Tuple2",a,b)
    },
    func(a,b *sourceChopperEdge[*Component[A]])(bool,bool){
       if a==nil||b==nil||a.self!=a||b.self!=b{return false,false}
       if a==b{return true,true}
       eq,k:=sourceChopperComponentEqual(a.left,b.left,law);if !k||!eq{return eq,k}
       return sourceChopperComponentEqual(a.right,b.right,law)
    },
    func(a,b *sourceChopperEdge[*Component[A]])(bool,bool){return a==b,true},
 );if !k{return nil,false}
 seen,k:=scalachamp.NewSourceDistinctSet(edgeTypeOps);if !k{return nil,false}
 distinct,k:=sourcewriterlist.DistinctQualified(filtered,seen.Add);if !k{return nil,false}
 return &sourceChopperComputeResult[A]{cs,inv,SourceDomainSeqList(distinct)},true
}
