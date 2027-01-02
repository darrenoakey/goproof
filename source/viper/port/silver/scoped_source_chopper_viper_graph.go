// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala608–674 actual ViperGraph and ViperGraphs.toGraph.
package silver
import("math/bits";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
type sourceChopperMemberSelector func(Member)(bool,bool)
type sourceChopperInverseProgram func(scalachamp.Set[Vertex])(*Program,bool)
type sourceChopperInverseBuilder func(*Program)(sourceChopperInverseProgram,bool)
type sourceChopperViperGraph struct{
 self *sourceChopperViperGraph
 numberOfNodes int
 importantNodes sourcewritervec.SourceWriterEffectVector[int]
 edges *sourceChopperIntEdges
 toVertex func(int)(Vertex,bool)
 toVpr func(scalachamp.Set[int])(*Program,bool)
}
func (g *sourceChopperViperGraph)known()bool{return g!=nil&&g.self==g&&g.importantNodes.Known()&&g.edges!=nil&&g.edges.self==g.edges&&len(g.edges.array)==g.numberOfNodes&&g.toVertex!=nil&&g.toVpr!=nil}
func (g *sourceChopperViperGraph)unapply(nodes scalachamp.Set[int])(sourceoption.Option[*Program],bool){
 if !g.known()||!nodes.Valid(){return sourceoption.Option[*Program]{},false};p,k:=g.toVpr(nodes);if !k{return sourceoption.Option[*Program]{},false};return sourceoption.Some(p),true
}
func sourceChopperVectorFilter[A any](v sourcewritervec.SourceWriterEffectVector[A],f func(A)(bool,bool))(sourcewritervec.SourceWriterEffectVector[A],bool){
 var no sourcewritervec.SourceWriterEffectVector[A]
 if !v.Known()||v.Len()>32||f==nil{return no,false}
 // Original Vector.filterImpl exact fitting prefix1 scan/bitmap,
 // all-pass retains receiver, zero canonical Vector0, fresh positives.
 n:=v.Len();for i:=0;i<n;i++{keep,k:=f(v.At(i));if !k{return no,false};if keep{continue}
    var bitmap uint32
    for j:=i+1;j<n;j++{yes,k:=f(v.At(j));if !k{return no,false};if yes{bitmap|=uint32(1)<<j}}
    newLen:=i+bits.OnesCount32(bitmap);if newLen==0{return sourcewritervec.EmptySourceVector[A](),true}
    values:=make([]A,newLen);for j:=0;j<i;j++{values[j]=v.At(j)}
    for j:=i+1;i!=newLen;j++{if bitmap&(uint32(1)<<j)!=0{values[i]=v.At(j);i++}}
    return sourcewritervec.BuildFrom(v,values)
 };return v,true
}
func sourceChopperToViperGraph(p *Program,selection sourceoption.Option[sourceChopperMemberSelector],pluginAware bool,inverse sourceChopperInverseBuilder)(*sourceChopperViperGraph,bool){
 if !selection.Known()||inverse==nil{return nil,false}
 keys,k:=scalachamp.NewOps(sourceChopperVertexHash,sourceChopperVertexEqual,sourceChopperVertexSame);if !k{return nil,false}
 values,k:=scalachamp.NewMapOps(keys,sourceChopperIntEq);if !k{return nil,false}
 vertexToID,k:=scalachamp.EmptyMap(values,scalachamp.SmallMapFactory);if !k{return nil,false}
 N:=int32(0)
 id:=func(v Vertex)(int,bool){return vertexToID.GetOrElse(v,func()(int,bool){idx:=N;N++;tuple:=&struct{key Vertex;value int}{v,int(idx)};next,k:=vertexToID.Updated(tuple.key,tuple.value);if !k{return 0,false};vertexToID=next;return int(idx),true})}
 if _,k:=ScopedSourceProgramFieldsOf(p);!k{return nil,false}
 // Original eager program.members actual retained List -> Vector.from.
 members,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[Member](),p.sourceProgram.members.Values());if !k{return nil,false}
 vertexEdges,k:=sourceChopperSeqFlatMap(SourceDomainSeqVector(members),func(m Member)(SourceDomainSeq[*sourceChopperEdge[Vertex]],bool){if pluginAware{return sourceChopperPluginDependencies(p,m)};return sourceChopperMemberDependencies(p,m)});if !k{return nil,false}
 edges,k:=sourcewritervec.Map(vertexEdges.vector,func(e *sourceChopperEdge[Vertex])(*sourceChopperEdge[int],bool){if e==nil||e.self!=e{return nil,false};l,k:=id(e.left);if !k{return nil,false};r,k:=id(e.right);if !k{return nil,false};return sourceNewChopperEdge(l,r),true});if !k{return nil,false}
 var selector sourceChopperMemberSelector
 if selection.IsDefined(){selector=selection.Get()}else{selector=func(m Member)(bool,bool){switch m.(type){case *Method,*Function,*Predicate:return true,true};return false,true}}
 filtered,k:=sourceChopperVectorFilter(members,selector);if !k{return nil,false}
 important,k:=sourcewritervec.Map(filtered,func(m Member)(int,bool){v,k:=sourceChopperNamedMemberVertex(p,m,false);if !k{return 0,false};return id(v)});if !k{return nil,false}
 count:=int(N);if count<0||count>1<<20{return nil,false}
 vertices:=make([]Vertex,count)
 if !vertexToID.Each(func(e scalachamp.MapEntry[Vertex,int])bool{tuple:=&struct{key Vertex;value int}{e.Key,e.Value};if tuple.value<0||tuple.value>=count{return false};vertices[tuple.value]=tuple.key;return true}){return nil,false}
 idToVertex:=func(i int)(Vertex,bool){if i<0||i>=count{return nil,false};v:=vertices[i];return v,sourceChopperVertexKnown(v)}
 fast:=&sourceChopperIntEdges{array:make([]*sourceChopperTreeSet[int],count)};fast.self=fast
 for i:=range fast.array{v,k:=sourceNewChopperTreeSet(sourceChopperIntOrdering);if !k{return nil,false};fast.array[i]=v}
 for i:=0;i<edges.Len();i++{e:=edges.At(i);if e.left<0||e.left>=count{return nil,false};if _,k:=fast.array[e.left].add(e.right);!k{return nil,false}}
 // Original inverse(program) evaluated only after all adjacency.
 toProgram,k:=inverse(p);if !k||toProgram==nil{return nil,false}
 toVpr:=func(set scalachamp.Set[int])(*Program,bool){
    if !set.Valid(){return nil,false}
    // Compact EmptySet inherits generic View.Map, whose knownSize
    // is zero: Set.from returns canonical empty without a builder.
    if set.Factory()==scalachamp.SetFactory&&set.Len()==0{empty,k:=scalachamp.Empty(keys,scalachamp.SetFactory);if !k{return nil,false};return toProgram(empty)}
    builder,k:=scalachamp.NewBuilder(keys,set.Factory());if !k{return nil,false}
    it,k:=scalachamp.NewSourceSetIterator(set);if !k{return nil,false}
    for{more,k:=it.HasNext();if !k{return nil,false};if !more{break};i,k:=it.Next();if !k{return nil,false};v,k:=idToVertex(i);if !k||!builder.Add(v){return nil,false}};return toProgram(builder.Result())
 }
 g:=&sourceChopperViperGraph{numberOfNodes:count,importantNodes:important,edges:fast,toVertex:idToVertex,toVpr:toVpr};g.self=g;return g,true
}
