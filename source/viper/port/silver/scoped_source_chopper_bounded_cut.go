// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala132–207 boundedCut, actual effects unbound.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceChopperMetricEffects struct{
 self *sourceChopperMetricEffects
 nanoTime func()(int64,bool)
 decimalInt func(int32)(any,bool)
 decimalDouble func(float64)(any,bool)
 halfUp func()(any,bool)
 setScale func(any,int32,any)(any,bool)
}
func(o *sourceChopperMetricEffects)known()bool{return o!=nil&&o.self==o&&o.nanoTime!=nil&&o.decimalInt!=nil&&o.decimalDouble!=nil&&o.halfUp!=nil&&o.setScale!=nil}
func(o *sourceChopperMetricEffects)elapsed(start,end int64)(any,bool){
 if !o.known(){return nil,false};d,k:=o.decimalDouble(float64(end-start)/1e9);if !k{return nil,false};mode,k:=o.halfUp();if !k{return nil,false};return o.setScale(d,2,mode)
}
type sourceChopperMetrics struct{maxNumberOfParts int;timeSCC sourceoption.Option[any];timeCutting,timeMerging any}
type sourceChopperCutResult struct{programs sourcewritervec.SourceWriterEffectVector[scalachamp.Set[int]];metrics *sourceChopperMetrics}
func sourceChopperSetFromList[A any](v sourcewriterlist.List[A],ops *scalachamp.Ops[A])(scalachamp.Set[A],bool){
 var no scalachamp.Set[A];if !v.Known(){return no,false};if v.IsEmpty(){return scalachamp.Empty(ops,scalachamp.SetFactory)};b,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return no,false}
 for rest:=v;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){if !b.Add(sourcewriterlist.Head(rest)){return no,false}};return b.Result(),true
}
func sourceChopperComponentSetFlatMap(s scalachamp.Set[*Component[int]],ops *scalachamp.Ops[int])(scalachamp.Set[int],bool){
 var no scalachamp.Set[int];if !s.Valid(){return no,false};if s.Factory()==scalachamp.SetFactory&&s.Len()==0{return scalachamp.Empty(ops,scalachamp.SetFactory)};b,k:=scalachamp.NewBuilder(ops,s.Factory());if !k{return no,false};it,k:=scalachamp.NewSourceSetIterator(s);if !k{return no,false}
 for{more,k:=it.HasNext();if !k{return no,false};if !more{break};c,k:=it.Next();if !k{return no,false};nodes,k:=sourceChopperIntComponentFields(c);if !k{return no,false};for rest:=nodes;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){if !b.Add(sourcewriterlist.Head(rest)){return no,false}}};return b.Result(),true
}
func sourceChopperBoundedCut(g *sourceChopperViperGraph,bound sourceoption.Option[int],penalty *sourceChopperPenalty[Vertex],effects *sourceChopperMetricEffects)(*sourceChopperCutResult,bool){
 if !g.known()||!bound.Known()||!sourceChopperPenaltyKnown(penalty)||!effects.known(){return nil,false}
 if bound.IsDefined(){n:=bound.Get();if n<=0||int(int32(n))!=n{return nil,false}}
 timeSCC:=sourceoption.None[any]()
 timeCutting,k:=effects.decimalInt(0);if !k{return nil,false};timeMerging,k:=effects.decimalInt(0);if !k{return nil,false}
 maxNumberOfParts:=0
 var forallSmallNode func(func(int)bool)bool
 var result sourcewritervec.SourceWriterEffectVector[scalachamp.Set[int]]
 intOps,k:=scalachamp.NewOps(sourceChopperIntHash,sourceChopperIntEq,sourceChopperIntEq);if !k{return nil,false}
 if g.importantNodes.Len()<=2{
    t1,k:=effects.nanoTime();if !k{return nil,false}
    smallest,k:=sourceChopperSmallestCycles(g.numberOfNodes,g.importantNodes,g.edges.array,func(i int)(int,bool){return i,true});if !k{return nil,false}
    t2,k:=effects.nanoTime();if !k{return nil,false}
    lifted,k:=sourceChopperPenaltyLift(penalty,g.toVertex);if !k{return nil,false}
    merged,k:=sourceChopperMergePrograms(smallest,bound,lifted,sourceChopperIntOrdering);if !k{return nil,false}
    res,k:=sourcewritervec.Map(merged,func(l sourcewriterlist.List[int])(scalachamp.Set[int],bool){return sourceChopperSetFromList(l,intOps)});if !k{return nil,false}
    t3,k:=effects.nanoTime();if !k{return nil,false}
    timeCutting,k=effects.elapsed(t1,t2);if !k{return nil,false};timeMerging,k=effects.elapsed(t2,t3);if !k{return nil,false}
    maxNumberOfParts=smallest.Len()
    forallSmallNode=func(f func(int)bool)bool{for i:=0;i<smallest.Len();i++{if !sourcewriterlist.Forall(smallest.At(i),f){return false}};return true}
    result=res
 }else{
    t0,k:=effects.nanoTime();if !k{return nil,false}
    fast,k:=sourceChopperFastCompute(g.numberOfNodes,g.edges);if !k{return nil,false}
    sccNodes,k:=sourcewritervec.Map(g.importantNodes,fast.idToComponent);if !k{return nil,false}
    t1,k:=effects.nanoTime();if !k{return nil,false}
    same:=func(a,b *Component[int])(bool,bool){_,ak:=sourceChopperIntComponentFields(a);_,bk:=sourceChopperIntComponentFields(b);return a==b,ak&&bk}
    smallest,k:=sourceChopperSmallestAcyclic(g.numberOfNodes,sccNodes,fast.edges,func(c *Component[int])(int,bool){_,k:=sourceChopperIntComponentFields(c);if !k{return 0,false};return c.proxy,true},same);if !k{return nil,false}
    t2,k:=effects.nanoTime();if !k{return nil,false}
    lifted,k:=sourceChopperPenaltySumLift(penalty,func(c *Component[int])(sourcewriterlist.List[Vertex],bool){nodes,k:=sourceChopperIntComponentFields(c);if !k{return sourcewriterlist.List[Vertex]{},false};return sourcewriterlist.MapQualified(nodes,g.toVertex)});if !k{return nil,false}
    merged,k:=sourceChopperMergePrograms(smallest,bound,lifted,sourceChopperComponentOrdering);if !k{return nil,false}
    law,k:=sourceNewChopperValueLaw(sourceChopperIntHash,sourceChopperIntEq,sourceChopperIntEq);if !k{return nil,false}
    componentOps,k:=scalachamp.NewOps(func(c *Component[int])(uint32,bool){return sourceChopperComponentHash(c,law)},func(a,b *Component[int])(bool,bool){return sourceChopperComponentEqual(a,b,law)},same);if !k{return nil,false}
    res,k:=sourcewritervec.Map(merged,func(l sourcewriterlist.List[*Component[int]])(scalachamp.Set[int],bool){s,k:=sourceChopperSetFromList(l,componentOps);if !k{return scalachamp.Set[int]{},false};return sourceChopperComponentSetFlatMap(s,intOps)});if !k{return nil,false}
    t3,k:=effects.nanoTime();if !k{return nil,false}
    elapsed,k:=effects.elapsed(t0,t1);if !k{return nil,false};timeSCC=sourceoption.Some(elapsed)
    timeCutting,k=effects.elapsed(t1,t2);if !k{return nil,false};timeMerging,k=effects.elapsed(t2,t3);if !k{return nil,false}
    maxNumberOfParts=smallest.Len()
    forallSmallNode=func(f func(int)bool)bool{for i:=0;i<smallest.Len();i++{if !sourcewriterlist.Forall(smallest.At(i),func(c *Component[int])bool{nodes,k:=sourceChopperIntComponentFields(c);return k&&sourcewriterlist.Forall(nodes,f)}){return false}};return true}
    result=res
 }
 metrics:=&sourceChopperMetrics{maxNumberOfParts,timeSCC,timeCutting,timeMerging}
 containedInResult:=make([]bool,g.numberOfNodes)
 for i:=0;i<result.Len();i++{if !result.At(i).Each(func(n int)bool{if n<0||n>=len(containedInResult){return false};containedInResult[n]=true;return true}){return nil,false}}
 if !forallSmallNode(func(n int)bool{return n>=0&&n<len(containedInResult)&&containedInResult[n]}){return nil,false}
 containedInSmallest:=make([]bool,g.numberOfNodes)
 if !forallSmallNode(func(n int)bool{if n<0||n>=len(containedInSmallest){return false};containedInSmallest[n]=true;return true}){return nil,false}
 for i:=0;i<g.importantNodes.Len();i++{n:=g.importantNodes.At(i);if n<0||n>=len(containedInSmallest)||!containedInSmallest[n]{return nil,false}}
 return &sourceChopperCutResult{result,metrics},true
}
