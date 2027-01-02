// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Functions.scala85–145 selected false considerUnfoldings branch.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scala21318treeseqmap")
type ScopedSourceFunctionsHeightsWitness struct{
    Module func()bool
    Named *ScopedSourceFunctionHeightGraphWitness
    condensed *sourceHeightGraphWitness[*sourceHeightSCCWrapper]
    cycle *sourceHeightCycleWitness
}
func(w *ScopedSourceFunctionsHeightsWitness)known()bool{return w!=nil&&w.Module!=nil&&w.Named.known()&&w.condensed!=nil&&w.cycle.known()}
func ScopedSourceFunctionsHeightsModule(w *ScopedSourceFunctionsHeightsWitness)bool{return w.known()&&w.Module()}
type sourceHeightJavaEdgeWrapper struct{underlying *sourceSCCGraphSet[*sourceHeightDefaultEdge[sourceHeightString]]}
type sourceHeightTopoScalaIterator struct{underlying *sourceHeightTopologicalIterator}
func sourceHeightResultMap(result *scalachamp.SourceMutableLookupMap[sourceHeightString,int32],keys *scalachamp.Ops[sourceHeightString])(scalachamp.Map[sourceHeightString,int32],bool){
    var no scalachamp.Map[sourceHeightString,int32]
    // Original result.toMap immutable.Map.from; empty Iterable guard
    // precedes builder. Positive mutable.HashMap uses actual iterator.
    n,k:=result.Size();if !k{return no,false}
    ops,k:=scalachamp.NewMapOps(keys,func(a,b int32)(bool,bool){return false,false});if !k{return no,false}
    if n==0{return scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)}
    builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return no,false}
    if !result.IteratePairs(func(p *scalachamp.SourceMutableMapPair[sourceHeightString,int32])bool{return builder.Add(p.Key(),p.Value())}){return no,false}
    return builder.Result(),true
}
func ScopedSourceFunctionsHeights(p *Program,considerUnfoldings bool,w *ScopedSourceFunctionsHeightsWitness)(scalachamp.Map[scala21318treeseqmap.SourceTreeSeqKey,int32],bool){
    var no scalachamp.Map[sourceHeightString,int32]
    if !w.known(){return no,false}
    // Original private mutable.Map() before conditional graph construction,
    // actual immutable String key ##/equals and same retained reference.
    law:=w.Named.stringLaw();keys,k:=scalachamp.NewOps(law.hash,law.equal,law.same);if !k{return no,false}
    result,k:=scalachamp.NewSourceMutableLookupMap[sourceHeightString,int32](keys);if !k{return no,false}
    if considerUnfoldings{return no,false} // original positive callback held
    callGraph,k:=sourceFunctionHeightCallGraph(p,sourceFunctionAllSubexpressions,w.Named);if !k{return no,false}
    // Original Gabow inspector then stronglyConnectedSets.asScala fresh view.
    gabow,k:=sourceNewSCCGabow(callGraph.graph,callGraph.law,w.Named.present,w.Named.integers);if !k{return no,false}
    sets,k:=gabow.connectedSets();if !k{return no,false}
    stronglyConnectedSets:=&sourceSCCScalaJListWrapper[sourceHeightString]{sets}
    condensed,k:=sourceNewHeightGraph(sourceHeightSCCKeyLaw(),w.condensed);if !k{return no,false}
    if !stronglyConnectedSets.underlying.each(func(v *sourceSCCJavaSet[sourceHeightString])bool{
        actual,k:=sourceHeightNewSCCWrapper(v,callGraph.law);return k&&condensed.addVertex(actual)
    }){return no,false}
    // Original closure find contains/get/fresh asScala for every source and
    // target occurrence independently.
    condensationOf:=func(v sourceHeightString)(*sourceHeightSCCWrapper,bool){return sourceHeightFindCondensation(stronglyConnectedSets,v,callGraph.law)}
    es,k:=callGraph.edges();if !k{return no,false};edges:=&sourceHeightJavaEdgeWrapper{es}
    if !edges.underlying.each(func(e *sourceHeightDefaultEdge[sourceHeightString])bool{
        s,k:=callGraph.endpoint(e,true);if !k{return false};sourceSet,k:=condensationOf(s);if !k{return false}
        t,k:=callGraph.endpoint(e,false);if !k{return false};targetSet,k:=condensationOf(t);if !k{return false}
        same,k:=sourceHeightSCCWrapperEqual(sourceSet,targetSet);if !k{return false}
        if !same{return condensed.addEdge(sourceSet,targetSet)};return true
    }){return no,false}
    // Original acyclic assertion uses actual complete ProbeIterator, not
    // SCC equivalence or the later topological order as a substitute.
    cycle,k:=sourceHeightDetectCycles(condensed,w.Named.present,w.cycle);if !k||cycle{return no,false}
    height:=int32(0)
    top,k:=sourceNewHeightTopologicalIterator(condensed,w.Named.present);if !k{return no,false}
    it:=&sourceHeightTopoScalaIterator{top}
    for{
        has,k:=it.underlying.hasNext();if !k{return no,false};if !has{break}
        condensation,k:=it.underlying.next();if !k{return no,false}
        if !condensation.each(func(f sourceHeightString)bool{return result.AddOne(f,height)}){return no,false}
        height++
    }
    return sourceHeightResultMap(result,keys)
}
