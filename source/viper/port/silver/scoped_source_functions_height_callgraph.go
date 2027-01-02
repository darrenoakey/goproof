// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Functions.scala48–69 named String function call graph.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceHeightString=scala21318treeseqmap.SourceTreeSeqKey
type ScopedSourceFunctionHeightGraphWitness struct{
    // Original String occurrences are independently witnessed for each
    // concrete source name getter. No conversion from raw text to identity.
    NameOccurrence func(Node,string)(sourceHeightString,bool)
    JavaHash func(sourceHeightString)(uint32,bool)
    JavaEqual func(sourceHeightString,sourceHeightString)(bool,bool)
    graph *sourceHeightGraphWitness[sourceHeightString]
    present *sourceSCCJavaPresent
    integers *sourceGabowIntegerWitness
}
func(w *ScopedSourceFunctionHeightGraphWitness)known()bool{return w!=nil&&w.NameOccurrence!=nil&&w.JavaHash!=nil&&w.JavaEqual!=nil&&w.graph!=nil&&w.present!=nil&&w.integers.valid()}
func(w *ScopedSourceFunctionHeightGraphWitness)name(n Node,text string)(sourceHeightString,bool){
    v,k:=w.NameOccurrence(n,text);return v,k&&scala21318treeseqmap.SourceTreeSeqKeyMatches(v,text)
}
func(w *ScopedSourceFunctionHeightGraphWitness)stringLaw()*sourceSCCJavaKeyLaw[sourceHeightString]{
    return &sourceSCCJavaKeyLaw[sourceHeightString]{
        hash:func(v sourceHeightString)(uint32,bool){
            if !scala21318treeseqmap.SourceTreeSeqKeyKnown(v){return 0,false}
            h,k:=w.JavaHash(v);if !k{return 0,false}
            logical,k:=scala21318treeseqmap.SourceTreeSeqKeyLogicalHash(v);return h,k&&h==logical
        },
        same:scala21318treeseqmap.SourceTreeSeqKeySame,
        equal:func(a,b sourceHeightString)(bool,bool){
            if !scala21318treeseqmap.SourceTreeSeqKeyKnown(a)||!scala21318treeseqmap.SourceTreeSeqKeyKnown(b){return false,false}
            eq,k:=w.JavaEqual(a,b);if !k{return false,false}
            logical,k:=scala21318treeseqmap.SourceTreeSeqKeyEqual(a,b);return eq,k&&eq==logical
        },
    }
}
func sourceFunctionHeightCallGraph(p *Program,subs func(*Function)(SourceDomainSeq[Exp],bool),w *ScopedSourceFunctionHeightGraphWitness)(*sourceHeightGraph[sourceHeightString],bool){
    if !w.known()||subs==nil{return nil,false}
    // Actual named DefaultDirectedGraph constructed before first
    // program.functions getter and complete vertex insertion.
    graph,k:=sourceNewHeightGraph(w.stringLaw(),w.graph);if !k{return nil,false}
    fields,k:=ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
    if !sourcewriterlist.Forall(fields.Functions,func(f *Function)bool{
        name:=f.Name();key,k:=w.name(f,name);return k&&graph.addVertex(key)
    }){return nil,false}
    // Original independent second program.functions getter, full
    // actual subs(f) callback and foreach each retained List/Vector.
    fields,k=ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
    process:=func(f *Function,e Exp)bool{
        return sourceProgramPreorder(e,func(n Node)bool{
            call,ok:=n.(*FuncApp);if !ok{return true}
            if _,k:=sourceProgramFunctionAppArgs(call);!k{return false}
            targetName:=call.Funcname();to,k:=w.name(call,targetName);if !k{return false}
            fromName:=f.Name();from,k:=w.name(f,fromName);return k&&graph.addEdge(from,to)
        },make(map[Node]bool))
    }
    if !sourcewriterlist.Forall(fields.Functions,func(f *Function)bool{
        expressions,k:=subs(f);if !k||!expressions.known(){return false}
        if expressions.list.Known(){return sourcewriterlist.Forall(expressions.list,func(e Exp)bool{return process(f,e)})}
        for i:=0;i<expressions.vector.Len();i++{if !process(f,expressions.vector.At(i)){return false}};return true
    }){return nil,false}
    return graph,true
}
