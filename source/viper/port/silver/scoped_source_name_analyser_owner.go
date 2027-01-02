// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala963–991 actual NameAnalyser initial Nil, global map,
// local PScope.Id Long map, mutable.Set.empty and reset.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceNameAnalyserOwner struct{
    self *NameAnalyser
    messages sourcewriterlist.List[*FastMessage]
    global *sourceDeclarationMap
    local *scalachamp.SourceMutableLookupMap[PScope_Id,*sourceDeclarationMap]
    names *scalachamp.SourceDistinctSet[string]
}
func sourceNameAnalyserScopeHash(x PScope_Id)(uint32,bool){
    // Scala Statics.longHash: unified int when exact signed 32-bit,
    // otherwise java.lang.Long.hashCode.
    i:=int32(x);if int64(i)==x{return uint32(i),true}
    return uint32(uint64(x)^(uint64(x)>>32)),true
}
func newSourceNameAnalyser()(*NameAnalyser,bool){
    messages:=sourcewriterlist.Nil[*FastMessage]()
    global,k:=sourceNewDeclarationMap(false,true);if !k{return nil,false}
    ops,k:=scalachamp.NewOps(sourceNameAnalyserScopeHash,func(a,b PScope_Id)(bool,bool){return a==b,true},func(a,b PScope_Id)(bool,bool){return false,false});if !k{return nil,false}
    local,k:=scalachamp.NewSourceMutableLookupMap[PScope_Id,*sourceDeclarationMap](ops);if !k{return nil,false}
    stringOps,k:=sourceDeclarationMapKeys();if !k{return nil,false}
    names,k:=scalachamp.NewSourceDistinctSet[string](stringOps);if !k{return nil,false}
    // Actual mutable.Set.empty delegates HashSet; source constructor
    // does not create parallel native map/set owners.
    x:=&NameAnalyser{}
    x.sourceNames=&sourceNameAnalyserOwner{x,messages,global,local,names}
    return x,true
}
func sourceNameAnalyserFields(x *NameAnalyser)(*sourceNameAnalyserOwner,bool){
    if x==nil||x.sourceNames==nil{return nil,false}
    o:=x.sourceNames
    if o.self!=x||!o.global.known()||o.local==nil||o.names==nil||x.globalDeclarationMap!=nil||x.localDeclarationMaps!=nil||x.namesInScope_!=nil||!sourceProgramListMatches(o.messages,x.messages){return nil,false}
    return o,true
}
func sourceNameAnalyserSuccess(x *NameAnalyser)(bool,bool){
    o,k:=sourceNameAnalyserFields(x);if !k{return false,false}
    return o.messages.IsEmpty()||sourcewriterlist.Forall(o.messages,func(m *FastMessage)bool{return !m.Error()}),true
}
func sourceNameAnalyserGlobalDefinitions(x *NameAnalyser,name string)(sourcewriterlist.List[PDeclaration],bool){
    var no sourcewriterlist.List[PDeclaration]
    o,k:=sourceNameAnalyserFields(x);if !k{return no,false}
    // Actual HashMap.getOrElse avoids Option boxing; fallback
    // canonical Nil only on miss, actual ArrayBuffer.toSeq on hit.
    ds,found,k:=o.global.decls.Get(name);if !k{return no,false}
    if !found{return sourcewriterlist.Nil[PDeclaration](),true}
    return ds.toSeq()
}
func sourceNameAnalyserReset(x *NameAnalyser)bool{
    o,k:=sourceNameAnalyserFields(x);if !k{return false}
    if !o.global.clear(){return false}
    o.local.Clear()
    return o.names.Clear()
}
