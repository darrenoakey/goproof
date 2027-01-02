// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala361–382/505–552 selected generic collection
// source validity, groundness, free-name/subNodes traversal.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceParserCollectionLeavesKnown(t PType,leaf func(PType)bool,active map[PType]bool)bool{
    if _,ok:=sourceParserCollectionClass(t);!ok{return leaf(t)}
    if active[t]{return false}
    active[t]=true
    defer delete(active,t)
    p,known:=sourceParserCollectionProductOf(t);if !known{return false}
    return sourcewriterlist.Forall(p.owner.args,func(a PType)bool{return sourceParserCollectionLeavesKnown(a,leaf,active)})
}
func sourceParserCollectionForall(t PType,f func(PType)(bool,bool))(bool,bool){
    p,known:=sourceParserCollectionProductOf(t);if !known{return false,false}
    known=true
    // Actual typeArguments.forall with independent valid/ground caller.
    result:=sourcewriterlist.Forall(p.owner.args,func(a PType)bool{
        yes,k:=f(a);if !k{known=false;return false};return yes
    })
    return result,known
}
func sourceParserCollectionExistsFree(t PType,p func(string)(bool,bool),visit func(PType,func(string)(bool,bool))(bool,bool))(bool,bool){
    o,known:=sourceParserCollectionProductOf(t);if !known{return false,false}
    // Actual freeTypeVariableName = None, no .exists callback;
    // independent subNodes.exists short-circuits on first true.
    none:=sourceoption.None[string]()
    if none.IsDefined(){return false,false}
    known=true
    found:=!sourcewriterlist.Forall(o.owner.nodes,func(a PType)bool{
        yes,k:=visit(a,p);if !k{known=false;return false};return !yes
    })
    if !known{return false,false}
    return found,true
}
func sourceParserCollectionFreeSet(t PType,visit func(PType)(scalachamp.Set[string],bool))(scalachamp.Set[string],bool){
    var no scalachamp.Set[string]
    p,known:=sourceParserCollectionProductOf(t);if !known{return no,false}
    // Actual subNodes.flatMap returns List of names from each
    // retained Set iterator, then independent toSet builder.
    flat,known:=sourcewriterlist.FlatMapListSetQualified(p.owner.nodes,visit);if !known{return no,false}
    builder,known:=scalachamp.NewBuilder(sourceParserGroundStringOps,scalachamp.SetFactory);if !known{return no,false}
    if !sourcewriterlist.Forall(flat,builder.Add){return no,false}
    first:=builder.Result()
    // Actual freeTypeVariableName None.toSet canonical empty.
    none:=sourceoption.None[string]()
    if none.IsDefined(){return no,false}
    empty,known:=scalachamp.Empty(sourceParserGroundStringOps,scalachamp.SetFactory);if !known{return no,false}
    result,_,known:=scalachamp.Concat(first,empty)
    return result,known
}
