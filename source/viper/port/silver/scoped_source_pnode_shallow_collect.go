// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala80 / Visitor.scala161–179 actual selected
// PNode.shallowCollect with source root List and retained child Vector.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourcePNodeShallowCollect[R any](root PNode,lift func(PNode)(sourceoption.Option[R],bool))(sourcewriterlist.List[R],bool){
    var noList sourcewriterlist.List[R]
    var noVector sourcewritervec.SourceWriterEffectVector[R]
    if !sourcePNodeOwned(root)||lift==nil{return noList,false}
    active:=make(map[PNode]bool)
    var nodeResult func(PNode)(sourcewriterlist.List[R],sourcewritervec.SourceWriterEffectVector[R],bool)
    nodeResult=func(n PNode)(sourcewriterlist.List[R],sourcewritervec.SourceWriterEffectVector[R],bool){
        if !sourcePNodeOwned(n)||active[n]{return noList,noVector,false}
        active[n]=true;defer delete(active,n)
        // Actual f.lift then Option.fold, selected match produces
        // fresh singleton List and prevents descendant traversal.
        found,k:=lift(n);if !k||!found.Known(){return noList,noVector,false}
        if !found.IsEmpty(){return sourcewriterlist.Literal(found.Get()),noVector,true}
        // Original by-name empty fold branch: subs(n) retained
        // actual Vector then selected strict flatMap receiver family.
        children,k:=sourceGetPNodeSubnodes(n);if !k{return noList,noVector,false}
        var values []R
        for i:=0;i<children.Len();i++{
            l,v,k:=nodeResult(children.At(i))
            if !k||l.Known()==v.Known(){return noList,noVector,false}
            if l.Known(){l.Each(func(a R){values=append(values,a)})}else{
                for j:=0;j<v.Len();j++{values=append(values,v.At(j))}
            }
        }
        result,k:=sourcewritervec.BuildFrom(children,values)
        return noList,result,k
    }
    // Original outer Seq(this).flatMap is actual fresh singleton
    // List receiver; complete result before any caller .flatten.
    return sourcewriterlist.FlatMapSeq(sourcewriterlist.Literal(root),nodeResult)
}
