// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala56–58 actual existing PNode.subnodesSeq lazy owner.
package silver
import "gobra-direct/viper/deps/sourcewritervec"
type sourcePNodeChildCache struct{
    self PNode
    children sourcewritervec.SourceWriterEffectVector[PNode]
}
func sourcePNodeChildCacheKnown(b *PNodeBase,n PNode,native []PNode)bool{
    o:=b.sourceSubnodes
    if o==nil||o.self!=n||!sourcePNodeOwned(n)||!o.children.Known()||o.children.Len()!=len(native){return false}
    for i,v:=range native{
        if !sourcePDelimitedRef(o.children.At(i),v){return false}
    }
    return true
}
func sourceGetPNodeSubnodes(n PNode)(sourcewritervec.SourceWriterEffectVector[PNode],bool){
    var no sourcewritervec.SourceWriterEffectVector[PNode]
    if !sourcePNodeOwned(n){return no,false}
    b:=n.pnodeBase()
    if b==nil||b.Self()!=n{return no,false}
    _,k:=b.subnodesSeq.GetQualified(func()([]PNode,bool){
        // Actual direct child Vector builder on the same original
        // lazy cell/lock; technical unknown never publishes fallback.
        if b.sourceSubnodes!=nil{return nil,false}
        children,k:=sourceResolverPNodeChildren(n);if !k{return nil,false}
        b.sourceSubnodes=&sourcePNodeChildCache{n,children}
        return children.Values(),true
    },func(cached []PNode)bool{return sourcePNodeChildCacheKnown(b,n,cached)})
    if !k{return no,false}
    return b.sourceSubnodes.children,true
}
