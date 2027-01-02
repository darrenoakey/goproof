// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala99–134 actual position/parent/prev/next mutable
// source Option roots and initProperties selected traversal.
package silver
import "gobra-direct/viper/deps/sourceoption"
type sourcePNodeLinksOwner struct{
    self PNode
    parent,prev,next sourceoption.Option[PNode]
    index int32
}
func sourcePNodeLinks(n PNode)(*sourcePNodeLinksOwner,bool){
    if !sourcePNodeOwned(n){return nil,false}
    b:=n.pnodeBase();if b==nil||b.Self()!=n{return nil,false}
    o:=b.sourceLinks
    if o==nil{
        // Admit only genuine selected constructor initial state,
        // never promote existing native parent/prev/next Some.
        if !b.parent.IsEmpty()||!b.prev.IsEmpty()||!b.next.IsEmpty()||b.index!=-1{return nil,false}
        no:=sourceoption.None[PNode]()
        o=&sourcePNodeLinksOwner{n,no,no,no,-1};b.sourceLinks=o
    }
    if o.self!=n||!sourcePDelimitedOptionMatches(b.parent,o.parent)||!sourcePDelimitedOptionMatches(b.prev,o.prev)||!sourcePDelimitedOptionMatches(b.next,o.next)||b.index!=int(o.index){return nil,false}
    return o,true
}
func sourcePNodeSetParent(n PNode,o *sourcePNodeLinksOwner,parent sourceoption.Option[PNode]){
    o.parent=parent;n.pnodeBase().parent=sourcePDelimitedProjection(parent)
}
func sourcePNodeSetPrev(n PNode,o *sourcePNodeLinksOwner,prev sourceoption.Option[PNode]){
    o.prev=prev;n.pnodeBase().prev=sourcePDelimitedProjection(prev)
}
func sourcePNodeSetNext(n PNode,o *sourcePNodeLinksOwner,next sourceoption.Option[PNode]){
    o.next=next;n.pnodeBase().next=sourcePDelimitedProjection(next)
}
func sourcePNodeInitProperties(root PNode)bool{
    active:=make(map[PNode]bool)
    var visit func(PNode)bool
    visit=func(n PNode)bool{
        if _,k:=sourcePNodeLinks(n);!k||active[n]{return false}
        active[n]=true;defer delete(active,n)
        // Actual val ind=0, prev=None, then this.subnodes iterator.
        ind:=int32(0)
        prev:=sourceoption.None[PNode]()
        children,k:=sourceGetPNodeSubnodes(n);if !k{return false}
        for i:=0;i<children.Len();i++{
            c:=children.At(i)
            o,k:=sourcePNodeLinks(c);if !k{return false}
            // Actual distinct Some(this) then index/ind++, exact
            // previous Option occurrence and canonical None.
            sourcePNodeSetParent(c,o,sourceoption.Some(n))
            o.index=ind;c.pnodeBase().index=int(ind);ind++
            sourcePNodeSetPrev(c,o,prev)
            sourcePNodeSetNext(c,o,sourceoption.None[PNode]())
            // Original prev.foreach separate Some(c), then fresh
            // independent Some(c) for local prev before recursion.
            if !prev.IsEmpty(){
                p:=prev.Get();po,k:=sourcePNodeLinks(p);if !k{return false}
                sourcePNodeSetNext(p,po,sourceoption.Some(c))
            }
            prev=sourceoption.Some(c)
            if !visit(c){return false}
        }
        return true
    }
    return visit(root)
}
