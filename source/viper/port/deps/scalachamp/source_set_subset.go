// Scala2.13.18 immutable HashSet subsetOf selected CHAMP traversal.
// Copyright EPFL/Lightbend; Apache 2.0.
package scalachamp
import "math/bits"
func sourceSubsetNodes[A any](a,b *node[A],ops *Ops[A],shift uint)(bool,bool){
    if a==b{return true,true}
    if a==nil{return true,true};if b==nil{return false,true}
    if a.collision{
        if !b.collision{return false,true}
        if len(a.data)>len(b.data){return false,true}
        // Original Vector collision payload forall/contains physical
        // owner iteration is not retained; selected distinct roots held.
        return false,false
    }
    if b.collision{return false,true}
    ab,bb:=a.dataMap|a.nodeMap,b.dataMap|b.nodeMap
    if ab|bb!=bb{return false,true}
    bitmap:=ab&bb
    for skip:=bits.TrailingZeros32(bitmap);skip<32;skip=bits.TrailingZeros32(bitmap){
        bit:=uint32(1)<<skip
        if a.dataMap&bit!=0{
            ai:=index(a.dataMap,bit)
            if b.dataMap&bit!=0{
                bi:=index(b.dataMap,bit)
                yes,k:=ops.equal(a.data[ai].value,b.data[bi].value);if !k||!yes{return yes,k}
            }else{
                child:=b.children[index(b.nodeMap,bit)]
                yes,k:=containsNode(child,ops,a.data[ai],shift+5);if !k||!yes{return yes,k}
            }
        }else{
            if b.dataMap&bit!=0{return false,true}
            yes,k:=sourceSubsetNodes(a.children[index(a.nodeMap,bit)],b.children[index(b.nodeMap,bit)],ops,shift+5);if !k||!yes{return yes,k}
        }
        bitmap^=bit
    }
    return true,true
}
func SourceSetSubsetOf[A any](left,right Set[A])(bool,bool){
    if !left.Valid()||!right.Valid()||left.ops!=right.ops{return false,false}
    if left.hashed{
        // Original HashSet.isEmpty short-circuit before right.isEmpty;
        // concrete hashes use root.subsetOf, otherwise inherited forall.
        if left.Len()==0{return true,true};if right.Len()==0{return false,true}
        if right.hashed{return sourceSubsetNodes(left.root,right.root,left.ops,0)}
        it,k:=NewSourceSetIterator(left);if !k{return false,false}
        for{more,k:=it.HasNext();if !k{return false,false};if !more{return true,true};v,k:=it.Next();if !k{return false,false};yes,k:=right.Contains(v);if !k||!yes{return yes,k}}
    }
    // Compact EmptySet.subsetOf true; Set1–4 concrete forall direct
    // left element order, independent right.contains each.
    for _,v:=range left.small{yes,k:=right.Contains(v);if !k||!yes{return yes,k}}
    return true,true
}
