// Scala 2.13.18 immutable TreeSet.scala53/162–183/242–258,
// RedBlackTree.scala190/328–438/668–752/785–870.
// Apache 2.0, EPFL and Lightbend. Selected immutable update and
// different-ordering concat (same-order union held).
package silver
import("math/bits";"gobra-direct/viper/deps/sourcewriterlist")
type sourceChopperImmutableRB[A any]struct{
 key A;value any;left,right *sourceChopperImmutableRB[A];countColor uint32
}
const sourceChopperRBColorBit=uint32(0x80000000)
func sourceChopperImmutableCount[A any](t *sourceChopperImmutableRB[A])uint32{if t==nil{return 0};return t.countColor&^sourceChopperRBColorBit}
func sourceChopperImmutableRed[A any](t *sourceChopperImmutableRB[A])bool{return t!=nil&&t.countColor&sourceChopperRBColorBit==0}
func sourceChopperImmutableTree[A any](black bool,key A,l,r *sourceChopperImmutableRB[A])*sourceChopperImmutableRB[A]{
 count:=sourceChopperImmutableCount(l)+sourceChopperImmutableCount(r)+1
 if black{count|=sourceChopperRBColorBit}
 return &sourceChopperImmutableRB[A]{key,nil,l,r,count}
}
func(t *sourceChopperImmutableRB[A])black()*sourceChopperImmutableRB[A]{
 if t==nil||!sourceChopperImmutableRed(t){return t}
 return &sourceChopperImmutableRB[A]{t.key,t.value,t.left,t.right,t.countColor^sourceChopperRBColorBit}
}
func(t *sourceChopperImmutableRB[A])withLeftRight(l,r *sourceChopperImmutableRB[A])*sourceChopperImmutableRB[A]{
 if t.left==l&&t.right==r{return t}
 return sourceChopperImmutableTree(!sourceChopperImmutableRed(t),t.key,l,r)
}
func(t *sourceChopperImmutableRB[A])blackWithLeft(l *sourceChopperImmutableRB[A])*sourceChopperImmutableRB[A]{
 if t.left==l&&!sourceChopperImmutableRed(t){return t}
 return sourceChopperImmutableTree(true,t.key,l,t.right)
}
func(t *sourceChopperImmutableRB[A])blackWithRight(r *sourceChopperImmutableRB[A])*sourceChopperImmutableRB[A]{
 if t.right==r&&!sourceChopperImmutableRed(t){return t}
 return sourceChopperImmutableTree(true,t.key,t.left,r)
}
func sourceChopperImmutableBalanceLeft[A any](tree,newLeft *sourceChopperImmutableRB[A])*sourceChopperImmutableRB[A]{
 if tree.left==newLeft{return tree}
 if sourceChopperImmutableRed(newLeft){
    nl,nr:=newLeft.left,newLeft.right
    if sourceChopperImmutableRed(nl){
       resultLeft:=nl.black();resultRight:=tree.blackWithLeft(nr)
       return newLeft.withLeftRight(resultLeft,resultRight)
    }else if sourceChopperImmutableRed(nr){
       rr:=nr.right
       resultLeft:=newLeft.blackWithRight(nr.left)
       resultRight:=tree.blackWithLeft(rr)
       return nr.withLeftRight(resultLeft,resultRight)
    }
 }
 return tree.withLeftRight(newLeft,tree.right)
}
func sourceChopperImmutableBalanceRight[A any](tree,newRight *sourceChopperImmutableRB[A])*sourceChopperImmutableRB[A]{
 if tree.right==newRight{return tree}
 if sourceChopperImmutableRed(newRight){
    nl:=newRight.left
    if sourceChopperImmutableRed(nl){
       resultLeft:=tree.blackWithRight(nl.left)
       resultRight:=newRight.blackWithLeft(nl.right)
       return nl.withLeftRight(resultLeft,resultRight)
    }else{
       nr:=newRight.right
       if sourceChopperImmutableRed(nr){
          resultLeft:=tree.blackWithRight(nl)
          resultRight:=nr.black()
          return newRight.withLeftRight(resultLeft,resultRight)
       }
    }
 }
 return tree.withLeftRight(tree.left,newRight)
}
type sourceChopperImmutableTreeSet[A any]struct{
 self *sourceChopperImmutableTreeSet[A]
 tree *sourceChopperImmutableRB[A]
 ordering *sourceChopperOrdering[A]
 same func(A,A)(bool,bool)
}
func(s *sourceChopperImmutableTreeSet[A])known()bool{return s!=nil&&s.self==s&&s.ordering!=nil&&s.ordering.self==s.ordering&&s.same!=nil}
func(s *sourceChopperImmutableTreeSet[A])upd(t *sourceChopperImmutableRB[A],key A)(*sourceChopperImmutableRB[A],bool){
 if t==nil{return sourceChopperImmutableTree(false,key,nil,nil),true}
 // Original overwrite=false, reference eq checked before compare.
 same,k:=s.same(key,t.key);if !k{return nil,false};if same{return t,true}
 cmp,k:=s.ordering.compare(key,t.key);if !k{return nil,false}
 if cmp<0{l,k:=s.upd(t.left,key);if !k{return nil,false};return sourceChopperImmutableBalanceLeft(t,l),true}
 if cmp>0{r,k:=s.upd(t.right,key);if !k{return nil,false};return sourceChopperImmutableBalanceRight(t,r),true}
 return t,true
}
func(s *sourceChopperImmutableTreeSet[A])update(t *sourceChopperImmutableRB[A],key A)(*sourceChopperImmutableRB[A],bool){
 t,k:=s.upd(t,key);if !k{return nil,false};return t.black(),true
}
func sourceChopperImmutableSingleton[A any](key A,ord *sourceChopperOrdering[A],same func(A,A)(bool,bool))(*sourceChopperImmutableTreeSet[A],bool){
 if ord==nil||ord.self!=ord||ord.compare==nil||same==nil{return nil,false}
 // Actual TreeSet.from singleton varargs, generic non-SortedSet
 // iterator updates null tree before constructing retained TreeSet.
 s:=&sourceChopperImmutableTreeSet[A]{ordering:ord,same:same}
 tree,k:=s.update(nil,key);if !k{return nil,false};s.tree=tree;s.self=s;return s,true
}
type sourceChopperImmutableIterator[A any]struct{owner *sourceChopperImmutableTreeSet[A];stack []*sourceChopperImmutableRB[A];index int;lookahead *sourceChopperImmutableRB[A]}
func(i *sourceChopperImmutableIterator[A])findLeftMostOrPop(t *sourceChopperImmutableRB[A])(*sourceChopperImmutableRB[A],bool){
 for t!=nil{
    if t.left==nil{return t,true}
    if i.index>=len(i.stack){return nil,false}
    i.stack[i.index]=t;i.index++;t=t.left
 }
 if i.index==0{return nil,true}
 i.index--;return i.stack[i.index],true
}
func(s *sourceChopperImmutableTreeSet[A])iterator()(*sourceChopperImmutableIterator[A],bool){
 if !s.known(){return nil,false}
 i:=&sourceChopperImmutableIterator[A]{owner:s}
 if s.tree!=nil{
    // Original maximumHeight based on Integer.numberOfLeadingZeros.
    height:=2*(32-bits.LeadingZeros32(sourceChopperImmutableCount(s.tree)+1))-2
    i.stack=make([]*sourceChopperImmutableRB[A],height)
 }
 n,k:=i.findLeftMostOrPop(s.tree);if !k{return nil,false};i.lookahead=n;return i,true
}
func(i *sourceChopperImmutableIterator[A])hasNext()bool{return i.lookahead!=nil}
func(i *sourceChopperImmutableIterator[A])next()(A,bool){
 var no A
 tree:=i.lookahead;if tree==nil{return no,false}
 t,k:=i.findLeftMostOrPop(tree.right);if !k{return no,false};i.lookahead=t
 return tree.key,true
}
func(s *sourceChopperImmutableTreeSet[A])concat(other *sourceChopperImmutableTreeSet[A])(*sourceChopperImmutableTreeSet[A],bool){
 if !s.known()||!other.known()||s.ordering==other.ordering{return nil,false}
 // Selected distinct Ordering.by identities use original iterator
 // update loop, then one newSetOrSelf after complete traversal.
 it,k:=other.iterator();if !k{return nil,false}
 t:=s.tree
 for it.hasNext(){v,k:=it.next();if !k{return nil,false};t,k=s.update(t,v);if !k{return nil,false}}
 if t==s.tree{return s,true}
 x:=&sourceChopperImmutableTreeSet[A]{tree:t,ordering:s.ordering,same:s.same};x.self=x;return x,true
}
func(s *sourceChopperImmutableTreeSet[A])toList()(sourcewriterlist.List[A],bool){
 if !s.known(){return sourcewriterlist.List[A]{},false}
 // Original TreeSet knownSize default -1 (no override); List.from
 // uses iterator, including empty, then canonical Nil if no next.
 it,k:=s.iterator();if !k{return sourcewriterlist.List[A]{},false}
 return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){
    var no A
    if !it.hasNext(){return no,false,true}
    v,k:=it.next();return v,k,k
 })
}
