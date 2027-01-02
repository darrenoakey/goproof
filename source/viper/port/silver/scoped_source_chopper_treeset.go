// Scala 2.13.18 mutable TreeSet.scala30–100/194 and
// mutable RedBlackTree.scala24–80/183–247/387–420/444–454.
// Apache 2.0; EPFL and Lightbend copyright. Selected actual TreeSet
// insertion/contains/foreachKey; deletion/ranges/iterators held.
package silver
type sourceChopperOrdering[A any]struct{self *sourceChopperOrdering[A];compare func(A,A)(int,bool)}
func sourceNewChopperOrdering[A any](compare func(A,A)(int,bool))(*sourceChopperOrdering[A],bool){
 if compare==nil{return nil,false}
 o:=&sourceChopperOrdering[A]{compare:compare};o.self=o;return o,true
}
func sourceChopperIntCompare(a,b int)(int,bool){
 if int(int32(a))!=a||int(int32(b))!=b{return 0,false}
 if a==b{return 0,true};if a<b{return -1,true};return 1,true
}
var sourceChopperIntOrdering=func()*sourceChopperOrdering[int]{o,_:=sourceNewChopperOrdering(sourceChopperIntCompare);return o}()
type sourceChopperRBNode[A any]struct{key A;value any;red bool;left,right,parent *sourceChopperRBNode[A]}
type sourceChopperRBTree[A any]struct{root *sourceChopperRBNode[A];size int32}
type sourceChopperTreeSet[A any]struct{self *sourceChopperTreeSet[A];tree *sourceChopperRBTree[A];ordering *sourceChopperOrdering[A]}
func sourceNewChopperTreeSet[A any](ordering *sourceChopperOrdering[A])(*sourceChopperTreeSet[A],bool){
 tree:=&sourceChopperRBTree[A]{}
 if ordering==nil||ordering.self!=ordering||ordering.compare==nil{return nil,false}
 s:=&sourceChopperTreeSet[A]{tree:tree,ordering:ordering};s.self=s;return s,true
}
func(s *sourceChopperTreeSet[A])known()bool{return s!=nil&&s.self==s&&s.tree!=nil&&s.ordering!=nil&&s.ordering.self==s.ordering&&s.ordering.compare!=nil}
func sourceChopperRBRed[A any](n *sourceChopperRBNode[A])bool{return n!=nil&&n.red}
func(s *sourceChopperTreeSet[A])getNode(key A)(*sourceChopperRBNode[A],bool){
 if !s.known(){return nil,false}
 for n:=s.tree.root;n!=nil;{
    cmp,k:=s.ordering.compare(key,n.key);if !k{return nil,false}
    if cmp<0{n=n.left}else if cmp>0{n=n.right}else{return n,true}
 }
 return nil,true
}
func(s *sourceChopperTreeSet[A])contains(key A)(bool,bool){v,k:=s.getNode(key);return v!=nil,k}
func(t *sourceChopperRBTree[A])rotateLeft(x *sourceChopperRBNode[A])bool{
 if x==nil{return true}
 y:=x.right;if y==nil{return false}
 x.right=y.left
 if y.left!=nil{y.left.parent=x}
 y.parent=x.parent
 if x.parent==nil{t.root=y}else if x==x.parent.left{x.parent.left=y}else{x.parent.right=y}
 y.left=x;x.parent=y;return true
}
func(t *sourceChopperRBTree[A])rotateRight(x *sourceChopperRBNode[A])bool{
 if x==nil{return true}
 y:=x.left;if y==nil{return false}
 x.left=y.right
 if y.right!=nil{y.right.parent=x}
 y.parent=x.parent
 if x.parent==nil{t.root=y}else if x==x.parent.right{x.parent.right=y}else{x.parent.left=y}
 y.right=x;x.parent=y;return true
}
func(t *sourceChopperRBTree[A])fixAfterInsert(node *sourceChopperRBNode[A])bool{
 z:=node
 for sourceChopperRBRed(z.parent){
    if z.parent.parent==nil{return false}
    if z.parent==z.parent.parent.left{
       y:=z.parent.parent.right
       if sourceChopperRBRed(y){
          z.parent.red=false;y.red=false;z.parent.parent.red=true;z=z.parent.parent
       }else{
          if z==z.parent.right{z=z.parent;if !t.rotateLeft(z){return false}}
          z.parent.red=false;z.parent.parent.red=true
          if !t.rotateRight(z.parent.parent){return false}
       }
    }else{
       y:=z.parent.parent.left
       if sourceChopperRBRed(y){
          z.parent.red=false;y.red=false;z.parent.parent.red=true;z=z.parent.parent
       }else{
          if z==z.parent.left{z=z.parent;if !t.rotateRight(z){return false}}
          z.parent.red=false;z.parent.parent.red=true
          if !t.rotateLeft(z.parent.parent){return false}
       }
    }
 }
 t.root.red=false
 return true
}
func(s *sourceChopperTreeSet[A])addOne(key A)bool{
 if !s.known(){return false}
 t:=s.tree
 var y *sourceChopperRBNode[A]
 x:=t.root
 cmp:=1
 for x!=nil&&cmp!=0{
    y=x
    var k bool
    cmp,k=s.ordering.compare(key,x.key);if !k{return false}
    if cmp<0{x=x.left}else{x=x.right}
 }
 if cmp==0{y.value=nil;return true}
 z:=&sourceChopperRBNode[A]{key:key,value:nil,red:true,parent:y}
 if y==nil{t.root=z}else if cmp<0{y.left=z}else{y.right=z}
 if !t.fixAfterInsert(z){return false}
 t.size++
 return true
}
func(s *sourceChopperTreeSet[A])add(key A)(bool,bool){
 // Original mutable.Set.add: !contains then actual coll += elem.
 found,k:=s.contains(key);if !k{return false,false}
 if found{return false,true}
 return true,s.addOne(key)
}
func(s *sourceChopperTreeSet[A])each(f func(A)bool)bool{
 if !s.known()||f==nil{return false}
 var g func(*sourceChopperRBNode[A])bool
 g=func(n *sourceChopperRBNode[A])bool{
    l:=n.left
    if l!=nil&&!g(l){return false}
    if !f(n.key){return false}
    r:=n.right
    return r==nil||g(r)
 }
 r:=s.tree.root
 return r==nil||g(r)
}
