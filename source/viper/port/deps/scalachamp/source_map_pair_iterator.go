// Scala2.13.18 immutable Map.scala/HashMap.scala/ChampCommon.scala
// selected actual Map tuple iterator. EPFL and Lightbend, Inc. dba Akka;
// Apache 2.0. Collision node retained tuple identity is separately held.
package scalachamp
type SourceMapPair[K,V any] struct{Key K;Value V}
type SourceMapPairIterator[K,V any] struct{
    self *SourceMapPairIterator[K,V]
    state *SourceMapValueIterator[K,V] // shared exact ChampBaseIterator fields only
    single *SourceMapPair[K,V]
}
func NewSourceMapPairIterator[K,V any](m Map[K,V])(*SourceMapPairIterator[K,V],bool){
    if !m.Valid(){return nil,false}
    // Original Map0/empty HashMap.iterator returns Iterator.empty.
    if m.Len()==0{return nil,true}
    state:=&SourceMapValueIterator[K,V]{owner:m,currentStackLevel:-1};state.self=state
    x:=&SourceMapPairIterator[K,V]{state:state};x.self=x
    if !m.hashed{
        // Actual Map1 Iterator.single's fresh tuple precedes its iterator
        // demands; Map2–4 allocate each tuple at nextResult.
        if len(m.small)==1{e:=m.small[0];x.single=&SourceMapPair[K,V]{e.Key,e.Value}}
        return x,true
    }
    root:=m.root;if root==nil{return nil,false}
    if len(root.children)!=0&&!state.push(root){return nil,false};if len(root.data)!=0{state.setup(root)}
    return x,true
}
func(i *SourceMapPairIterator[K,V])HasNext()(bool,bool){
    if i==nil{return false,true}
    if i.self!=i||i.state==nil{return false,false}
    return i.state.HasNext()
}
func(i *SourceMapPairIterator[K,V])Next()(*SourceMapPair[K,V],bool){
    if i==nil||i.self!=i||i.state==nil||!i.state.owner.Valid(){return nil,false};s:=i.state
    if !s.owner.hashed{
        if s.current>=len(s.owner.small){return nil,false}
        if i.single!=nil{s.current++;return i.single,true}
        e:=s.owner.small[s.current];p:=&SourceMapPair[K,V]{e.Key,e.Value};s.current++;return p,true
    }
    // Original MapKeyValueTupleIterator.next first hasNext, then actual
    // getPayload and increment. BitmapIndexedMapNode.getPayload fresh
    // tuple. HashCollisionMapNode returns existing retained content tuple,
    // not admitted here because that object identity is not retained.
    more,k:=s.HasNext();if !k||!more||s.currentValueNode.collision{return nil,false}
    e:=s.currentValueNode.data[s.currentValueCursor].entry;p:=&SourceMapPair[K,V]{e.Key,e.Value}
    s.currentValueCursor++;return p,true
}
