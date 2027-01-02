// Source: Scala 2.13.18 collection.Set.scala62–70,108;
// immutable.Set.scala97–114; immutable.HashSet.scala202–206,
// 1392–1418,1822–1829. Copyright EPFL and Lightbend, Inc. dba Akka;
// Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
// Selected independent immutable List/Vector toSet value equality.
// Existing retained CHAMP nodes only; no general Set identity claim.
package scalachamp

// Exact Scala HashSet root equality for two independently constructed
// source Sets. Payload hashes are compared before any key equality;
// content traverses payloads forward and physical child array reverse.
func independentSourceSetNodeEqual[A any](left,right *node[A],ops *Ops[A])(bool,bool){
    if left==right{return true,true}
    if left==nil||right==nil{return false,true}
    if left.collision!=right.collision{return false,true}
    if left.collision{
        if left.collisionHash!=right.collisionHash||len(left.data)!=len(right.data){return false,true}
        // Source collision content.forall(other.content.contains):
        // Seq.contains compares stored right occurrence to the query.
        for _,l:=range left.data{
            found:=false
            for _,r:=range right.data{
                equal,known:=ops.equal(r.value,l.value)
                if !known{return false,false}
                if equal{found=true;break}
            }
            if !found{return false,true}
        }
        return true,true
    }
    if left.cached!=right.cached||left.nodeMap!=right.nodeMap||
        left.dataMap!=right.dataMap||left.size!=right.size{return false,true}
    if len(left.data)!=len(right.data)||len(left.children)!=len(right.children){return false,false}
    for i,l:=range left.data{
        if l.raw!=right.data[i].raw{return false,true}
    }
    for i,l:=range left.data{
        equal,known:=ops.equal(l.value,right.data[i].value)
        if !known||!equal{return equal,known}
    }
    // Scala content[] appends reverse-physical child references after
    // its forward payloads. Existing Go children[] is in logical index
    // order, so do not use ordinary iterator child order here.
    for i:=len(left.children)-1;i>=0;i--{
        equal,known:=independentSourceSetNodeEqual(left.children[i],right.children[i],ops)
        if !known||!equal{return equal,known}
    }
    return true,true
}

// The selected source operation is left.toSet == right.toSet on
// actual independently constructed standard immutable List/Vector
// occurrences. Their toSet invokes Set.from and, unless known empty,
// the ordinary Set builder. No native Set identity inference, no
// arbitrary existing Set aliases or SortedSet reused.
func SourceIndependentSeqToSetsEqual[A any](left,right []A,ops *Ops[A])(bool,bool){
    if !ops.valid(){return false,false}
    // Actual left expression, then actual right expression, then equals.
    fromSeq:=func(values []A)(Set[A],bool){
        // Actual List.Nil/Vector0 knownSize == 0 takes Set.empty.
        if len(values)==0{return Empty(ops,SetFactory)}
        b,known:=NewBuilder(ops,SetFactory)
        if !known||!b.AddValues(values){return Set[A]{},false}
        return b.Result(),true
    }
    x,known:=fromSeq(left)
    if !known{return false,false}
    y,known:=fromSeq(right)
    if !known{return false,false}
    if x.hashed&&y.hashed{
        return independentSourceSetNodeEqual(x.root,y.root,ops)
    }
    // Standard compact Set.equals/HashSet non-HashSet fallback:
    // canEqual true for these concrete standard classes, size before
    // subsetOf. Independently created empty singleton has no callback.
    if x.Len()!=y.Len(){return false,true}
    equal,known:=true,true
    stop:=x.Each(func(v A)bool{
        equal,known=y.Contains(v)
        return known&&equal
    })
    if !known{return false,false}
    // A failed Each with no false comparison is technical, not unequal.
    if !stop&&equal{return false,false}
    return equal,true
}
