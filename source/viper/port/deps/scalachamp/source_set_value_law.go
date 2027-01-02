// Scala 2.13.18 immutable Set/HashSet and collection.Set,
// MurmurHash3 original selected value laws. Apache 2.0.
package scalachamp
import("math/bits";"gobra-direct/viper/deps/scalavalue")
// SourceSetValueHash supports retained ordinary compact Set and HashSet
// actual original stored raw hashes from SetHashIterator, not rehashing.
func SourceSetValueHash[A any](s Set[A])(uint32,bool){
    if !s.Valid(){return 0,false}
    var seed uint32;var k bool
    if !s.hashed{seed,k=scalavalue.ScalaUTF16StringHash("Set");if !k{return 0,false}}
    it,k:=NewSourceSetIterator(s);if !k{return 0,false}
    if s.hashed{seed,k=scalavalue.ScalaUTF16StringHash("Set");if !k{return 0,false}}
    var a,b,n uint32;c:=uint32(1)
    for{
        more,k:=it.HasNext();if !k{return 0,false};if !more{break}
        var h uint32
        if s.hashed{
            // Actual SetHashIterator.next checks hasNext independently,
            // stores original hash then advances, returns itself; ## uses
            // that retained raw hash, never invokes element hash again.
            more,k=it.HasNext();if !k||!more{return 0,false}
            node:=it.currentValueNode
            if node==nil||it.currentValueCursor>=len(node.data){return 0,false}
            h=node.data[it.currentValueCursor].raw;it.currentValueCursor++
        }else{
            v,k:=it.Next();if !k{return 0,false};h,k=s.ops.hash(v);if !k{return 0,false}
        }
        a+=h;b^=h;c*=h|1;n++
    }
    h:=scalavalue.ScalaProductMix(scalavalue.ScalaProductMix(seed,a),b)
    h^=bits.RotateLeft32(c*0xcc9e2d51,15)*0x1b873593
    return scalavalue.ScalaProductAvalanche(h^n),true
}
// Original reference identity is separately established by the actual
// retained caller; this is the selected logical remaining equals body.
func SourceSetValueEqual[A any](left,right Set[A])(bool,bool){
    if !left.Valid()||!right.Valid()||left.ops!=right.ops{return false,false}
    if left.hashed&&right.hashed{return independentSourceSetNodeEqual(left.root,right.root,left.ops)}
    // Actual same collection Set canEqual, size then receiver subsetOf.
    if left.Len()!=right.Len(){return false,true}
    if left.hashed{
        if left.root==nil{return true,true};if right.Len()==0{return false,true}
        it,k:=NewSourceSetIterator(left);if !k{return false,false}
        for{more,k:=it.HasNext();if !k{return false,false};if !more{return true,true};v,k:=it.Next();if !k{return false,false};yes,k:=right.Contains(v);if !k||!yes{return yes,k}}
    }
    for _,v:=range left.small{yes,k:=right.Contains(v);if !k||!yes{return yes,k}}
    return true,true
}
func SourceSetUsesOps[A any](s Set[A],ops *Ops[A])bool{return s.Valid()&&s.ops==ops}
