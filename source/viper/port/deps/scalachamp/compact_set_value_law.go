// Scala 2.13.18 collection.Set.equals/hashCode and MurmurHash3
// selected compact positive Set1/Set2 value law. Apache 2.0.
package scalachamp
import("math/bits";"gobra-direct/viper/deps/scalavalue")
func SourceCompactSetValueHash[A any](s Set[A])(uint32,bool){
    if !s.Valid()||s.hashed||s.Len()<1||s.Len()>2{return 0,false}
    // Original setHash uses unorderedHash actual source iterator.
    it,k:=NewSourceSetIterator(s);if !k{return 0,false}
    var a,b,n uint32;c:=uint32(1)
    for{more,k:=it.HasNext();if !k{return 0,false};if !more{break};v,k:=it.Next();if !k{return 0,false}
        h,k:=s.ops.hash(v);if !k{return 0,false};a+=h;b^=h;c*=h|1;n++
    }
    seed,k:=scalavalue.ScalaUTF16StringHash("Set");if !k{return 0,false}
    h:=scalavalue.ScalaProductMix(scalavalue.ScalaProductMix(seed,a),b)
    h^=bits.RotateLeft32(c*0xcc9e2d51,15)*0x1b873593 // original mixLast
    return scalavalue.ScalaProductAvalanche(h^n),true
}
func SourceCompactSetValueEqual[A any](s,t Set[A])(bool,bool){
    if !s.Valid()||!t.Valid()||s.ops!=t.ops||s.hashed||t.hashed||s.Len()<1||s.Len()>2||t.Len()<1||t.Len()>2{return false,false}
    // Caller supplies original reference identity test independently.
    // Actual compact canEqual true, size then subsetOf = forall;
    // Set1/2 forall direct field callbacks in original order.
    if s.Len()!=t.Len(){return false,true}
    for _,v:=range s.small{yes,k:=t.Contains(v);if !k||!yes{return yes,k}}
    return true,true
}
