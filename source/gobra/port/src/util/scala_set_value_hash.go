// Source: Scala 2.13.18 MurmurHash3.unorderedHash/setHash.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package util

import "math/bits"

// ScalaSetValueHash accepts the actual Set iterator's element ## hashes.
// This is unordered setHash, not Vector hash, comparison equivalence,
// or an identity hash of the native Set representation.
func ScalaSetValueHash(fields []uint32)uint32{
    var a,b uint32
    c:=uint32(1)
    for _,h:=range fields{a+=h;b^=h;c*=h|1}
    seed,_:=ScalaUTF16StringHash("Set")
    h:=scalaProductMix(scalaProductMix(seed,a),b)
    k:=bits.RotateLeft32(c*0xcc9e2d51,15)*0x1b873593
    return scalaProductAvalanche((h^k)^uint32(len(fields)))
}
