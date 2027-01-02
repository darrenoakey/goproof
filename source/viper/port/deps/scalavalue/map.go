// Source: Scala 2.13.18 MurmurHash3.mapHash/unorderedHash.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package scalavalue

import "math/bits"

// Hash exact source Map binding Tuple2 ## values, not insertion order.
func ScalaMapValueHash(fields []uint32)uint32{
    var a,b uint32
    c:=uint32(1)
    for _,h:=range fields{a+=h;b^=h;c*=h|1}
    seed,_:=ScalaUTF16StringHash("Map")
    h:=ScalaProductMix(ScalaProductMix(seed,a),b)
    k:=bits.RotateLeft32(c*0xcc9e2d51,15)*0x1b873593
    return ScalaProductAvalanche((h^k)^uint32(len(fields)))
}
