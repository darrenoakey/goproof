// Source: Scala 2.13.18 MurmurHash3.listHash, indexedSeqHash and rangeHash.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// Owner-neutral relocation of existing strict Seq value hash.
package scalavalue

// ScalaStrictSeqValueHash uses precomputed element hashes. The List and IndexedSeq
// source's arithmetic progression branch also applies to any two elements,
// including equal hashes. For three or more a zero difference is not a range.
func ScalaStrictSeqValueHash(fields []uint32) uint32 {
    seed,_:=ScalaUTF16StringHash("Seq")
    if len(fields)>=2 {
        step:=fields[1]-fields[0]
        rangeLike:=len(fields)==2 || step!=0
        for i:=2; rangeLike && i<len(fields); i++ {
            rangeLike=fields[i]-fields[i-1]==step
        }
        if rangeLike {
            return ScalaProductAvalanche(ScalaProductMix(ScalaProductMix(ScalaProductMix(seed,fields[0]),step),fields[len(fields)-1]))
        }
    }
    h:=seed
    for _,field:=range fields { h=ScalaProductMix(h,field) }
    return ScalaProductAvalanche(h^uint32(len(fields)))
}

