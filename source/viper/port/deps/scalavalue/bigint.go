// Source contract: Scala 2.13.18 BigInt unified primitive hash and
// Java BigInteger hashCode. Relocated existing reviewed Gobra law;
// no shared runtime hash replacement.
package scalavalue
import "math/big"

// ScalaBigIntValueHash implements BigInt's unified primitive hash when the
// number fits signed Long; outside it, Java BigInteger hashes unsigned 32-bit
// magnitude words in big-endian order and applies the sign. Go Bytes returns
// the absolute magnitude independently of machine word width.
func ScalaBigIntValueHash(n *big.Int) (uint32,bool) {
    if n==nil { return 0,false }
    if n.IsInt64() {
        v:=n.Int64()
        if int64(int32(v))==v { return uint32(int32(v)),true }
        u:=uint64(v)
        return uint32(u)^uint32(u>>32),true
    }
    magnitude:=n.Bytes()
    var h uint32
    i:=0
    width:=len(magnitude)%4
    if width==0 { width=4 }
    for i<len(magnitude) {
        var word uint32
        for j:=0; j<width; j++ { word=word<<8|uint32(magnitude[i+j]) }
        h=h*31+word
        i+=width
        width=4
    }
    if n.Sign()<0 { h=0-h }
    return h,true
}

