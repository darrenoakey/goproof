// Source contract: Scala 2.13.18 SyntheticMethods, MurmurHash3, Statics; Java String.hashCode.
// Scala source: Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// Owner-neutral relocation of existing reviewed explicit product-key functions.
package scalavalue

import ("math/bits"; "unicode/utf16"; "unicode/utf8")

// ScalaUTF16StringHash is java.lang.String.hashCode on a faithfully decoded
// UTF-8 string. Invalid UTF-8 is not proof of a particular JVM UTF-16 value.
func ScalaUTF16StringHash(s string) (uint32,bool) {
    if !utf8.ValidString(s) { return 0,false }
    var h uint32
    for _,unit:=range utf16.Encode([]rune(s)) { h=h*31+uint32(unit) }
    return h,true
}

func ScalaProductMix(h,field uint32) uint32 {
    mixed:=bits.RotateLeft32(field*0xcc9e2d51,15)*0x1b873593
    return bits.RotateLeft32(h^mixed,13)*5+0xe6546b64
}

func ScalaProductAvalanche(h uint32) uint32 {
    h=(h^(h>>16))*0x85ebca6b
    h=(h^(h>>13))*0xc2b2ae35
    return h^(h>>16)
}

// ScalaCaseClassValueHash accepts the actual decoded Scala class name and
// exact precomputed field hashes, not a displayed Go type or a pretty name.
func ScalaCaseClassValueHash(name string,fields ...uint32) (uint32,bool) {
    prefix,ok:=ScalaUTF16StringHash(name)
    if !ok { return 0,false }
    if len(fields)==0 { return prefix,true }
    h:=ScalaProductMix(0xcafebabe,prefix)
    for _,field:=range fields { h=ScalaProductMix(h,field) }
    return ScalaProductAvalanche(h^uint32(len(fields))),true
}

