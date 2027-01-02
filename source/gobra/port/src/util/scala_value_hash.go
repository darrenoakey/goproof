// Source contract: Scala 2.13.18 SyntheticMethods, MurmurHash3, Statics,
// BigInt and ScalaNumericConversions; Java String and BigInteger hashCode.
// Explicit product-key helpers only. Do not change the shared runtime's hash.
package util

import (
    "math/big"
    "gobra-direct/viper/deps/scalavalue"
)

// Existing Gobra API delegates to one owner-neutral source-key law.
func ScalaUTF16StringHash(s string) (uint32,bool) { return scalavalue.ScalaUTF16StringHash(s) }
func scalaProductMix(h,field uint32) uint32 { return scalavalue.ScalaProductMix(h,field) }
func scalaProductAvalanche(h uint32) uint32 { return scalavalue.ScalaProductAvalanche(h) }
func ScalaCaseClassValueHash(name string,fields ...uint32) (uint32,bool) { return scalavalue.ScalaCaseClassValueHash(name,fields...) }

// Existing Gobra Vector value hash delegates to the same source
// strict sequence hash, now available to selected Silver List keys.
func ScalaVectorValueHash(fields []uint32) uint32 {
    return scalavalue.ScalaStrictSeqValueHash(fields)
}

// Existing Gobra API delegates to neutral source BigInt law.
func ScalaBigIntValueHash(n *big.Int)(uint32,bool){return scalavalue.ScalaBigIntValueHash(n)}

// ScalaIntegerKindValueHash follows the inherited IntegerKind abstract case
// class's sole constructor String name; native bit width and singleton class
// are not constructor members of that source product.
func ScalaIntegerKindValueName(kind IntegerKind) (string,bool) {
    // The Scala family consists of these singleton objects only. Native
    // value enums expose extra integers, and pointer method sets also
    // satisfy IntegerKind; neither is a translated Scala singleton.
    switch k:=kind.(type) {
    case unboundedKind:
        if k==UnboundedInteger { return "integer",true }
    case signedKind:
        switch k {
        case SignedInteger8: return "int8",true
        case SignedInteger16: return "int16",true
        case DefaultInt,IntWith64Bit: return "int",true
        case SignedInteger32: return "int32",true
        case Rune: return "rune",true
        case SignedInteger64: return "int64",true
        }
    case unsignedKind:
        switch k {
        case Byte: return "byte",true
        case UnsignedInteger8: return "uint8",true
        case UnsignedInteger16: return "uint16",true
        case UnsignedInteger32: return "uint32",true
        case DefaultUInt,UIntWith64Bit: return "uint",true
        case UnsignedInteger64: return "uint64",true
        case UIntPtr: return "uintptr",true
        }
    }
    return "",false
}

func ScalaIntegerKindValueHash(kind IntegerKind) (uint32,bool) {
    value,ok:=ScalaIntegerKindValueName(kind)
    if !ok { return 0,false }
    name,ok:=ScalaUTF16StringHash(value)
    if !ok { return 0,false }
    return ScalaCaseClassValueHash("IntegerKind",name)
}
