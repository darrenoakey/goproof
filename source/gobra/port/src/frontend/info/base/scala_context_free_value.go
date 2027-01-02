// Source: Type.scala, Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Complete context-free products whose recursive operands are also covered.
// Contextual and syntax-bearing types and AbstractType are not admitted.
// This is an opt-in proof prerequisite, not the live equality or cache API.
package base

import (
    "math/big"

    "gobra-direct/util"
)

type scalaTypeValue struct {
    tag string
    name string
    number *big.Int
    fields []*scalaTypeValue
    hash uint32
}

func scalaTypeProduct(tag string,fields ...*scalaTypeValue) *scalaTypeValue {
    hashes:=make([]uint32,len(fields))
    for i,f:=range fields { if f==nil { return nil }; hashes[i]=f.hash }
    h,ok:=util.ScalaCaseClassValueHash(tag,hashes...)
    if !ok { return nil }
    return &scalaTypeValue{tag:tag,fields:fields,hash:h}
}
func scalaTypeName(name string) *scalaTypeValue {
    h,ok:=util.ScalaUTF16StringHash(name)
    if !ok { return nil }
    return &scalaTypeValue{tag:"#string",name:name,hash:h}
}
func scalaTypeBigInt(number *big.Int) *scalaTypeValue {
    h,ok:=util.ScalaBigIntValueHash(number)
    if !ok { return nil }
    return &scalaTypeValue{tag:"#bigint",number:new(big.Int).Set(number),hash:h}
}
func scalaTypeVector(types []Type, active map[Type]struct{}) *scalaTypeValue {
    fields:=make([]*scalaTypeValue,len(types))
    hashes:=make([]uint32,len(types))
    for i,t:=range types {
        fields[i]=scalaContextFreeValueIn(t,active)
        if fields[i]==nil { return nil }
        hashes[i]=fields[i].hash
    }
    return &scalaTypeValue{tag:"#vector",fields:fields,hash:util.ScalaVectorValueHash(hashes)}
}
// The constructor installs its immutable pretty closure. This is a native
// presence check, not part of the Scala product and not a call to String.
func scalaTypeConstructed(p *prettyType) bool { return p!=nil && p.pretty!=nil }

func scalaContextFreeValue(t Type) *scalaTypeValue {
    return scalaContextFreeValueIn(t,make(map[Type]struct{}))
}

func scalaContextFreeValueIn(t Type, active map[Type]struct{}) *scalaTypeValue {
    // Only the known concrete pointer carriers below are comparable and
    // carry the translated source object's identity. Refuse all other
    // dynamic values before using them as map keys or accessing fields.
    switch t.(type) {
    case *unknownType,*voidType,*nilType,*booleanType,*stringType,
        *unboundedFloatT,*float32T,*float64T,*sortType,*assertionT,*permissionT,
        *IntT,*ArrayT,*SliceT,*VariadicT,*OptionT,*MapT,*ActualPointerT,*GhostPointerT,
        *ChannelT,*FunctionT,*PredT,*InternalTupleT,*InternalSingleMulti,*GhostSliceT,
        *SequenceT,*SetT,*MultisetT,*MathMapT:
    default:
        return nil
    }
    if _,seen:=active[t]; seen { return nil }
    active[t]=struct{}{}
    // This is the current recursive path only. A sibling may own or share
    // the very same concrete value after this recursion has returned.
    defer delete(active,t)
    switch x:=t.(type) {
    case *unknownType:
        if x!=nil && x==UnknownType && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("UnknownType") }
    case *voidType:
        if x!=nil && x==VoidType && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("VoidType") }
    case *nilType:
        if x!=nil && x==NilType && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("NilType") }
    case *booleanType:
        if x!=nil && x==BooleanT && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("BooleanT") }
    case *stringType:
        if x!=nil && x==StringT && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("StringT") }
    case *unboundedFloatT:
        if x!=nil && x==UnboundedFloatT && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("UnboundedFloatT") }
    case *float32T:
        if x!=nil && x==Float32T && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("Float32T") }
    case *float64T:
        if x!=nil && x==Float64T && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("Float64T") }
    case *sortType:
        if x!=nil && x==SortT && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("SortT") }
    case *assertionT:
        if x!=nil && x==AssertionT && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("AssertionT") }
    case *permissionT:
        if x!=nil && x==PermissionT && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("PermissionT") }
    case *IntT:
        if x!=nil && scalaTypeConstructed(x.prettyType) {
            if name,ok:=util.ScalaIntegerKindValueName(x.kind); ok {
                return scalaTypeProduct("IntT",scalaTypeProduct("IntegerKind",scalaTypeName(name)))
            }
        }
    case *ArrayT:
        if x!=nil && scalaTypeConstructed(x.prettyType) && x.length!=nil && x.length.Sign()>=0 {
            return scalaTypeProduct("ArrayT",scalaTypeBigInt(x.length),scalaContextFreeValueIn(x.Elem(),active))
        }
    case *SliceT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("SliceT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *VariadicT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("VariadicT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *OptionT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("OptionT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *MapT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("MapT",scalaContextFreeValueIn(x.Key(),active),scalaContextFreeValueIn(x.Elem(),active)) }
    case *ActualPointerT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("ActualPointerT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *GhostPointerT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("GhostPointerT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *ChannelT:
        if x!=nil && scalaTypeConstructed(x.prettyType) {
            elem:=scalaContextFreeValueIn(x.Elem(),active)
            var mode *scalaTypeValue
            switch x.Mod() { case Bi:mode=scalaTypeProduct("Bi"); case Recv:mode=scalaTypeProduct("Recv"); case Send:mode=scalaTypeProduct("Send") }
            return scalaTypeProduct("ChannelT",elem,mode)
        }
    case *FunctionT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("FunctionT",scalaTypeVector(x.Args(),active),scalaContextFreeValueIn(x.Result(),active)) }
    case *PredT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("PredT",scalaTypeVector(x.Args(),active)) }
    case *InternalTupleT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("InternalTupleT",scalaTypeVector(x.Ts(),active)) }
    case *InternalSingleMulti:
        // No prettyType in this source class. Both required operands must
        // independently be admitted, so its Go zero value is refused.
        if x!=nil { return scalaTypeProduct("InternalSingleMulti",scalaContextFreeValueIn(x.Sin(),active),scalaContextFreeValueIn(x.Mul(),active)) }
    case *GhostSliceT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("GhostSliceT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *SequenceT:
        if x!=nil && x.unaryGhostCollection!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("SequenceT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *SetT:
        if x!=nil && x.unaryGhostCollection!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("SetT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *MultisetT:
        if x!=nil && x.unaryGhostCollection!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("MultisetT",scalaContextFreeValueIn(x.Elem(),active)) }
    case *MathMapT:
        if x!=nil && scalaTypeConstructed(x.prettyType) { return scalaTypeProduct("MathMapT",scalaContextFreeValueIn(x.Key(),active),scalaContextFreeValueIn(x.Elem(),active)) }
    }
    return nil
}
func scalaTypeValueEqual(a,b *scalaTypeValue) bool {
    if a.tag!=b.tag || a.name!=b.name || len(a.fields)!=len(b.fields) { return false }
    if a.number!=nil && (b.number==nil || a.number.Cmp(b.number)!=0) { return false }
    if a.number==nil && b.number!=nil { return false }
    for i,f:=range a.fields { if !scalaTypeValueEqual(f,b.fields[i]) { return false } }
    return true
}
func ScalaContextFreeTypeEqual(a,b Type) (equal,known bool) {
    l,r:=scalaContextFreeValue(a),scalaContextFreeValue(b)
    if l==nil || r==nil { return false,false }
    return scalaTypeValueEqual(l,r),true
}
func ScalaContextFreeTypeHash(t Type) (uint32,bool) {
    v:=scalaContextFreeValue(t)
    if v==nil { return 0,false }
    return v.hash,true
}
