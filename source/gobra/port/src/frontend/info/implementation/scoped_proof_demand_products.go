// Pinned Gobra Type.scala, Implements.scala and Scala Tuple2 product
// law. Only actual admitted Type/InterfaceT constructor domains below;
// broader semantic types, unsupported syntax and owner identities refuse.
package implementation

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

type scopedProofDemandTypeProduct struct{
    tag string
    receiver *scalaPrimitiveReceiverKey
    interfaceDecl *methodSyntaxProduct
    owner *TypeInfoImpl
    integer util.IntegerKind
    integerName string
}
func describeScopedProofDemandType(t st.Type) (scopedProofDemandTypeProduct,bool) {
    var zero scopedProofDemandTypeProduct
    if tag,ok:=st.ProofDemandSingletonTag(t);ok{return scopedProofDemandTypeProduct{tag:tag},true}
    switch x:=t.(type){
    case *st.InterfaceT:
        if x==nil{return zero,false}
        decl,ok:=methodInterfaceDeclaration(x.Decl());if !ok{return zero,false}
        owner,ok:=scalaReceiverOwnerIdentity(x.Context());if !ok{return zero,false}
        return scopedProofDemandTypeProduct{tag:"InterfaceT",interfaceDecl:&decl,owner:owner},true
    case *st.IntT:
        if x==nil{return zero,false}
        name,ok:=util.ScalaIntegerKindValueName(x.Kind());if !ok{return zero,false}
        return scopedProofDemandTypeProduct{tag:"IntT",integer:x.Kind(),integerName:name},true
    default:
        receiver,known:=scalaPrimitiveReceiverDescribe(t)
        if !known{return zero,false}
        return scopedProofDemandTypeProduct{tag:"$receiver",receiver:&receiver},true
    }
}
func scopedProofDemandTypeEqual(left,right st.Type) (bool,bool) {
    a,ak:=describeScopedProofDemandType(left);b,bk:=describeScopedProofDemandType(right)
    if !ak||!bk{return false,false}
    if a.tag!=b.tag{return false,true}
    switch a.tag{
    case "$receiver":
        return scalaPrimitiveReceiverEqual(left,right)
    case "InterfaceT":
        return a.owner==b.owner&&methodProductEqual(*a.interfaceDecl,*b.interfaceDecl),true
    case "IntT":
        return a.integerName==b.integerName,true
    default:
        // The only default descriptors are the admitted concrete case
        // objects. Same source class is the same source singleton.
        return true,true
    }
}
func scopedProofDemandTypeHash(t st.Type) (uint32,bool) {
    x,ok:=describeScopedProofDemandType(t);if !ok{return 0,false}
    switch x.tag{
    case "$receiver":
        h,known:=scalaPrimitiveReceiverHash(t);return uint32(h),known
    case "InterfaceT":
        decl,ok:=methodProductHash(*x.interfaceDecl);if !ok{return 0,false}
        owner,ok:=scalaReceiverOwnerIdentityHash(x.owner);if !ok{return 0,false}
        return util.ScalaCaseClassValueHash("InterfaceT",decl,owner)
    case "IntT":
        kind,ok:=util.ScalaIntegerKindValueHash(x.integer);if !ok{return 0,false}
        return util.ScalaCaseClassValueHash("IntT",kind)
    default:
        return util.ScalaCaseClassValueHash(x.tag)
    }
}

// Each Require/Guarantee invocation allocates the actual source Tuple2.
// Structural equality is not reference identity: a distinct fresh tuple
// keeps its own native boxed reference even for the same constructor values.
type scopedProofDemandTuple struct{ demand scopedImplementationDemand }
func admitScopedProofDemandTuple(x *scopedProofDemandTuple) bool {
    if x==nil||x.demand.itf==nil{return false}
    _,a:=describeScopedProofDemandType(x.demand.sub)
    _,b:=describeScopedProofDemandType(x.demand.itf)
    return a&&b
}
func scopedProofDemandTupleHash(x *scopedProofDemandTuple) (uint32,bool) {
    if !admitScopedProofDemandTuple(x){return 0,false}
    left,ok:=scopedProofDemandTypeHash(x.demand.sub);if !ok{return 0,false}
    right,ok:=scopedProofDemandTypeHash(x.demand.itf);if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("Tuple2",left,right)
}
func scopedProofDemandTupleEqual(a,b *scopedProofDemandTuple) (bool,bool) {
    if !admitScopedProofDemandTuple(a)||!admitScopedProofDemandTuple(b){return false,false}
    if a==b{return true,true}
    same,known:=scopedProofDemandTypeEqual(a.demand.sub,b.demand.sub)
    if !known||!same{return same,known}
    return scopedProofDemandTypeEqual(a.demand.itf,b.demand.itf)
}

// One immutable pure product law shared across the cooperating owners;
// it contains no owner, source value, cache, collection or scope state.
// This is the common Scala Type/Tuple2 law, not an inferred equality of
// separately allocated Ops closures. Contextual owner hashes retain their
// previously reviewed stable process identity (not JVM numeric replay).
var scopedProofDemandOps=func()*scalachamp.Ops[*scopedProofDemandTuple]{
    ops,ok:=scalachamp.NewOps(scopedProofDemandTupleHash,scopedProofDemandTupleEqual,
        func(a,b *scopedProofDemandTuple)(bool,bool){
            if !admitScopedProofDemandTuple(a)||!admitScopedProofDemandTuple(b){return false,false}
            return a==b,true
        })
    if !ok{panic("invalid scoped proof demand product law")}
    return ops
}()
