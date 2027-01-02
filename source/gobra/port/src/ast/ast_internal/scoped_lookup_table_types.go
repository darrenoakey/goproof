// Pinned Gobra Program.scala:33–48, Desugar.scala:145–176,3359–3399.
// Actual source table key/type carriers shared between frontend producer
// and internal LookupTable; aliases do not allocate new source objects.
package internal

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/frontend/sourcebase/scalasorted"
    "gobra-direct/theory"
    "gobra-direct/util"
    "unicode/utf8"
)

// Actual fresh Tuple2(String,Addressability) source lookup key, with
// structural equality distinct from occurrence reference. The eventual
// source registration producers must retain their original key objects.
type SourceDefinedTypeKey struct{
    Name string
    Addressability theory.Addressability
}
type SourceDefinedTypeMap = scalachamp.Map[*SourceDefinedTypeKey,Type]

func newSourceDefinedTypeKeyOps()(*scalachamp.Ops[*SourceDefinedTypeKey],bool){
    return scalachamp.NewOps(
        func(k *SourceDefinedTypeKey)(uint32,bool){
            if k==nil{return 0,false}
            n,ok:=util.ScalaUTF16StringHash(k.Name);if !ok{return 0,false}
            a,ok:=util.ScalaUTF16StringHash(k.Addressability.String());if !ok{return 0,false}
            return util.ScalaCaseClassValueHash("Tuple2",n,a)
        },
        func(a,b *SourceDefinedTypeKey)(bool,bool){
            if a==nil||b==nil{return false,false}
            if a==b{return true,true}
            if !utf8.ValidString(a.Name)||!utf8.ValidString(b.Name){return false,false}
            return a.Name==b.Name&&a.Addressability==b.Addressability,true
        },
        func(a,b *SourceDefinedTypeKey)(bool,bool){
            if a==nil||b==nil{return false,false};return a==b,true
        })
}

// Actual immutable source maps; each generic alias retains its original
// factory, iteration order, key representative and SortedSet identity.
type SourceMemberProxiesMap = scalachamp.Map[Type,scalasorted.Set[MemberProxy]]
type SourceInterfaceImplementationsMap = scalachamp.Map[*InterfaceT,scalasorted.Set[Type]]
