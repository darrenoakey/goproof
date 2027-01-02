// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala528–552/1211 actual collection type, PGrouped and
// PPairArgument first-list products; position and derived Lists excluded.
package silver
import "gobra-direct/viper/deps/scalavalue"
type sourceParserCollectionProduct struct{
    owner *sourceParserCollectionOwner
    tag string
    left,right *PReserved
    first,second PType
    comma *PReserved
}
func sourceParserCollectionClass(t PType)(PGenericType,bool){
    switch x:=t.(type){
    case *PSeqType:return x,true
    case *PSetType:return x,true
    case *PMultisetType:return x,true
    case *PMapType:return x,true
    default:return nil,false
    }
}
func sourceParserCollectionProductOf(t PType)(sourceParserCollectionProduct,bool){
    var no sourceParserCollectionProduct
    g,ok:=sourceParserCollectionClass(t);if !ok{return no,false}
    o,known:=sourceParserCollectionFields(g);if !known{return no,false}
    var tag string
    var expected PReservedString
    switch t.(type){
    case *PSeqType:tag,expected="PSeqType",Seq
    case *PSetType:tag,expected="PSetType",Set
    case *PMultisetType:tag,expected="PMultisetType",Multiset
    case *PMapType:tag,expected="PMapType",Map
    }
    if o.keyword.Rs()!=expected{return no,false}
    p:=sourceParserCollectionProduct{owner:o,tag:tag}
    switch group:=o.group.(type){
    case *PGrouped[PType]:
        if o.pair!=nil{return no,false}
        p.left,p.first,p.right=group.L(),group.Inner(),group.R()
    case *PGrouped[*PPairArgument[PType,PType]]:
        if o.pair==nil||o.pair!=group.Inner(){return no,false}
        p.left,p.right=group.L(),group.R()
        p.first,p.comma,p.second=o.pair.First(),o.pair.C(),o.pair.Second()
        if !sourcePNodeOwned(p.comma)||p.comma.Rs()!=Comma{return no,false}
    default:return no,false
    }
    if !sourcePNodeOwned(p.left)||p.left.Rs()!=LBracket||!sourcePNodeOwned(p.right)||p.right.Rs()!=RBracket{return no,false}
    return p,true
}
func sourceParserCollectionEqual(a,b PType,eq func(PType,PType)(bool,bool))(bool,bool){
    aa,known:=sourceParserCollectionProductOf(a);if !known{return false,false}
    bb,known:=sourceParserCollectionProductOf(b);if !known{return false,false}
    if aa.tag!=bb.tag{return false,true}
    if a==b{return true,true}
    same,known:=sourceResolverReservedEqual(aa.owner.keyword,bb.owner.keyword);if !known||!same{return same,known}
    // Actual group equals has its own reference shortcut.
    if aa.owner.group==bb.owner.group{return true,true}
    same,known=sourceResolverReservedEqual(aa.left,bb.left);if !known||!same{return same,known}
    if aa.owner.pair!=nil{
        // Original pair first, comma, second; same pair ref skips all.
        if aa.owner.pair!=bb.owner.pair{
            same,known=eq(aa.first,bb.first);if !known||!same{return same,known}
            same,known=sourceResolverReservedEqual(aa.comma,bb.comma);if !known||!same{return same,known}
            same,known=eq(aa.second,bb.second);if !known||!same{return same,known}
        }
    }else{
        same,known=eq(aa.first,bb.first);if !known||!same{return same,known}
    }
    return sourceResolverReservedEqual(aa.right,bb.right)
}
func sourceParserCollectionHash(t PType,hash func(PType)(uint32,bool))(uint32,bool){
    p,known:=sourceParserCollectionProductOf(t);if !known{return 0,false}
    key,known:=sourceResolverReservedHash(p.owner.keyword);if !known{return 0,false}
    left,known:=sourceResolverReservedHash(p.left);if !known{return 0,false}
    inner,known:=hash(p.first);if !known{return 0,false}
    if p.owner.pair!=nil{
        comma,known:=sourceResolverReservedHash(p.comma);if !known{return 0,false}
        second,known:=hash(p.second);if !known{return 0,false}
        inner,known=scalavalue.ScalaCaseClassValueHash("PPairArgument",inner,comma,second);if !known{return 0,false}
    }
    right,known:=sourceResolverReservedHash(p.right);if !known{return 0,false}
    group,known:=scalavalue.ScalaCaseClassValueHash("PGrouped",left,inner,right);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash(p.tag,key,group)
}
