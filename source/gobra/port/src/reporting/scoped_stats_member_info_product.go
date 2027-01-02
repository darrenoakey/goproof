// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned Gobra StatsCollector.scala:30–41,132–143 and Scala2.13.18
// Enumeration.scala:91,126,162–188,234–259, SyntheticMethods.scala.
// Actual closed enum ids and GobraMemberInfo first-list product law.
// These helpers are dormant; no native TrieMap or dependency Set replaced.
package reporting

import (
    "unicode/utf8"
    "gobra-direct/util"
)

// Source Enumeration() starts at id 0 and each actual Val advances
// nextId by one. Value.hashCode == id.##; equals checks the same outer
// Enumeration singleton then id. Never hash the displayed Go string.
func sourceGobraNodeTypeID(t GobraNodeType)(uint32,bool){
    switch t{
    case GobraMethodDeclaration:return 0,true
    case GobraFunctionDeclaration:return 1,true
    case GobraMethodSignature:return 2,true
    case GobraFunctionPredicateDeclaration:return 3,true
    case GobraMethodPredicateDeclaration:return 4,true
    case GobraMethodImplementationProof:return 5,true
    case GobraMethodPredicateSignature:return 6,true
    case GobraPredicateConstructor:return 7,true
    case GobraPackage:return 8,true
    case GobraProgram:return 9,true
    default:return 0,false
    }
}
func sourceViperNodeTypeID(t ViperNodeType)(uint32,bool){
    switch t{
    case ViperFunction:return 0,true
    case ViperPredicate:return 1,true
    case ViperMethod:return 2,true
    case ViperDomain:return 3,true
    default:return 0,false
    }
}
func sourceStatsBooleanHash(b bool)uint32{
    if b{return 1231}
    return 1237
}

// Source generated case-class equality compares primitive fields first,
// in declaration order, then reference fields in declaration order.
// Native values have no separate source occurrence marker; this is the
// structural law only for actual constructed enum/String/Boolean fields.
func sourceGobraMemberInfoEqual(a,b GobraMemberInfo)(bool,bool){
    if a.HasSpecification!=b.HasSpecification||a.IsTrusted!=b.IsTrusted||
        a.IsAbstractAndNotImported!=b.IsAbstractAndNotImported||
        a.IsImported!=b.IsImported||a.IsBuiltIn!=b.IsBuiltIn{return false,true}
    for _,pair:=range [4][2]string{{a.PkgID,b.PkgID},{a.Pkg,b.Pkg},{a.MemberName,b.MemberName},{a.Args,b.Args}}{
        if !utf8.ValidString(pair[0])||!utf8.ValidString(pair[1]){return false,false}
        if pair[0]!=pair[1]{return false,true}
    }
    x,xKnown:=sourceGobraNodeTypeID(a.NodeType)
    y,yKnown:=sourceGobraNodeTypeID(b.NodeType)
    return xKnown&&yKnown&&x==y,xKnown&&yKnown
}

// Source generated case-class hash retains all TEN first-list fields in
// their original order. Derived id does not enter either product law.
func sourceGobraMemberInfoHash(a GobraMemberInfo)(uint32,bool){
    hashes:=make([]uint32,0,10)
    for _,s:=range [4]string{a.PkgID,a.Pkg,a.MemberName,a.Args}{
        h,known:=util.ScalaUTF16StringHash(s)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    tag,known:=sourceGobraNodeTypeID(a.NodeType)
    if !known{return 0,false}
    hashes=append(hashes,tag,sourceStatsBooleanHash(a.HasSpecification),sourceStatsBooleanHash(a.IsTrusted),
        sourceStatsBooleanHash(a.IsAbstractAndNotImported),sourceStatsBooleanHash(a.IsImported),sourceStatsBooleanHash(a.IsBuiltIn))
    return util.ScalaCaseClassValueHash("GobraMemberInfo",hashes...)
}
