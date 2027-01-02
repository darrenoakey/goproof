// Source: Ast.scala, Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Exact identifier/label leaf products only; no active Equals/HashCode override.
package frontend

import "gobra-direct/util"

type scalaIdentifierLeaf struct { constructor,name string; hasName bool }

func scalaIdentifierProduct(n PNode) (scalaIdentifierLeaf,bool) {
    named:=func(tag,name string) (scalaIdentifierLeaf,bool) {
        if _,ok:=util.ScalaUTF16StringHash(name); !ok { return scalaIdentifierLeaf{},false }
        return scalaIdentifierLeaf{constructor:tag,name:name,hasName:true},true
    }
    switch x:=n.(type) {
    case *PIdnDef: if x!=nil { return named("PIdnDef",x.Name) }
    case *PIdnUse: if x!=nil { return named("PIdnUse",x.Name) }
    case *PIdnUnk: if x!=nil { return named("PIdnUnk",x.Name) }
    case *PLabelDef: if x!=nil { return named("PLabelDef",x.Name) }
    case *PLabelUse: if x!=nil { return named("PLabelUse",x.Name) }
    case *PWildcard: if x!=nil { return scalaIdentifierLeaf{constructor:"PWildcard"},true }
    }
    return scalaIdentifierLeaf{},false
}

// ScalaIdentifierProductEqual compares exact case-class constructor fields,
// never tree identity, source origin, or the wildcard's derived name.
func ScalaIdentifierProductEqual(a,b PNode) (equal,known bool) {
    l,lok:=scalaIdentifierProduct(a)
    r,rok:=scalaIdentifierProduct(b)
    return lok && rok && l==r,lok && rok
}

func ScalaIdentifierProductHash(n PNode) (uint32,bool) {
    leaf,ok:=scalaIdentifierProduct(n)
    if !ok { return 0,false }
    if !leaf.hasName { return util.ScalaCaseClassValueHash(leaf.constructor) }
    h,ok:=util.ScalaUTF16StringHash(leaf.name)
    if !ok { return 0,false }
    return util.ScalaCaseClassValueHash(leaf.constructor,h)
}
