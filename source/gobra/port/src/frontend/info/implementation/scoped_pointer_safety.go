// Source: property/UnderlyingType.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    "fmt"
    "gobra-direct/frontend/info/implementation/property"
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)
// Original cached Either[PEmbeddedPointer,Option[PType]] cases.
type scopedEmbeddedUnderlying interface{sourceEmbeddedUnderlying()}
type scopedEmbeddedLeft struct{pointer *ast.PEmbeddedPointer}
type scopedEmbeddedRight struct{value ast.SourceAstOption[ast.PType]}
func(*scopedEmbeddedLeft)sourceEmbeddedUnderlying(){}
func(*scopedEmbeddedRight)sourceEmbeddedUnderlying(){}

type scopedPointerSafety struct {
    u *scopedUnderlying
    a *scopedAmbiguity
    underEmbedded *sourcebase.ScopedCachedAttribute[ast.PEmbeddedType,scopedEmbeddedUnderlying]
    derefEmbedded *sourcebase.ScopedCachedAttribute[ast.PEmbeddedType,ast.SourceAstOption[ast.PType]]
    deref *sourcebase.ScopedCachedAttribute[ast.PType,ast.SourceAstOption[ast.PType]]
}
func newScopedPointerSafety(u *scopedUnderlying,a *scopedAmbiguity)*scopedPointerSafety{
    t:=&scopedPointerSafety{u:u,a:a}
    t.underEmbedded=&sourcebase.ScopedCachedAttribute[ast.PEmbeddedType,scopedEmbeddedUnderlying]{
        Name:"underlyingTypePE",Node:nodeReceiver[ast.PEmbeddedType],
        Compute:func(s *sourcebase.AttributeScope,n ast.PEmbeddedType)scopedEmbeddedUnderlying{
            switch x:=n.(type){
            case *ast.PEmbeddedName:return &scopedEmbeddedRight{value:u.UnderlyingSourcePIn(s,x.Typ)}
            case *ast.PEmbeddedPointer:return &scopedEmbeddedLeft{pointer:x}
            }
            util.Violation("unmatched embedded type")
            return nil
        },
    }
    t.derefEmbedded=&sourcebase.ScopedCachedAttribute[ast.PEmbeddedType,ast.SourceAstOption[ast.PType]]{
        Name:"derefTypePE",Node:nodeReceiver[ast.PEmbeddedType],
        Compute:func(s *sourcebase.AttributeScope,n ast.PEmbeddedType)ast.SourceAstOption[ast.PType]{
            switch r:=t.underEmbedded.ApplyIn(s,n).(type){
            case *scopedEmbeddedLeft:return ast.NewSourceAstSome[ast.PType](r.pointer.Typ)
            case *scopedEmbeddedRight:return t.derefUnderlyingIn(s,r.value)
            default:panic(scopedReceiverCollectionUnavailable{stage:"actual embedded underlying Either"})
            }
        },
    }
    t.deref=&sourcebase.ScopedCachedAttribute[ast.PType,ast.SourceAstOption[ast.PType]]{
        Name:"derefTypeP",Node:nodeReceiver[ast.PType],
        Compute:func(s *sourcebase.AttributeScope,n ast.PType)ast.SourceAstOption[ast.PType]{
            return t.derefUnderlyingIn(s,u.UnderlyingSourcePIn(s,n))
        },
    }
    return t
}
func(t *scopedPointerSafety)derefUnderlyingIn(s *sourcebase.AttributeScope,r ast.SourceAstOption[ast.PType])ast.SourceAstOption[ast.PType]{
    if !r.IsEmpty(){
        if n,ok:=r.Get().(*ast.PDeref);ok{return t.a.asSourceTypeIn(s,n.Base)}
    }
    return ast.NewSourceAstNone[ast.PType]()
}
func(t *scopedPointerSafety)NotPointerIn(s *sourcebase.AttributeScope,n ast.PType)bool{
    // Original cached derefTypeP then fresh underlyingTypeP map on
    // exactly the selected Some value or original syntax.
    d:=t.deref.ApplyIn(s,n)
    var relevant ast.SourceAstOption[ast.PType]
    if d.IsEmpty(){relevant=t.u.UnderlyingSourcePIn(s,n)}else{relevant=t.u.UnderlyingSourcePIn(s,d.Get())}
    if relevant.IsEmpty(){return true}
    _,bad:=relevant.Get().(*ast.PDeref)
    return !bad
}
func(t *scopedPointerSafety)NotEmbeddedPointerIn(s *sourcebase.AttributeScope,n ast.PEmbeddedType)bool{
    d:=t.derefEmbedded.ApplyIn(s,n)
    var relevant scopedEmbeddedUnderlying
    if d.IsEmpty(){
        // Existing cached Either, not a reconstructed case object.
        relevant=t.underEmbedded.ApplyIn(s,n)
    }else{
        // Original Right(underlyingTypeP(value)) is fresh.
        relevant=&scopedEmbeddedRight{value:t.u.UnderlyingSourcePIn(s,d.Get())}
    }
    switch r:=relevant.(type){
    case *scopedEmbeddedLeft:return false
    case *scopedEmbeddedRight:
        if r.value.IsEmpty(){return true}
        _,bad:=r.value.Get().(*ast.PDeref)
        return !bad
    default:panic(scopedReceiverCollectionUnavailable{stage:"actual relevant embedded Either"})
    }
}


// Original isNotPointerTypeP / isNotPointerTypePE each uses the
// corresponding cached dereference/underlying queries, then failedProp.
func(t *scopedPointerSafety)sourceNotPointerResultIn(s *sourcebase.AttributeScope,n ast.PType)property.ScopedSourcePropertyResult{
    holds:=t.NotPointerIn(s,n)
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not not a pointer type",n)},!holds)
}
func(t *scopedPointerSafety)sourceNotEmbeddedPointerResultIn(s *sourcebase.AttributeScope,n ast.PEmbeddedType)property.ScopedSourcePropertyResult{
    holds:=t.NotEmbeddedPointerIn(s,n)
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not not a pointer type",n)},!holds)
}
