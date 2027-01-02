// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// ExprTyping.scala:230-236; Assignability.scala:170-278,299-352.
package implementation

import (
    "fmt"
    "math/big"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

func (t *scopedExprSafety) compositeLiteralIn(s *sourcebase.AttributeScope,n *ast.PCompositeLit) []sourcebase.Message {
    o:=t.owner
    mayInit:=o.mayInit.MayInitIn(s,n)
    var typ st.Type
    switch x:=n.Typ.(type) {
    case *ast.PImplicitSizeArrayType:
        typ=st.NewArrayT(big.NewInt(int64(n.Lit.Elems.Len())),o.SymbTypeIn(s,x.Elem))
    case ast.PType:
        typ=o.SymbTypeIn(s,x)
    default:
        util.Violation(fmt.Sprintf("unexpected literal type %v",n.Typ))
    }
    return sourceAssignmentPropertyMessages(n,t.sourceLiteralAssignableIn(s,n.Lit,typ,mayInit)).values()
}

func (t *scopedExprSafety) compositeValueAssignableIn(s *sourcebase.AttributeScope,n ast.PCompositeVal,typ st.Type,mayInit bool) property.PropertyResult {
    switch x:=n.(type) {
    case *ast.PExpCompositeVal:
        return t.owner.assignability.ResultIn(s,t.owner.ExprTypeIn(s,x.Exp),typ,mayInit)
    case *ast.PLitCompositeVal:
        return t.literalAssignableIn(s,x.Lit,typ,mayInit)
    }
    util.Violation(fmt.Sprintf("unexpected composite value %v",n))
    return property.ErrorProp(nil)
}

func (t *scopedExprSafety) keyAssignableIn(s *sourcebase.AttributeScope,n ast.PCompositeKey,typ st.Type,mayInit bool) property.PropertyResult {
    switch x:=n.(type) {
    case *ast.PIdentifierKey:
        return t.owner.assignability.ResultIn(s,t.owner.IdTypeIn(s,x.Id),typ,mayInit)
    case ast.PCompositeVal:
        return t.compositeValueAssignableIn(s,x,typ,mayInit)
    }
    util.Violation(fmt.Sprintf("unexpected composite key %v",n))
    return property.ErrorProp(nil)
}

func (t *scopedExprSafety) literalAssignableIn(s *sourcebase.AttributeScope,n *ast.PLiteralValue,typ st.Type,mayInit bool) property.PropertyResult {
    single,ok:=st.Single.Unapply(typ)
    if !ok { return property.FailedProp(func() string { return fmt.Sprintf("cannot assign literal %v to %v",n,typ) },true) }
    elems:=n.Elems.Values()
    values:=func(ty st.Type) property.PropertyResult {
        r:=property.SuccessProp()
        for _,e:=range elems { r=r.And(t.compositeValueAssignableIn(s,e.Exp,ty,mayInit)) }
        return r
    }
    switch x:=t.owner.underlying.UnderlyingTypeIn(s,single).(type) {
    case *st.StructT:
        if len(elems)==0 { return property.SuccessProp() }
        if anyKeyed(elems) {
            // Only keyed lookup needs a map: fields override embedded names.
            fields:=map[string]st.Type{}
            for _,k:=range x.Embedded() { fields[k.Name]=k.Typ }
            for _,k:=range x.Fields() { fields[k.Name]=k.Typ }
            return t.namedLiteralIn(s,elems,fields,"struct",mayInit)
        }
        if len(elems)!=len(x.Embedded())+len(x.Fields()) { return property.FailedProp(func() string { return "number of arguments does not match structure" },true) }
        r:=property.SuccessProp()
        for i,f:=range x.FieldsAndEmbedded() { r=r.And(t.compositeValueAssignableIn(s,elems[i].Exp,f.Typ,mayInit)) }
        return r
    case *st.AdtClauseT:
        if len(elems)==0 { return property.SuccessProp() }
        if anyKeyed(elems) { return t.namedLiteralIn(s,elems,x.TypeMap(),"adt",mayInit) }
        fields:=x.Fields()
        if len(elems)!=len(fields) { return property.FailedProp(func() string { return "number of arguments does not match adt constructor" },true) }
        r:=property.SuccessProp()
        for i,f:=range fields { r=r.And(t.compositeValueAssignableIn(s,elems[i].Exp,f.Type,mayInit)) }
        return r
    case *st.ArrayT:
        return t.indexedLiteralIn(s,elems,x.Length()).And(values(x.Elem()))
    case *st.SliceT:
        return t.indexedLiteralIn(s,elems,nil).And(values(x.Elem()))
    case *st.GhostSliceT:
        return t.indexedLiteralIn(s,elems,nil).And(values(x.Elem()))
    case *st.SequenceT:
        return t.indexedLiteralIn(s,elems,nil).And(values(x.Elem()))
    case *st.SetT:
        return property.FailedProp(func() string { return "no elements in the literal must be keyed" },anyKeyed(elems)).And(values(x.Elem()))
    case *st.MultisetT:
        return property.FailedProp(func() string { return "no elements in the literal must be keyed" },anyKeyed(elems)).And(values(x.Elem()))
    case *st.MapT:
        return t.mapKeysAssignableIn(s,elems,x.Key(),mayInit).And(values(x.Elem())).And(t.differentConstantKeysIn(s,elems,x.Key()))
    case *st.MathMapT:
        return t.mapKeysAssignableIn(s,elems,x.Key(),mayInit).And(values(x.Elem())).And(t.differentConstantKeysIn(s,elems,x.Key()))
    default:
        return property.FailedProp(func() string { return fmt.Sprintf("cannot assign literal to %v",x) },true)
    }
}

func (t *scopedExprSafety) namedLiteralIn(s *sourcebase.AttributeScope,elems []*ast.PKeyedElement,fields map[string]st.Type,kind string,mayInit bool) property.PropertyResult {
    r:=property.FailedProp(func() string { return "for "+kind+" literals either all or none elements must be keyed" },!allKeyed(elems))
    for _,e:=range elems {
        if !e.Key.IsDefined() { continue }
        if id,ok:=e.Key.Get().(*ast.PIdentifierKey); ok {
            if typ,ok:=fields[id.Id.Name]; ok {
                r=r.And(t.compositeValueAssignableIn(s,e.Exp,typ,mayInit))
                continue
            }
        }
        r=r.And(property.FailedProp(func() string { return fmt.Sprintf("got %v but expected field name",e.Key.Get()) },true))
    }
    return r
}

func (t *scopedExprSafety) mapKeysAssignableIn(s *sourcebase.AttributeScope,elems []*ast.PKeyedElement,key st.Type,mayInit bool) property.PropertyResult {
    r:=property.FailedProp(func() string { return "all elements in the literal must be keyed" },!allKeyed(elems))
    for _,e:=range elems {
        if e.Key.IsDefined() { r=r.And(t.keyAssignableIn(s,e.Key.Get(),key,mayInit)) }
    }
    return r
}

func (t *scopedExprSafety) indexedLiteralIn(s *sourcebase.AttributeScope,elems []*ast.PKeyedElement,limit *big.Int) property.PropertyResult {
    notConstant:=false
    // Source flatMap(_.key) completes the key vector before exists.
    keys:=make([]ast.PCompositeKey,0,len(elems))
    for _,e:=range elems { if e.Key.IsDefined() { keys=append(keys,e.Key.Get()) } }
    for _,key:=range keys {
        if _,ok:=t.owner.constantIndexKeyIn(s,key); !ok { notConstant=true; break }
    }
    r:=property.FailedProp(func() string { return "expected integers as keys in the literal" },notConstant)
    seen:=map[string]bool{}
    disjoint:=true
    for _,v:=range t.owner.KeyElementIndicesIn(s,elems) {
        k:=v.String()
        if seen[k] { disjoint=false }
        seen[k]=true
    }
    r=r.And(property.FailedProp(func() string { return "found overlapping keys" },!disjoint))
    negative:=false
    for _,v:=range t.owner.KeyElementIndicesIn(s,elems) { if v.Sign()<0 { negative=true; break } }
    r=r.And(property.FailedProp(func() string { return "found negative keys" },negative))
    if limit!=nil {
        outside:=false
        for _,v:=range t.owner.KeyElementIndicesIn(s,elems) { if limit.Cmp(v)<=0 { outside=true; break } }
        r=r.And(property.FailedProp(func() string { return "found out-of-bound keys" },outside))
    }
    return r
}

func (t *scopedExprSafety) differentConstantKeysIn(s *sourcebase.AttributeScope,elems []*ast.PKeyedElement,key st.Type) property.PropertyResult {
    o:=t.owner
    u:=o.underlying.UnderlyingTypeIn(s,key)
    seen:=map[any]bool{}
    duplicate:=false
    for _,e:=range elems {
        if !e.Key.IsDefined() { continue }
        k,ok:=e.Key.Get().(*ast.PExpCompositeVal)
        if !ok { continue }
        var normalized any
        switch {
        case u==st.BooleanT:
            if v,ok:=o.BoolConstantEvaluationIn(s,k.Exp); ok { normalized=v }
        case u==st.StringT:
            if v,ok:=t.stringIn(s,k.Exp); ok { normalized=string(v.Bytes()) }
        default:
            if _,integer:=u.(*st.IntT); integer {
                if v,ok:=o.IntConstantEvaluationIn(s,k.Exp); ok { normalized=v.String() }
            }
        }
        if normalized!=nil {
            if seen[normalized] { duplicate=true }
            seen[normalized]=true
        }
    }
    return property.FailedProp(func() string { return "key appears twice in map literal" },duplicate)
}
