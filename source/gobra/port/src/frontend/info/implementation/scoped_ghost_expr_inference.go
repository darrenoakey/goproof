// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// GhostExprTyping.scala:444-559, ExprTyping.scala:858-860,928-943.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

func(t *scopedExprTyping)nonInterfaceContextIn(s *sourcebase.AttributeScope,n ast.PExpression)ast.SourceAstOption[st.Type]{
    ctx:=t.contextual(s,n)
    // Original getTypeFromCtxt.map(defaultTypeIfInterface), then
    // distinct Some pattern and second Single/Unknown Some result.
    var mapped ast.SourceAstOption[st.Type]
    if ctx.IsEmpty(){mapped=sourceContextNone()}else{
        value:=ctx.Get()
        if _,interfaceType:=value.(*st.InterfaceT);interfaceType{value=t.intType}
        mapped=sourceContextSome(value)
    }
    if mapped.IsEmpty(){return sourceContextNone()}
    value:=mapped.Get()
    if single,ok:=st.Single.Unapply(value);ok{return sourceContextSome(single)}
    if value==st.UnknownType{return sourceContextSome(st.UnknownType)}
    util.Violation(fmt.Sprintf("unexpected case reached %v",value))
    return sourceContextNone()
}

func (t *scopedExprTyping) ghostExprTypeIn(s *sourcebase.AttributeScope,n ast.PGhostExpression) st.Type {
    typ:=func(e ast.PExpression) st.Type { return t.ExprTypeIn(s,e) }
    merge:=func(l,r st.Type,message string) st.Type {
        if result,ok:=t.merge(s,l,r); ok { return result }
        util.Violation(message)
        return nil
    }
    switch x:=n.(type) {
    case *ast.POld: return typ(x.Operand)
    case *ast.PLabeledOld: return typ(x.Operand)
    case *ast.PBefore: return typ(x.Operand)
    case *ast.PConditional:
        return merge(typ(x.Thn),typ(x.Els),"no common supertype found")
    case *ast.PForall: return typ(x.Body)
    case *ast.PExists: return typ(x.Body)
    case *ast.PImplication: return typ(x.Right)
    case *ast.PLet: return typ(x.Op)
    case *ast.PAccess,*ast.PPredicateAccess,*ast.PMagicWand: return st.AssertionT
    case *ast.PClosureImplements,*ast.PIsComparable,*ast.PLow,*ast.PLowContext,*ast.PGhostEquals,*ast.PGhostUnequals:
        return st.BooleanT
    case *ast.PTypeOf,*ast.PTypeExpr: return st.SortT
    case *ast.PRel: return typ(x.Exp)
    case *ast.POptionNone: return st.NewOptionT(t.symb(s,x.T))
    case *ast.POptionSome:
        u:=typ(x.Exp)
        if single,ok:=st.Single.Unapply(u); ok { return st.NewOptionT(single) }
        util.Violation(fmt.Sprintf("expected a single type, but got %v",u))
    case *ast.POptionGet:
        u:=typ(x.Exp)
        if op,ok:=u.(*st.OptionT); ok { return op.Elem() }
        util.Violation(fmt.Sprintf("expected an option type, but got %v",u))
    case *ast.PMatchExp:
        if x.Clauses.Len()==0 { util.Violation(fmt.Sprintf("expected that match exp always has a clause, but found none: %v.",x)) }
        types:=scopedSourceMatchClauseTypes(x.Clauses,typ)
        if result,ok:=scopedMergeAllIn(s,types,t.merge); ok { return result }
        // Actual typeMergeAll(...).get on None, not a LogicException.
        panic(rt.NewNoSuchElementException("None.get"))
    case *ast.PMultiplicity: return st.NewIntT(t.bounds.UntypedConst)
    case *ast.PElem,*ast.PSubset: return st.BooleanT
    case *ast.PGhostCollectionUpdate: return typ(x.Col)
    case *ast.PRangeSequence: return st.NewSequenceT(st.NewIntT(t.bounds.UntypedConst))
    case *ast.PSequenceAppend:
        l,r:=typ(x.Left),typ(x.Right)
        if result,ok:=t.merge(s,l,r); ok { return result }
        util.Violation(fmt.Sprintf("types %v and %v cannot be merged.",l,r))
    case *ast.PSequenceConversion:
        u:=typ(x.Exp)
        switch c:=u.(type) {
        case *st.SequenceT: return c
        case *st.ArrayT: return st.NewSequenceT(c.Elem())
        case *st.SliceT: return st.NewSequenceT(c.Elem())
        case *st.GhostSliceT: return st.NewSequenceT(c.Elem())
        case *st.VariadicT: return st.NewSequenceT(c.Elem())
        case *st.OptionT: return st.NewSequenceT(c.Elem())
        }
        util.Violation(fmt.Sprintf("expected an array, slice, sequence or option type, but got %v",u))
    case *ast.PUnion: return typ(x.Left)
    case *ast.PIntersection: return typ(x.Left)
    case *ast.PSetMinus: return typ(x.Left)
    case *ast.PSetConversion:
        u:=t.underlying(s,typ(x.Exp))
        switch c:=u.(type) {
        case st.GhostCollectionType: return st.NewSetT(c.Elem())
        case *st.OptionT: return st.NewSetT(c.Elem())
        }
        util.Violation(fmt.Sprintf("expected a sequence, set, multiset or option type, but got %v",u))
    case *ast.PMultisetConversion:
        u:=t.underlying(s,typ(x.Exp))
        switch c:=u.(type) {
        case st.GhostCollectionType: return st.NewMultisetT(c.Elem())
        case *st.OptionT: return st.NewMultisetT(c.Elem())
        }
        util.Violation(fmt.Sprintf("expected a sequence, set, multiset or option type, but got %v",u))
    case *ast.PMapKeys: return t.ghostMapProjectionIn(s,x.Exp,true)
    case *ast.PMapValues: return t.ghostMapProjectionIn(s,x.Exp,false)
    case *ast.PMathMapConversion:
        u:=t.underlying(s,typ(x.Exp))
        if c,ok:=u.(*st.MapT); ok { return st.NewMathMapT(c.Key(),c.Elem()) }
        util.Violation(fmt.Sprintf("expected a map but got %v",u))
    case *ast.PFullPerm,*ast.PImplicitFullPerm,*ast.PWildcardPerm,*ast.PNoPerm:
        return st.PermissionT
    default:
        util.Violation(fmt.Sprintf("unexpected ghost expression %v",n))
    }
    return nil
}

func (t *scopedExprTyping) ghostMapProjectionIn(s *sourcebase.AttributeScope,expr ast.PExpression,keys bool) st.Type {
    u:=t.underlying(s,t.ExprTypeIn(s,expr))
    if single,ok:=st.Single.Unapply(u); ok {
        key,elem,ok:=exprMapParts(single)
        if ok {
            if keys { return st.NewSetT(key) }
            return st.NewSetT(elem)
        }
    }
    util.Violation(fmt.Sprintf("expected a map, but got %v",u))
    return nil
}
