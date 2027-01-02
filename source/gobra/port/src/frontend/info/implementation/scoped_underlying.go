// Source-only candidate: UnderlyingType.scala at Gobra's pinned revision.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

// The context which computes a declaration RHS receives the original scope.
type scopedSymbolContext interface {
    SymbTypeIn(*sourcebase.AttributeScope, ast.PType) st.Type
}
type scopedUnderlyingContext interface {
    UnderlyingTypeWithCtxPIn(*sourcebase.AttributeScope, ast.PType) scopedUnderlyingResult
}
type scopedUnderlyingPair struct{typ ast.PType;context scopedUnderlyingContext}
type scopedUnderlyingResult struct {
    source ast.SourceAstOption[*scopedUnderlyingPair]
    typ ast.PType
    context scopedUnderlyingContext
    present bool
}

type scopedUnderlying struct {
    typ *sourcebase.ScopedCachedAttribute[st.Type,st.Type]
    deref *sourcebase.ScopedCachedAttribute[st.Type,ast.SourceAstOption[st.Type]]
    ptyp *sourcebase.ScopedCachedAttribute[ast.PType,ast.SourceAstOption[*scopedUnderlyingPair]]
}

func typeDeclRHS(decl ast.PTypeDecl) ast.PType {
    switch d := decl.(type) {
    case *ast.PTypeDef: return d.Right
    case *ast.PTypeAlias: return d.Right
    default: panic("underlying type: unmatched type declaration")
    }
}

func newScopedUnderlying(owner *TypeInfoImpl,
    entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity],
) *scopedUnderlying {
    out := &scopedUnderlying{}
    node := func(t st.Type) *sourcebase.AttributeNode { return t.AttributeNode() }
    out.typ = &sourcebase.ScopedCachedAttribute[st.Type,st.Type]{
        Name:"underlyingType",Node:node,
        Compute:func(s *sourcebase.AttributeScope,t st.Type) st.Type {
            if single,ok := st.Single.Unapply(t); ok {
                if d,ok := single.(*st.DeclaredT); ok {
                    c := d.Context().(scopedSymbolContext)
                    return out.typ.ApplyIn(s,c.SymbTypeIn(s,typeDeclRHS(d.Decl())))
                }
            }
            return t
        },
    }
    out.deref = &sourcebase.ScopedCachedAttribute[st.Type,ast.SourceAstOption[st.Type]]{
        Name:"derefType",Node:node,
        Compute:func(s *sourcebase.AttributeScope,t st.Type) ast.SourceAstOption[st.Type] {
            if single,ok := st.Single.Unapply(t); ok {
                switch typ := single.(type) {
                case *st.DeclaredT:
                    c := typ.Context().(scopedSymbolContext)
                    return out.deref.ApplyIn(s,c.SymbTypeIn(s,typeDeclRHS(typ.Decl())))
                case st.PointerT:
                    return ast.NewSourceAstSome[st.Type](typ.Elem())
                }
            }
            return ast.NewSourceAstNone[st.Type]()
        },
    }
    out.ptyp = &sourcebase.ScopedCachedAttribute[ast.PType,ast.SourceAstOption[*scopedUnderlyingPair]]{
        Name:"underlyingTypeWithCtxP",Node:nodeReceiver[ast.PType],
        Compute:func(s *sourcebase.AttributeScope,n ast.PType) ast.SourceAstOption[*scopedUnderlyingPair] {
            some := func(typ ast.PType) ast.SourceAstOption[*scopedUnderlyingPair] {
                return ast.NewSourceAstSome(&scopedUnderlyingPair{typ:typ,context:owner})
            }
            recurse := func(c st.ExternalTypeInfo,rhs ast.PType) ast.SourceAstOption[*scopedUnderlyingPair] {
                if uc,ok := c.(scopedUnderlyingContext); ok {
                    r:=uc.UnderlyingTypeWithCtxPIn(s,rhs)
                    return r.source
                }
                if _,old := c.(underlyingTypeCtx); old {
                    panic("unmigrated dependent underlying-type context")
                }
                return ast.NewSourceAstNone[*scopedUnderlyingPair]()
            }
            fromID := func(id ast.PIdnNode,allowBuiltin bool) ast.SourceAstOption[*scopedUnderlyingPair] {
                switch e := entity(s,id).(type) {
                case *st.NamedType:
                    return recurse(e.Context(),typeDeclRHS(e.TypeDecl()))
                case *st.TypeAlias:
                    return recurse(e.Context(),typeDeclRHS(e.TypeDecl()))
                case *st.BuiltInType:
                    if allowBuiltin {
                        tag,ok := e.Tag().(st.BuiltInTypeTag)
                        if ok {
                            if builtin := tag.Node(); builtin!=nil { return some(builtin) }
                        }
                    }
                case *st.AdtClause:
                    return some(e.TypeDecl.Right)
                }
                return ast.NewSourceAstNone[*scopedUnderlyingPair]()
            }
            switch typ := n.(type) {
            case *ast.PNamedOperand: return fromID(typ.Id,true)
            case *ast.PDot: return fromID(typ.Id,false)
            default: return some(n)
            }
        },
    }
    return out
}

func (u *scopedUnderlying) UnderlyingTypeIn(s *sourcebase.AttributeScope,t st.Type) st.Type {
    return u.typ.ApplyIn(s,t)
}
// The source derefType attr caches the actual Option object. The
// native bool projection is an existing boundary, not another cache.
func (u *scopedUnderlying) DerefSourceTypeIn(s *sourcebase.AttributeScope,t st.Type)ast.SourceAstOption[st.Type]{
    return u.deref.ApplyIn(s,t)
}
func (u *scopedUnderlying) DerefTypeIn(s *sourcebase.AttributeScope,t st.Type) (st.Type,bool) {
    r:=u.DerefSourceTypeIn(s,t)
    if r.IsEmpty(){return nil,false}
    return r.Get(),true
}
func (u *scopedUnderlying) UnderlyingTypeWithCtxPIn(s *sourcebase.AttributeScope,t ast.PType) scopedUnderlyingResult {
    option:=u.ptyp.ApplyIn(s,t)
    if option.IsEmpty(){return scopedUnderlyingResult{source:option}}
    pair:=option.Get()
    if pair==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual underlying PType/context Tuple2"})}
    return scopedUnderlyingResult{source:option,typ:pair.typ,context:pair.context,present:true}
}

// Original underlyingTypeP is NOT cached: it maps the exact cached
// Option[(PType,UnderlyingType)] and creates a fresh Some only on demand.
func(u *scopedUnderlying)UnderlyingSourcePIn(s *sourcebase.AttributeScope,t ast.PType)ast.SourceAstOption[ast.PType]{
    option:=u.ptyp.ApplyIn(s,t)
    if option.IsEmpty(){return ast.NewSourceAstNone[ast.PType]()}
    pair:=option.Get()
    if pair==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual underlying PType/context Tuple2"})}
    return ast.NewSourceAstSome[ast.PType](pair.typ)
}
