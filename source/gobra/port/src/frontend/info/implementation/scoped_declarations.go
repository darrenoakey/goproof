// Source-only candidate: pinned TypeInfoImpl, TypeTyping, GhostTypeTyping and Implements.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedDeclarations struct {
    context *TypeInfoImpl
    demand *scopedImplementationDemands
    parent scopedNodeRelation
    symb sourcebase.ScopedEval[ast.PType,st.Type]
    misc sourcebase.ScopedEval[ast.PMisc,st.Type]
    resolve func(*sourcebase.AttributeScope,ast.PExpressionOrType) (ap.Pattern,bool)
    declared *sourcebase.ScopedCachedAttribute[ast.PTypeDecl,*st.DeclaredT]
    adt *sourcebase.ScopedCachedAttribute[*ast.PAdtType,*st.AdtT]
    adtClause *sourcebase.ScopedCachedAttribute[*ast.PAdtClause,*st.AdtClauseT]
    iface *sourcebase.ScopedCachedAttribute[*ast.PInterfaceType,*st.InterfaceT]
    structType *sourcebase.ScopedParamAttribute[bool,*ast.PStructType,*st.StructT,bool]
}

func newScopedDeclarations(t *TypeInfoImpl,parent scopedNodeRelation,
    symb sourcebase.ScopedEval[ast.PType,st.Type],
    misc sourcebase.ScopedEval[ast.PMisc,st.Type],
    resolve func(*sourcebase.AttributeScope,ast.PExpressionOrType) (ap.Pattern,bool),
    demand *scopedImplementationDemands,
) *scopedDeclarations {
    d := &scopedDeclarations{context:t,parent:parent,symb:symb,misc:misc,resolve:resolve,demand:demand}
    d.declared = &sourcebase.ScopedCachedAttribute[ast.PTypeDecl,*st.DeclaredT]{
        Name:"declaredSymbTypeAttr",Node:nodeReceiver[ast.PTypeDecl],
        Compute:func(_ *sourcebase.AttributeScope,n ast.PTypeDecl) *st.DeclaredT { return st.NewDeclaredT(n,t) },
    }
    d.adt = &sourcebase.ScopedCachedAttribute[*ast.PAdtType,*st.AdtT]{
        Name:"adtSymbType",Node:nodeReceiver[*ast.PAdtType],Compute:d.adtType,
    }
    d.adtClause = &sourcebase.ScopedCachedAttribute[*ast.PAdtClause,*st.AdtClauseT]{
        Name:"adtClauseSymbTypeAttr",Node:nodeReceiver[*ast.PAdtClause],Compute:d.adtClauseType,
    }
    d.iface = &sourcebase.ScopedCachedAttribute[*ast.PInterfaceType,*st.InterfaceT]{
        Name:"interfaceSymbTypeAttr",Node:nodeReceiver[*ast.PInterfaceType],
        Compute:func(s *sourcebase.AttributeScope,n *ast.PInterfaceType) *st.InterfaceT {
            result := st.NewInterfaceT(n,t)
            d.addEmbeddedImplements(s,result)
            return result
        },
    }
    d.structType = &sourcebase.ScopedParamAttribute[bool,*ast.PStructType,*st.StructT,bool]{
        Name:"structSymbTypeAttr",Node:nodeReceiver[*ast.PStructType],
        Normalize:func(b bool) bool { return b }, Compute:d.structConstructor,
    }
    return d
}

func (d *scopedDeclarations) parentOf(n ast.PNode) ast.PNode {
    p := d.parent.Apply(n)
    if len(p)==1 { return p[0] }
    return nil
}

func (d *scopedDeclarations) DeclaredSymbTypeIn(s *sourcebase.AttributeScope,n ast.PTypeDecl) *st.DeclaredT {
    return d.declared.ApplyIn(s,n)
}

func (d *scopedDeclarations) AdtClauseSymbTypeIn(s *sourcebase.AttributeScope,n *ast.PAdtClause) *st.AdtClauseT {
    return d.adtClause.ApplyIn(s,n)
}

func (d *scopedDeclarations) InterfaceSymbTypeIn(s *sourcebase.AttributeScope,n *ast.PInterfaceType) *st.InterfaceT {
    return d.iface.ApplyIn(s,n)
}

func (d *scopedDeclarations) StructSymbTypeIn(s *sourcebase.AttributeScope,n *ast.PStructType,isGhost bool) *st.StructT {
    return d.structType.ApplyIn(s,isGhost,n)
}

func (d *scopedDeclarations) adtType(s *sourcebase.AttributeScope,n *ast.PAdtType) *st.AdtT {
    decl,ok := d.parentOf(n).(*ast.PTypeDef)
    if !ok { util.Violation(fmt.Sprintf("%v is not within a type declaration",n)); return nil }
    clauses:=st.ScopedSourceMapAdtClauses(n.Clauses,func(clause *ast.PAdtClause)*st.AdtClauseT{
        return d.AdtClauseSymbTypeIn(s,clause)
    })
    return st.NewScopedSourceAdtT(clauses,decl,d.context)
}

func (d *scopedDeclarations) adtClauseType(s *sourcebase.AttributeScope,n *ast.PAdtClause) *st.AdtClauseT {
    adt,ok := d.parentOf(n).(*ast.PAdtType)
    if !ok { util.Violation(fmt.Sprintf("%v is not within a type declaration",n)); return nil }
    decl,ok := d.parentOf(adt).(*ast.PTypeDef)
    if !ok { util.Violation(fmt.Sprintf("%v is not within a type declaration",n)); return nil }
    fields:=st.ScopedSourceMapAdtClauseFields(n,func(typ ast.PType)st.Type{return d.symb(s,typ)})
    return st.NewScopedSourceAdtClauseT(n.Id.Name,fields,n,decl,d.context)
}

func (d *scopedDeclarations) structConstructor(s *sourcebase.AttributeScope,isGhost bool,n *ast.PStructType) *st.StructT {
    // Actual TypeTyping.scala219–232: each field group has its own
    // immutable ListMap fold, embedded is its singleton factory, and
    // the outer fold performs strict ListMap concat after each group.
    // Do not flatten all entries into a native string hash map.
    clauses:=st.NewScopedSourceEmptyStructClauseListMap()
    for _,clause:=range n.Clauses.Values(){
        var memberGhost bool
        if ghost,ok:=clause.(*ast.PExplicitGhostStructClause);ok{
            memberGhost=true
            clause=ghost.Actual
        }
        var group st.StructClauseListMap
        switch c:=clause.(type){
        case *ast.PFieldDecls:
            group=st.NewScopedSourceEmptyStructClauseListMap()
            for _,f:=range c.Fields.Values(){
                entry:=st.StructClauseEntry{Name:f.Id.Name,Clause:st.NewStructFieldT(d.symb(s,f.Typ),memberGhost)}
                group=group.ScopedSourceUpdated(entry)
            }
        case *ast.PEmbeddedDecl:
            group=st.NewScopedSourceSingleStructClauseListMap(st.StructClauseEntry{Name:c.Id.Name,Clause:st.NewStructEmbeddedT(d.misc(s,c.Typ),memberGhost)})
        default:
            util.Violation(fmt.Sprintf("unmatched struct clause %v",clause))
            return nil
        }
        clauses=clauses.ScopedSourceConcat(group)
    }
    return st.NewStructT(clauses,isGhost,n,d.context)
}

func (d *scopedDeclarations) addEmbeddedImplements(s *sourcebase.AttributeScope,itf *st.InterfaceT) {
    for _,x := range itf.Decl().Embedded.Values() {
        p,ok := d.resolve(s,x.Typ)
        if !ok { continue }
        named,ok := p.(*ap.NamedType)
        if !ok { continue }
        e,ok := named.Symb.(*st.NamedType)
        if !ok { continue }
        rhs,ok := e.Decl.Right.(*ast.PInterfaceType)
        if !ok { continue }
        parent,ok := e.Context().(scopedSymbolContext).SymbTypeIn(s,rhs).(*st.InterfaceT)
        if !ok { continue }
        d.demand.GuaranteeIn(s,itf,parent)
    }
}

func (d *scopedDeclarations) GhostTypeIn(s *sourcebase.AttributeScope,n ast.PGhostType) st.Type {
    switch t := n.(type) {
    case *ast.PPermissionType: return st.PermissionT
    case *ast.PIntegerGhostType: return st.NewIntT(util.UnboundedInteger)
    case *ast.PSequenceType: return st.NewSequenceT(d.symb(s,t.Elem))
    case *ast.PSetType: return st.NewSetT(d.symb(s,t.Elem))
    case *ast.PMultisetType: return st.NewMultisetT(d.symb(s,t.Elem))
    case *ast.PMathematicalMapType: return st.NewMathMapT(d.symb(s,t.Keys),d.symb(s,t.Values))
    case *ast.POptionType: return st.NewOptionT(d.symb(s,t.Elem))
    case *ast.PGhostPointerType: return st.NewGhostPointerT(d.symb(s,t.Elem))
    case *ast.PExplicitGhostStructType: return d.StructSymbTypeIn(s,t.Actual,true)
    case *ast.PGhostSliceType: return st.NewGhostSliceT(d.symb(s,t.Elem))
    case *ast.PMethodReceiveGhostPointer: return st.NewGhostPointerT(d.symb(s,t.Typ))
    case *ast.PDomainType: return st.NewDomainT(t,d.context)
    case *ast.PAdtType: return d.adt.ApplyIn(s,t)
    case *ast.PPredType:
        args:=st.ScopedSourceMapPredArgumentTypes(t.Args,func(arg ast.PType)st.Type{return d.symb(s,arg)})
        return st.ScopedSourceNewPredT(args)
    default:
        util.Violation(fmt.Sprintf("unmatched ghost type %v",n))
        return nil
    }
}

func (d *scopedDeclarations) adtTypeIn(s *sourcebase.AttributeScope,n *ast.PAdtType) *st.AdtT {
    return d.adt.ApplyIn(s,n)
}
