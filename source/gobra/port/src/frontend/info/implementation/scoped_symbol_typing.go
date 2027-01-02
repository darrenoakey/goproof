// Source-only candidate: TypeTyping.scala and IdTyping.scala at the pinned Gobra revision.
package implementation

import (
    "fmt"
    "math/big"

    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// Only these scoped methods are required of a dependent symbol context.
// The ordinary public SymbType entry will allocate a scope, but this
// interface never exposes that wrapper to a nested query.
type scopedDeclarationContext interface {
    DeclaredSymbTypeIn(*sourcebase.AttributeScope,ast.PTypeDecl) *st.DeclaredT
    AdtClauseSymbTypeIn(*sourcebase.AttributeScope,*ast.PAdtClause) *st.AdtClauseT
}

type scopedTypeTypingEdges struct {
    bounds util.TypeBounds
    constantInt func(*sourcebase.AttributeScope,ast.PExpression) (*big.Int,bool)
    structType func(*sourcebase.AttributeScope,*ast.PStructType,bool) *st.StructT
    iface sourcebase.ScopedEval[*ast.PInterfaceType,*st.InterfaceT]
    misc sourcebase.ScopedEval[ast.PMisc,st.Type]
    resolve func(*sourcebase.AttributeScope,ast.PExpressionOrType) (ap.Pattern,bool)
    ghost sourcebase.ScopedEval[ast.PGhostType,st.Type]
    entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
}

type scopedTypeTyping struct {
    edges scopedTypeTypingEdges
    symb ScopedTyping[ast.PType]
    id ScopedTyping[ast.PIdnNode]
}

func newScopedTypeTyping(e scopedTypeTypingEdges, typeWellDef ScopedWellDefinedness[ast.PType],
    idWellDef ScopedWellDefinedness[ast.PIdnNode],
) *scopedTypeTyping {
    out := &scopedTypeTyping{edges:e}
    out.id = NewScopedTyping("idSymType",out.idType,idWellDef)
    out.symb = NewScopedTyping("typeSymbType",func(s *sourcebase.AttributeScope,typ ast.PType) st.Type {
        var inferred st.Type
        switch n := typ.(type) {
        case ast.PActualType: inferred = out.actual(s,n)
        case ast.PGhostType: inferred = e.ghost(s,n)
        default: util.Violation(fmt.Sprintf("unmatched type %v",typ))
        }
        if d,ok := inferred.(*st.DeclaredT); ok {
            if alias,ok := d.Decl().(*ast.PTypeAlias); ok {
                return d.Context().(scopedSymbolContext).SymbTypeIn(s,alias.Right)
            }
        }
        return inferred
    },typeWellDef)
    return out
}

func (t *scopedTypeTyping) SymbTypeIn(s *sourcebase.AttributeScope,n ast.PType) st.Type {
    return t.symb.ApplyIn(s,n)
}

// SymbType is a separate outer entry only; neither this owner nor a dependent
// scoped context uses it from a callback.
func (t *scopedTypeTyping) SymbType(n ast.PType) st.Type {
    return t.SymbTypeIn(sourcebase.NewAttributeScope(),n)
}

func (t *scopedTypeTyping) IdSymTypeIn(s *sourcebase.AttributeScope,n ast.PIdnNode) st.Type {
    return t.id.ApplyIn(s,n)
}

func (t *scopedTypeTyping) idType(s *sourcebase.AttributeScope,n ast.PIdnNode) st.Type {
    switch e := t.edges.entity(s,n).(type) {
    case *st.NamedType:
        return e.Context().(scopedDeclarationContext).DeclaredSymbTypeIn(s,e.Decl)
    case *st.TypeAlias:
        return e.Context().(scopedSymbolContext).SymbTypeIn(s,e.Decl.Right)
    case *st.Import:
        return st.NewImportT(e.Decl,ast.DefaultPrettyPrinter)
    case *st.AdtClause:
        return e.Context().(scopedDeclarationContext).AdtClauseSymbTypeIn(s,e.Decl)
    case *st.BuiltInType:
        return e.Tag().(st.BuiltInTypeTag).Typ()
    default:
        util.Violation("expected type, but got "+n.String())
        return nil
    }
}

func (t *scopedTypeTyping) actual(s *sourcebase.AttributeScope, typ ast.PActualType) st.Type {
	switch n := typ.(type) {
	case *ast.PBoolType:
		return st.BooleanT
	case *ast.PIntType:
		return st.NewIntT(t.edges.bounds.Int)
	case *ast.PInt8Type:
		return st.NewIntT(t.edges.bounds.Int8)
	case *ast.PInt16Type:
		return st.NewIntT(t.edges.bounds.Int16)
	case *ast.PInt32Type:
		return st.NewIntT(t.edges.bounds.Int32)
	case *ast.PInt64Type:
		return st.NewIntT(t.edges.bounds.Int64)
	case *ast.PRune:
		return st.NewIntT(t.edges.bounds.Rune)
	case *ast.PUIntType:
		return st.NewIntT(t.edges.bounds.UInt)
	case *ast.PUInt8Type:
		return st.NewIntT(t.edges.bounds.UInt8)
	case *ast.PUInt16Type:
		return st.NewIntT(t.edges.bounds.UInt16)
	case *ast.PUInt32Type:
		return st.NewIntT(t.edges.bounds.UInt32)
	case *ast.PUInt64Type:
		return st.NewIntT(t.edges.bounds.UInt64)
	case *ast.PByte:
		return st.NewIntT(t.edges.bounds.Byte)
	case *ast.PUIntPtr:
		return st.NewIntT(t.edges.bounds.UIntPtr)
	case *ast.PFloat32:
		return st.Float32T
	case *ast.PFloat64:
		return st.Float64T
	case *ast.PStringType:
		return st.StringT
	case *ast.PArrayType:
		length, ok := t.edges.constantInt(s, n.Len)
		util.ViolationCondition(ok, func() string { return fmt.Sprintf("expected constant expression, but got %v", n.Len) })
		return st.NewArrayT(length, t.SymbTypeIn(s, n.Elem))
	case *ast.PSliceType:
		return st.NewSliceT(t.SymbTypeIn(s, n.Elem))
	case *ast.PVariadicType:
		return st.NewVariadicT(t.SymbTypeIn(s, n.Elem))
	case *ast.PMapType:
		return st.NewMapT(t.SymbTypeIn(s, n.Key), t.SymbTypeIn(s, n.Elem))
	case *ast.PBiChannelType:
		return st.NewChannelT(t.SymbTypeIn(s, n.Elem), st.Bi)
	case *ast.PSendChannelType:
		return st.NewChannelT(t.SymbTypeIn(s, n.Elem), st.Send)
	case *ast.PRecvChannelType:
		return st.NewChannelT(t.SymbTypeIn(s, n.Elem), st.Recv)
	case *ast.PStructType:
		return t.edges.structType(s, n, false)
	case *ast.PMethodReceiveName:
		return t.SymbTypeIn(s, n.Typ)
	case *ast.PMethodReceiveActualPointer:
		return st.NewActualPointerT(t.SymbTypeIn(s, n.Typ))
	case *ast.PFunctionType:
        params,result:=n.Args,n.Result
        args:=st.ScopedSourceMapParameterTypes(params,func(arg ast.PParameter)st.Type{return t.edges.misc(s,arg)})
        return st.ScopedSourceNewFunctionT(args,t.edges.misc(s,result))
	case *ast.PInterfaceType:
		return t.edges.iface(s, n)
	case *ast.PNamedOperand:
		return t.IdSymTypeIn(s, n.Id)
	case *ast.PDeref:
		// Ghost pointers have separate syntax, so *T always denotes an actual pointer.
		if resolved, ok := t.edges.resolve(s, n); ok {
			if p, ok := resolved.(*ap.PointerType); ok {
				return st.NewActualPointerT(t.SymbTypeIn(s, p.Base))
			}
		}
		util.Violation(fmt.Sprintf("expected type, but got %v", n))
	case *ast.PDot:
		resolved, ok := t.edges.resolve(s, n)
		if ok {
			switch p := resolved.(type) {
			case *ap.NamedType:
				return p.Symb.Context().(scopedDeclarationContext).DeclaredSymbTypeIn(s, p.Symb.TypeDecl())
			case *ap.AdtClause:
				// An ADT clause has a name but is not a named type.
				return p.Symb.Context().(scopedDeclarationContext).AdtClauseSymbTypeIn(s, p.Symb.Decl)
			}
		}
		pattern := "None"
		if ok {
			pattern = fmt.Sprintf("Some(%v)", resolved)
		}
		util.Violation(fmt.Sprintf("expected type, but got %v with resolved pattern %s", n, pattern))
	default:
		util.Violation(fmt.Sprintf("unmatched actual type %v", typ))
	}
	return nil // Violation does not return.
}

