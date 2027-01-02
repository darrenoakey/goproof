// Source-only candidate: pinned MiscTyping.scala and GhostMiscTyping.scala.
package implementation

import (
    "fmt"
    "math/big"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

type scopedMisc struct {
    parent scopedNodeRelation
    bounds util.TypeBounds
    symb sourcebase.ScopedEval[ast.PType,st.Type]
    underlying sourcebase.ScopedEval[st.Type,st.Type]
    expr sourcebase.ScopedEval[ast.PExpression,st.Type]
    exprOrType sourcebase.ScopedEval[ast.PExpressionOrType,st.Type]
    id sourcebase.ScopedEval[ast.PIdnNode,st.Type]
    resolve func(*sourcebase.AttributeScope,ast.PExpressionOrType) (ap.Pattern,bool)
    wildcard sourcebase.ScopedEval[*ast.PMatchWildcard,st.Type]
    memo ScopedTyping[ast.PMisc]
    expected *sourcebase.ScopedCachedAttribute[ast.PShortCircuitMisc,st.Type]
}

func newScopedMisc(config scopedMisc,wellDef ScopedWellDefinedness[ast.PMisc]) *scopedMisc {
    m := &config
    m.expected = &sourcebase.ScopedCachedAttribute[ast.PShortCircuitMisc,st.Type]{
        Name:"expectedMiscType",Node:nodeReceiver[ast.PShortCircuitMisc],Compute:m.expectedType,
    }
    m.memo = NewScopedTyping("miscType",func(s *sourcebase.AttributeScope,n ast.PMisc) st.Type {
        switch x := n.(type) {
        case ast.PActualMisc: return m.actual(s,x)
        case ast.PGhostMisc: return m.ghost(s,x)
        default:
            util.Violation(fmt.Sprintf("unexpected miscellaneous node %v",n))
            return nil
        }
    },wellDef)
    return m
}

func (m *scopedMisc) MiscTypeIn(s *sourcebase.AttributeScope,n ast.PMisc) st.Type {
    return m.memo.ApplyIn(s,n)
}

func (m *scopedMisc) ExpectedMiscTypeIn(s *sourcebase.AttributeScope,n ast.PShortCircuitMisc) st.Type {
    return m.expected.ApplyIn(s,n)
}

func (m *scopedMisc) ghost(s *sourcebase.AttributeScope,n ast.PGhostMisc) st.Type {
    switch x := n.(type) {
    case *ast.PClosureSpecInstance:
        // Original first exprOrTypeType cast, then paramKeys.isEmpty.
        typ:=rt.As[*st.FunctionT](m.exprOrType(s,x.Func))
        if x.ParamKeys().Len()==0{
            source,known:=typ.ScopedSourceFunctionVector()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"closure spec source FunctionT args"})}
            remaining:=source.ScopedSourceDrop(x.Params.Len())
            return st.ScopedSourceNewFunctionT(remaining,typ.Result())
        }
        p,ok:=m.resolve(s,x.Func)
        target,valid:=p.(ap.ClosureSpecTarget)
        if !ok||!valid{
            util.Violation(fmt.Sprintf("expected a closure spec or closure, but got %v",x.Func))
            return nil
        }
        names:=sourceClosureSpecKeysSet(x.ParamKeys())
        params:=sourceClosureSpecTargetArgs(target.GetSymb().(st.ClosureSpecTarget))
        source,known:=typ.ScopedSourceFunctionVector()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"closure spec source FunctionT args"})}
        pairs:=st.ScopedSourceZipClosureParamTypes(params,source)
        remaining:=pairs.ScopedSourceFilterThenMapTypes(func(param ast.PParameter)bool{
            if name,ok:=scopedNamedParam(param);ok{return !sourceClosureSpecKeyContains(names,name)}
            return true
        })
        return st.ScopedSourceNewFunctionT(remaining,typ.Result())
    case *ast.PBoundVariable: return m.symb(s,x.Typ)
    case *ast.PTrigger: return st.BooleanT
    case *ast.PExplicitGhostParameter: return m.MiscTypeIn(s,x.Actual)
    case *ast.PDottedBase: return m.exprOrType(s,x.RecvWithId)
    case *ast.PFPredBase: return m.id(s,x.Id)
    case *ast.PMatchBindVar: return m.id(s,x.Idn)
    case *ast.PMatchAdt:
        typ := m.symb(s,x.Clause)
        if adt,ok := typ.(*st.AdtClauseT); ok { return adt.DeclaredType() }
        return typ
    case *ast.PMatchValue: return m.expr(s,x.Lit)
    case *ast.PMatchWildcard: return m.wildcard(s,x)
    case *ast.PDomainAxiom,*ast.PDomainFunction,*ast.PAdtClause,
        *ast.PMatchStmtCase,*ast.PMatchExpCase,*ast.PMatchExpDefault,
        *ast.PImplementationProofPredicateAlias,*ast.PBackendAnnotation:
        return st.UnknownType
    default:
        util.Violation(fmt.Sprintf("unmatched ghost miscellaneous node %v",n))
        return nil
    }
}

func (m *scopedMisc) actual(s *sourcebase.AttributeScope,misc ast.PActualMisc) st.Type {
	switch n := misc.(type) {
	case *ast.PRange:
		typ := m.underlying(s,m.expr(s,n.Exp))
		indexed := func(elem st.Type) st.Type {
			return st.NewInternalSingleMulti(st.NewIntT(m.bounds.Int),
				st.ScopedSourceNewInternalTupleT(st.ScopedSourceTypeVector2(st.NewIntT(m.bounds.Int),elem)))
		}
		switch r := typ.(type) {
		case *st.ArrayT:
			return indexed(r.Elem())
		case st.PointerT:
			if array, ok := r.Elem().(*st.ArrayT); ok {
				return indexed(array.Elem())
			}
		case *st.SliceT:
			return indexed(r.Elem())
		case *st.GhostSliceT:
			return indexed(r.Elem())
		case *st.MapT:
			key,elem:=r.Key(),r.Elem()
            return st.NewInternalSingleMulti(key,st.ScopedSourceNewInternalTupleT(st.ScopedSourceTypeVector2(key,elem)))
		case *st.ChannelT:
			if r.Mod() == st.Recv || r.Mod() == st.Bi {
				return r.Elem()
			}
		}
		util.Violation(fmt.Sprintf("unexpected range type %v", typ))
		return nil
	case ast.PParameter:
		return m.symb(s, n.GetType())
	case *ast.PNamedReceiver:
		return m.symb(s, n.Typ)
	case *ast.PUnnamedReceiver:
		return m.symb(s, n.Typ)
	case *ast.PResult:
		if n.Outs.Len() == 1 {
			return m.MiscTypeIn(s, n.Outs.At(0))
		}
        outs:=st.ScopedSourceMapParameterTypes(n.Outs,func(out ast.PParameter)st.Type{return m.MiscTypeIn(s,out)})
        return st.ScopedSourceNewInternalTupleT(outs)
	case *ast.PClosureDecl:
        args:=st.ScopedSourceMapParameterTypes(n.Args,func(arg ast.PParameter)st.Type{return m.MiscTypeIn(s,arg)})
        result:=m.MiscTypeIn(s,n.Result)
        return st.ScopedSourceNewFunctionT(args,result)
	case *ast.PEmbeddedName:
		return m.symb(s, n.Typ)
	case *ast.PEmbeddedPointer:
		return st.NewActualPointerT(m.symb(s, n.Typ))
	case *ast.PLiteralValue:
		return m.ExpectedMiscTypeIn(s, n)
	case *ast.PKeyedElement:
		return m.MiscTypeIn(s, n.Exp)
	case *ast.PExpCompositeVal:
		return m.expr(s, n.Exp)
	case *ast.PLitCompositeVal:
		return m.ExpectedMiscTypeIn(s, n)
	case *ast.PMethodImplementationProof:
		return st.UnknownType
	default:
		util.Violation(fmt.Sprintf("unexpected actual miscellaneous node %v", misc))
		return nil
	}
}

func (m *scopedMisc) expectedType(s *sourcebase.AttributeScope,misc ast.PShortCircuitMisc) st.Type {
	parents := m.parent.Apply(misc)
	if len(parents) == 1 {
		parent := parents[0]
		switch n := misc.(type) {
		case *ast.PLiteralValue:
			switch p := parent.(type) {
			case *ast.PCompositeLit:
				return m.ExpectedCompositeLitTypeIn(s, p)
			case ast.PCompositeVal:
				return m.ExpectedMiscTypeIn(s, p)
			default:
				util.Violation(fmt.Sprintf("found unexpected literal: %v", parent))
				return nil
			}
		case *ast.PKeyedElement:
			if literal, ok := parent.(*ast.PLiteralValue); ok {
				typ := m.underlying(s,m.ExpectedMiscTypeIn(s,literal))
				switch r := typ.(type) {
				case *st.ArrayT:
					return r.Elem()
				case *st.SliceT:
					return r.Elem()
				case *st.GhostSliceT:
					return r.Elem()
				case *st.MapT:
					return r.Elem()
				case *st.StructT:
					fields := r.Fields()
					if n.Key.IsDefined() {
						if key,ok:=n.Key.Get().(*ast.PIdentifierKey);ok {
							for _, field := range fields {
								if field.Name == key.Id.Name {
									return field.Typ
								}
							}
							return st.UnknownType
						}
					}
					// Scala indexWhere(_ eq e): identity, not structural equality.
					for i, elem := range literal.Elems.Values() {
						if elem == n {
							if i < len(fields) {
								return fields[i].Typ
							}
							return st.UnknownType
						}
					}
					return st.UnknownType
				default:
					util.Violation(fmt.Sprintf("found unexpected type: %v", typ))
					return nil
				}
			}
		case ast.PCompositeVal:
			if element, ok := parent.(*ast.PKeyedElement); ok {
				return m.ExpectedMiscTypeIn(s, element)
			}
		}
	}
	util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", misc))
	return nil
}


// The composite literal helper recursively uses the same symbol evaluator.
func (m *scopedMisc) ExpectedCompositeLitTypeIn(s *sourcebase.AttributeScope,n *ast.PCompositeLit) st.Type {
    switch typ := n.Typ.(type) {
    case *ast.PImplicitSizeArrayType:
        return st.NewArrayT(big.NewInt(int64(n.Lit.Elems.Len())),m.symb(s,typ.Elem))
    case ast.PType:
        r := m.symb(s,typ)
        if clause,ok := r.(*st.AdtClauseT); ok { return clause.DeclaredType() }
        return r
    default:
        util.Violation(fmt.Sprintf("unexpected composite literal type %v",n.Typ))
        return st.UnknownType
    }
}
