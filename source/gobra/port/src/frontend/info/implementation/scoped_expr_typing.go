// Pinned expression dispatch and ExprAndType owner, ExprTyping.scala baa53cceb32035d0edf36bad9f132a92a16d8d06.
// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    ap "gobra-direct/ast/frontend/pattern"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedExprEdges struct {
    ghostLocation sourcebase.ScopedEval[ast.PExpression,bool]
    contextual sourcebase.ScopedEval[ast.PExpression,ast.SourceAstOption[st.Type]]
}

type scopedExprTyping struct {
    scopedExprEdges
    a *scopedAmbiguity
    member sourcebase.ScopedEval[st.TypeMember,st.Type]
    abstract func(*sourcebase.AttributeScope,*st.AbstractType,st.ScopedSourceFrontendTypeVector) (*st.FunctionT,bool)
    enclosingGhost sourcebase.ScopedEval[ast.PNode,bool]
    merge func(*sourcebase.AttributeScope,st.Type,st.Type) (st.Type,bool)
    assignable func(*sourcebase.AttributeScope,st.Type,st.Type,bool) bool
    addressable sourcebase.ScopedEval[ast.PExpression,bool]
    mayInit sourcebase.ScopedEval[ast.PNode,bool]
    blank sourcebase.ScopedEval[*ast.PBlankIdentifier,st.Type]
    bounds util.TypeBounds
    // ExprTyping.scala25–28: two eager owner vals; DEFAULT_INTEGER_TYPE aliases INT_TYPE.
    intType, untypedIntConst *st.IntT
    literal sourcebase.ScopedEval[*ast.PCompositeLit,st.Type]
    misc sourcebase.ScopedEval[ast.PMisc,st.Type]
    symb sourcebase.ScopedEval[ast.PType,st.Type]
    underlying sourcebase.ScopedEval[st.Type,st.Type]
    id sourcebase.ScopedEval[ast.PIdnNode,st.Type]
    typ ScopedTyping[ast.PExpression]
    andType ScopedTyping[ast.PExpressionAndType]
}
func newScopedExprTyping(t *scopedExprTyping, wellDef ScopedWellDefinedness[ast.PExpression], andDef ScopedWellDefinedness[ast.PExpressionAndType]) *scopedExprTyping {
    t.intType = st.NewIntT(t.bounds.Int)
    t.untypedIntConst = st.NewIntT(t.bounds.UntypedConst)
    t.typ = NewScopedTyping("exprType",t.inferExprType,wellDef)
    t.andType = NewScopedTyping("exprAndTypeType",t.inferExprAndTypeType,andDef)
    return t
}
func (t *scopedExprTyping) ExprTypeIn(s *sourcebase.AttributeScope,n ast.PExpression) st.Type {
    return t.typ.ApplyIn(s,n)
}
func scopedExtendFunctionType(fn *st.FunctionT,recv st.Type) st.Type {
    // Original FunctionT(base +: functionT.args,functionT.result).
    if fn.ScopedSourceFunctionVectorMarked(){
        args,known:=fn.ScopedSourceFunctionVector()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual function receiver Type Vector"})}
        prefixed:=args.ScopedSourcePrepended(recv)
        return st.ScopedSourceNewFunctionT(prefixed,fn.Result())
    }
    // Previous unmarked native projection remains unqualified.
    return st.NewFunctionT(append([]st.Type{recv},fn.Args()...),fn.Result())
}
func (t *scopedExprTyping) lengthIn(s *sourcebase.AttributeScope,n *ast.PLength) st.Type {
    typ := t.underlying(s,t.ExprTypeIn(s,n.Exp))
    switch x := typ.(type) {
    case *st.ArrayT,*st.SliceT,*st.GhostSliceT,*st.VariadicT,*st.MapT:
        return t.intType
    case *st.ActualPointerT:
        if _,ok := x.Elem().(*st.ArrayT); ok { return t.intType }
    case *st.SequenceT,*st.SetT,*st.MultisetT,*st.MathMapT,*st.AdtT:
        return t.untypedIntConst
    default:
        if typ==st.StringT { return t.intType }
    }
    util.Violation(fmt.Sprintf("unexpected argument %v of type %v passed to len",n.Exp,typ))
    return nil
}

func (t *scopedExprTyping) numericIn(s *sourcebase.AttributeScope,n ast.PNumExpression) st.Type {
    var result st.Type
    switch x := n.(type) {
    case *ast.PIntLit: result = t.untypedIntConst
    case *ast.PFloatLit: result = st.UnboundedFloatT
    case *ast.PLength: result = t.lengthIn(s,x)
    case *ast.PCapacity: result = t.intType
    case *ast.PBitNegation: result=t.a.ExprOrTypeTypeIn(s,x.Operand)
    case ast.PBinaryExp:
        left,right := exprBinaryOperands(x)
        ltype := t.a.ExprOrTypeTypeIn(s,left)
        switch x.(type) {
        case *ast.PShiftLeft,*ast.PShiftRight: result=ltype
        default:
            var ok bool
            result,ok=t.merge(s,ltype,t.a.ExprOrTypeTypeIn(s,right))
            if !ok { result=st.UnknownType }
        }
    default: util.Violation(fmt.Sprintf("unexpected expression %v while type-checking integer expressions.",n))
    }
    if single,ok:=st.Single.Unapply(result); ok { return single }
    if result==st.UnknownType { return result }
    util.Violation(fmt.Sprintf("unexpected type %v",result))
    return nil
}

func (t *scopedExprTyping) inferExprType(s *sourcebase.AttributeScope, n ast.PExpression) st.Type {
	var ty st.Type
	switch expr := n.(type) {
	case ast.PActualExpression:
		ty = t.actualExprType(s, expr)
	case ast.PGhostExpression:
		ty = t.ghostExprTypeIn(s, expr)
	default:
		util.Violation(fmt.Sprintf("unexpected expression %v", n))
	}
	if decl, ok := ty.(*st.DeclaredT); ok {
		if alias, ok := decl.Decl().(*ast.PTypeAlias); ok {
			return decl.Context().(scopedSymbolContext).SymbTypeIn(s,alias.Right)
		}
	}
	return ty
}

func (t *scopedExprTyping) actualExprType(s *sourcebase.AttributeScope, n ast.PActualExpression) st.Type {
	switch expr := n.(type) {
	case *ast.PBoolLit:
		return st.BooleanT
	case *ast.PNilLit:
		return st.NilType
	case *ast.PStringLit:
		return st.StringT
	case *ast.PFloatLit:
		return st.UnboundedFloatT
	case *ast.PCompositeLit:
		return t.literal(s, expr)
	case *ast.PCompositeLitOrPredConstructor:
		return st.UnknownType
	case *ast.PFunctionLit:
        params,result:=expr.Decl.Args,expr.Decl.Result
        args:=st.ScopedSourceMapParameterTypes(params,func(n ast.PParameter)st.Type{return t.misc(s,n)})
        return st.ScopedSourceNewFunctionT(args,t.misc(s,result))
	case *ast.PInvoke:
		callee, typ := t.a.ExprOrTypeIn(s, expr.Base)
		resolved, _ := t.a.ResolveIn(s, expr)
		if typ != nil {
			if p, ok := resolved.(*ap.Conversion); ok {
				return t.symb(s, p.Typ)
			}
		} else if callee != nil {
			switch resolved.(type) {
			case *ap.PredExprInstance:
				return st.AssertionT // an invocation fully applies the predicate arguments
			case *ap.FunctionCall, *ap.PredicateCall, *ap.ClosureCall:
				switch ty := t.ExprTypeIn(s, callee).(type) {
				case *st.FunctionT:
					return ty.Result()
				case *st.AbstractType:
                    args:=st.ScopedSourceMapInvocationTypes(expr.Args,func(n ast.PExpression)st.Type{return t.ExprTypeIn(s,n)})
					if fn, ok := t.abstract(s,ty,args); ok {
						return fn.Result()
					}
                    util.Violation("expected typing function in AbstractType to be defined for "+builtInMemberVectorString(args.ScopedSourceValues()))
				default:
					util.Violation(fmt.Sprintf("expected function type or AbstractType but got %v", ty))
				}
			}
		}
		util.Violation(fmt.Sprintf("expected conversion, function call, predicate call, or predicate expression instance, but got %v", resolved))
	case *ast.PIndexedExp:
		return t.indexedIn(s, expr)
	case *ast.PSliceExp:
		return t.sliceIn(s, expr)
	case *ast.PTypeAssertion:
		return sourceExprCommaOK(t.symb(s,expr.Typ))
	case *ast.PReceive:
		ty := t.ExprTypeIn(s, expr.Operand)
		if ch, ok := ty.(*st.ChannelT); ok && (ch.Mod() == st.Bi || ch.Mod() == st.Recv) {
			return sourceExprCommaOK(ch.Elem())
		}
		util.Violation(fmt.Sprintf("expected receive-permitting channel but got %v", ty))
	case *ast.PReference:
		if scopedEffAddressable(s,expr.Operand,t.addressable) {
			if t.ghostLocation(s, expr.Operand) {
				return st.NewGhostPointerT(t.ExprTypeIn(s, expr.Operand))
			}
			return st.NewActualPointerT(t.ExprTypeIn(s, expr.Operand))
		}
		util.Violation(fmt.Sprintf("unexpected expression %v", n))
	case *ast.PAnd:
		mayInit := t.mayInit(s, expr)
		l, r := t.ExprTypeIn(s, expr.Left), t.ExprTypeIn(s, expr.Right)
		if t.assignable(s,l,st.BooleanT,mayInit) && t.assignable(s,r,st.BooleanT,mayInit) {
			return st.BooleanT
		}
		return st.AssertionT
	case *ast.PNegation, *ast.PEquals, *ast.PUnequals, *ast.POr, *ast.PLess, *ast.PAtMost, *ast.PGreater, *ast.PAtLeast:
		return st.BooleanT
	case *ast.PLength:
		return t.lengthIn(s, expr)
	case *ast.PCapacity:
		return t.intType
	case ast.PNumExpression:
		ty := t.numericIn(s,expr)
		if i,ok := ty.(*st.IntT); ok && util.EqualIntegerKinds(i.Kind(),t.bounds.UntypedConst) {
			if inferred := t.nonInterfaceContextIn(s, expr); !inferred.IsEmpty() {
				return inferred.Get()
			}
		}
		return ty
	case *ast.PUnfolding:
		return t.ExprTypeIn(s, expr.Op)
	case *ast.PAsserting:
		return t.ExprTypeIn(s, expr.Op)
	case ast.PExpressionAndType:
		return t.andType.ApplyIn(s, expr)
	case *ast.PBlankIdentifier:
		return t.blank(s, expr)
	case *ast.PNew:
		if t.enclosingGhost(s, expr) {
			return st.NewGhostPointerT(t.symb(s, expr.Typ))
		}
		return st.NewActualPointerT(t.symb(s, expr.Typ))
	case *ast.PMake:
		return t.symb(s, expr.Typ)
	case *ast.PPredConstructor:
		return t.predConstructorIn(s, expr)
	case *ast.PUnpackSlice:
		ty := t.underlying(s, t.ExprTypeIn(s, expr.Elem))
		if slice, ok := ty.(*st.SliceT); ok {
			return st.NewVariadicT(slice.Elem())
		}
		util.Violation(fmt.Sprintf("expression %v cannot be unpacked", ty))
	case *ast.PIota:
		return t.untypedIntConst
	default:
		util.Violation(fmt.Sprintf("unexpected expression %v", n))
	}
	return st.UnknownType
}

func (t *scopedExprTyping) inferExprAndTypeType(s *sourcebase.AttributeScope, node ast.PExpressionAndType) st.Type {
	switch n := node.(type) {
	case *ast.PNamedOperand:
		if e, _ := t.a.ExprOrTypeIn(s, n); e != nil {
			return t.id(s, e.(*ast.PNamedOperand).Id)
		}
		return st.SortT
	case *ast.PDeref:
		p, _ := t.a.ResolveIn(s, n)
		switch v := p.(type) {
		case *ap.Deref:
			ty := t.ExprTypeIn(s, v.Base)
			if x, ok := st.Single.Unapply(ty); ok {
				if pointer, ok := x.(st.PointerT); ok {
					return pointer.Elem()
				}
			}
			util.Violation(fmt.Sprintf("expected pointer but got %v", ty))
		case *ap.PointerType:
			return st.SortT
		default:
			util.Violation("Deref should always resolve to either the deref or pointer type pattern")
		}
	case *ast.PDot:
		p, _ := t.a.ResolveIn(s, n)
		switch v := p.(type) {
		case *ap.FieldSelection:
			return t.member(s, v.Symb)
		case *ap.ReceivedMethod:
			return t.member(s, v.Symb)
		case *ap.ReceivedPredicate:
			return t.member(s, v.Symb)
		case *ap.MethodExpr:
			return t.exprExtendedMemberType(s, v.Symb, v.Typ, "method")
		case *ap.PredicateExpr:
			return t.exprExtendedMemberType(s, v.Symb, v.Typ, "predicate")
		case *ap.Constant:
			c := v.Symb.(*st.SingleConstant) // the Scala non-SingleConstant branch is ???
			return c.Context().(interface{ IdTypeIn(*sourcebase.AttributeScope,ast.PIdnNode) st.Type }).IdTypeIn(s,c.IdDef)
		case *ap.GlobalVariable:
			g := v.Symb
			ctx := g.Context().(scopedIdContext)
			if g.IsSingleModeDecl {
				if g.TypOpt.IsDefined() {
					return ctx.SymbTypeIn(s,g.TypOpt.Get())
				}
				return ctx.ExprTypeIn(s,idRequiredExpression(g.ExpOpt))
			}
			var ty st.Type
			if g.ExpOpt.IsDefined() {
				ty = ctx.ExprTypeIn(s,idRequiredExpression(g.ExpOpt))
				if tuple, ok := ty.(*st.InternalTupleT); ok {
					return tuple.Ts()[g.Idx]
				}
			}
			util.Violation(fmt.Sprintf("Expected a tuple, but got %s instead", exprOption(ty, g.ExpOpt.IsDefined())))
		case *ap.Function:
			return scopedSourceIdFunctionType(s,v.Symb.Context().(scopedIdContext),v.Symb.Decl.Args,v.Symb.Result)
		case *ap.ClosureSpec:
			return scopedSourceIdFunctionType(s,v.Symb.Context().(scopedIdContext),v.Symb.Decl.Args,v.Symb.Result)
		case *ap.NamedType, *ap.BuiltInType:
			return st.SortT
		case *ap.Predicate:
			ctx := v.Symb.Context().(scopedIdContext)
			return st.ScopedSourceNewFunctionT(scopedSourceIdArgs(s,ctx,v.Symb.Decl.Args),st.AssertionT)
		case *ap.DomainFunction:
			return scopedSourceIdFunctionType(s,v.Symb.Context().(scopedIdContext),v.Symb.Decl.Args,v.Symb.Result)
		case *ap.AdtClause:
			ctx := v.Symb.Context().(scopedDeclarationContext)
			return ctx.AdtClauseSymbTypeIn(s,v.Symb.Decl)
		case *ap.AdtField:
			switch field := v.Symb.(type) {
			case *st.AdtDestructor:
				return field.Context().(scopedSymbolContext).SymbTypeIn(s,field.Decl.Typ)
			case *st.AdtDiscriminator:
				return st.BooleanT
			default:
				util.Violation(fmt.Sprintf("unexpected ADT field %v", field))
			}
		case *ap.BuiltInReceivedMethod:
			return t.exprBuiltInMemberType(s, v.Symb, func() st.Type { return t.ExprTypeIn(s, v.Recv) }, false, "method")
		case *ap.BuiltInReceivedPredicate:
			return t.exprBuiltInMemberType(s, v.Symb, func() st.Type { return t.ExprTypeIn(s, v.Recv) }, false, "mpredicate")
		case *ap.BuiltInMethodExpr:
			return t.exprBuiltInMemberType(s, v.Symb, func() st.Type { return t.symb(s, v.Typ) }, true, "method")
		case *ap.BuiltInPredicateExpr:
			return t.exprBuiltInMemberType(s, v.Symb, func() st.Type { return t.symb(s, v.Typ) }, true, "mpredicate")
		default:
			util.Violation(fmt.Sprintf("expected field selection, method or predicate with a receiver, method expression, or predicate expression pattern, but got %v", p))
		}
	default:
		util.Violation(fmt.Sprintf("unexpected expression and type %v", n))
	}
	return st.UnknownType
}

func (t *scopedExprTyping) exprExtendedMemberType(s *sourcebase.AttributeScope, symbol st.TypeMember, recv ast.PType, kind string) st.Type {
	ty := t.member(s, symbol)
	if fn, ok := ty.(*st.FunctionT); ok {
		return scopedExtendFunctionType(fn, t.symb(s, recv))
	}
	util.Violation(fmt.Sprintf("a %s should be typed to a function type, but got %v", kind, ty))
	return st.UnknownType
}

func (t *scopedExprTyping) exprBuiltInMemberType(s *sourcebase.AttributeScope, symbol st.TypeMember, recv func() st.Type, extend bool, kind string) st.Type {
	ty := t.member(s, symbol)
	if abstract, ok := ty.(*st.AbstractType); ok {
		r := recv()
		fn, ok := scopedSourceAbstractApplyReceiverIn(s,abstract,r)
		if !ok {
			util.Violation(fmt.Sprintf("expected AbstractType to be defined for %v", r))
		}
		if extend {
			return scopedExtendFunctionType(fn, r)
		}
		return fn
	}
	util.Violation(fmt.Sprintf("a built-in %s should be typed to a AbstractType, but got %v", kind, ty))
	return st.UnknownType
}

