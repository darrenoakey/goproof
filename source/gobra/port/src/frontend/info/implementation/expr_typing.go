// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ExprTyping.scala
// Revision: baa53cceb32035d0edf36bad9f132a92a16d8d06
// Git blob: 584ed037900057163a6ac79add67573eee244ce9
// Source SHA256: 169d5922e51b2124437ed07c4652e9294a9a259f3327f7d0261ddcb585b84d47
//
// PROVISIONAL: GhostTyping must supply IsGhostLocation for reference typing.
// ExprTyping also relies on the shared ghost checkers, resolution and constant
// evaluation for the cases explicitly delegated to those traits in Scala.
package implementation

import (
	"fmt"
	"math/big"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// exprTypingAttrs is the ExprTyping trait's lazy state on TypeInfoImpl. BaseTyping
// owns wellDefExpr and wellDefExprAndType and delegates their initialization here.
type exprTypingAttrs struct {
	isExpr          WellDefinedness[ast.PExpressionOrType]
	wellDefAndExpr  WellDefinedness[ast.PExpression]
	exprAndTypeType Typing[ast.PExpressionAndType]
	exprType        Typing[ast.PExpression]
}

// INT_TYPE is the configured machine integer type.
func (t *TypeInfoImpl) INT_TYPE() st.Type { return st.NewIntT(t.config.TypeBounds().Int) }

// DEFAULT_INTEGER_TYPE is the default for integer constants that must be typed.
func (t *TypeInfoImpl) DEFAULT_INTEGER_TYPE() st.Type { return t.INT_TYPE() }

// UNTYPED_INT_CONST is shared with TypeIdentity's UntypedIntConst. Integer case
// class equality is kind equality there, not pointer equality.
// exprMaxShift is Scala's MAX_SHIFT for constant left shifts on untyped operands.
const exprMaxShift = 512

func (t *TypeInfoImpl) isUntypedIntConstExpr(expr ast.PExpression) bool {
	if !t.isUntypedIntConst(t.ExprType(expr)) {
		return false
	}
	_, ok := t.IntConstantEval(expr)
	return ok
}

func (t *TypeInfoImpl) exprAndTypeWellDefinedness() WellDefinedness[ast.PExpressionAndType] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.baseTyping.wellDefExprAndType.memo == nil {
		t.baseTyping.wellDefExprAndType = CreateWellDef(t, "wellDefExprAndType", t.wellDefExprAndType)
	}
	return t.baseTyping.wellDefExprAndType
}

func (t *TypeInfoImpl) wellDefExprAndType(node ast.PExpressionAndType) []sourcebase.Message {
	switch n := node.(type) {
	case *ast.PNamedOperand:
		p, _ := t.Resolve(n)
		switch p.(type) {
		case *ap.Closure:
			parent := t.tree.Parent().Apply(n)[0]
			if _, spec := parent.(*ast.PClosureSpecInstance); spec {
				return nil
			}
			lit, inLit := t.TryEnclosingFunctionLit().Apply(n)()
			return sourcebase.ErrorMessage(n, fmt.Sprintf("expected valid operand, got closure declaration name %v", n),
				!inLit || !lit.Id.IsDefined() || lit.Id.Get().Name != n.Id.Name)
		case *ap.ClosureSpec:
			return t.closureSpecOnlyUsedInSpecInstance(n)
		}
		return nil // no more checks to avoid cycles
	case *ast.PDeref:
		p, _ := t.Resolve(n)
		switch v := p.(type) {
		case *ap.Deref:
			ty := t.ExprType(v.Base)
			if x, ok := st.Single.Unapply(ty); ok {
				if _, pointer := x.(st.PointerT); pointer {
					return nil
				}
			}
			return sourcebase.ErrorMessage(n, fmt.Sprintf("expected pointer type but got %v", ty), true)
		case *ap.PointerType:
			return nil
		default:
			util.Violation("Deref should always resolve to either the deref or pointer type pattern")
		}
	case *ast.PDot:
		p, _ := t.Resolve(n)
		switch v := p.(type) {
		case *ap.FieldSelection, *ap.ReceivedMethod, *ap.ReceivedPredicate, *ap.MethodExpr, *ap.PredicateExpr:
			return nil
		// Imported members were already checked in the other package's context.
		case *ap.Constant, *ap.GlobalVariable, *ap.Function, *ap.NamedType, *ap.BuiltInType,
			*ap.Predicate, *ap.DomainFunction, *ap.AdtClause, *ap.AdtField:
			return nil
		case *ap.Closure:
			util.Violation("the name of a function literal should not be accessible from a different package")
		case *ap.ClosureSpec:
			return t.closureSpecOnlyUsedInSpecInstance(n)
		case *ap.BuiltInReceivedMethod:
			return t.builtInDotMessages(n, v.Symb, func() st.Type { return t.ExprType(v.Recv) }, "method")
		case *ap.BuiltInReceivedPredicate:
			return t.builtInDotMessages(n, v.Symb, func() st.Type { return t.ExprType(v.Recv) }, "mpredicate")
		case *ap.BuiltInMethodExpr:
			return t.builtInDotMessages(n, v.Symb, func() st.Type { return t.SymbType(v.Typ) }, "method")
		case *ap.BuiltInPredicateExpr:
			return t.builtInDotMessages(n, v.Symb, func() st.Type { return t.SymbType(v.Typ) }, "mpredicate")
		default:
			return sourcebase.ErrorMessage(n, fmt.Sprintf("expected field selection, method or predicate with a receiver, method expression, predicate expression, adt constructor or discriminator or destructor, an imported member or a built-in member, but got %v", n), true)
		}
	default:
		util.Violation(fmt.Sprintf("unexpected expression and type %v", n))
	}
	return nil
}

func (t *TypeInfoImpl) builtInDotMessages(n *ast.PDot, symbol st.TypeMember, recv func() st.Type, kind string) []sourcebase.Message {
	ty := t.MemberType(symbol)
	if abstract, ok := ty.(*st.AbstractType); ok {
		return abstract.Messages()(n, []st.Type{recv()})
	}
	return sourcebase.ErrorMessage(n, fmt.Sprintf("expected an AbstractType for built-in %s but got %v", kind, ty), true)
}

func (t *TypeInfoImpl) exprAndTypeType(n ast.PExpressionAndType) st.Type {
	wd := t.WellDefExprAndType()
	t.lazyMu.Lock()
	if t.exprTyping.exprAndTypeType.memo == nil {
		t.exprTyping.exprAndTypeType = CreateTyping("exprAndTypeType", t.inferExprAndTypeType, wd)
	}
	attr := t.exprTyping.exprAndTypeType
	t.lazyMu.Unlock()
	return attr.Apply(n)
}

func (t *TypeInfoImpl) inferExprAndTypeType(node ast.PExpressionAndType) st.Type {
	switch n := node.(type) {
	case *ast.PNamedOperand:
		if e, _ := t.ExprOrType(n); e != nil {
			return t.IdType(e.(*ast.PNamedOperand).Id)
		}
		return st.SortT
	case *ast.PDeref:
		p, _ := t.Resolve(n)
		switch v := p.(type) {
		case *ap.Deref:
			ty := t.ExprType(v.Base)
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
		p, _ := t.Resolve(n)
		switch v := p.(type) {
		case *ap.FieldSelection:
			return t.MemberType(v.Symb)
		case *ap.ReceivedMethod:
			return t.MemberType(v.Symb)
		case *ap.ReceivedPredicate:
			return t.MemberType(v.Symb)
		case *ap.MethodExpr:
			return t.exprExtendedMemberType(v.Symb, v.Typ, "method")
		case *ap.PredicateExpr:
			return t.exprExtendedMemberType(v.Symb, v.Typ, "predicate")
		case *ap.Constant:
			c := v.Symb.(*st.SingleConstant) // the Scala non-SingleConstant branch is ???
			return c.Context().(interface{ TypOfId(ast.PIdnNode) st.Type }).TypOfId(c.IdDef)
		case *ap.GlobalVariable:
			g := v.Symb
			ctx := g.Context().(interface {
				SymbType(ast.PType) st.Type
				TypOfExpr(ast.PExpression) st.Type
			})
			if g.IsSingleModeDecl {
				if g.TypOpt.IsDefined() {
					return ctx.SymbType(g.TypOpt.Get())
				}
				return ctx.TypOfExpr(g.ExpOpt.Get())
			}
			var ty st.Type
			if g.ExpOpt.IsDefined() {
				ty = ctx.TypOfExpr(g.ExpOpt.Get())
				if tuple, ok := ty.(*st.InternalTupleT); ok {
					return tuple.Ts()[g.Idx]
				}
			}
			util.Violation(fmt.Sprintf("Expected a tuple, but got %s instead", exprOption(ty, g.ExpOpt.IsDefined())))
		case *ap.Function:
			return exprImportedFunctionType(v.Symb)
		case *ap.ClosureSpec:
			return exprImportedFunctionType(v.Symb)
		case *ap.NamedType, *ap.BuiltInType:
			return st.SortT
		case *ap.Predicate:
			ctx := v.Symb.Context().(miscMemberContext)
			return st.NewFunctionT(exprParamTypes(v.Symb.Args(), ctx.TypOfMisc), st.AssertionT)
		case *ap.DomainFunction:
			return exprImportedFunctionType(v.Symb)
		case *ap.AdtClause:
			ctx := v.Symb.Context().(interface{ AdtClauseSymbType(*ast.PAdtClause) *st.AdtClauseT })
			return ctx.AdtClauseSymbType(v.Symb.Decl)
		case *ap.AdtField:
			switch field := v.Symb.(type) {
			case *st.AdtDestructor:
				return field.Context().(interface{ SymbType(ast.PType) st.Type }).SymbType(field.Decl.Typ)
			case *st.AdtDiscriminator:
				return st.BooleanT
			default:
				util.Violation(fmt.Sprintf("unexpected ADT field %v", field))
			}
		case *ap.BuiltInReceivedMethod:
			return t.exprBuiltInMemberType(v.Symb, func() st.Type { return t.ExprType(v.Recv) }, false, "method")
		case *ap.BuiltInReceivedPredicate:
			return t.exprBuiltInMemberType(v.Symb, func() st.Type { return t.ExprType(v.Recv) }, false, "mpredicate")
		case *ap.BuiltInMethodExpr:
			return t.exprBuiltInMemberType(v.Symb, func() st.Type { return t.TypeSymbType(v.Typ) }, true, "method")
		case *ap.BuiltInPredicateExpr:
			return t.exprBuiltInMemberType(v.Symb, func() st.Type { return t.TypeSymbType(v.Typ) }, true, "mpredicate")
		default:
			util.Violation(fmt.Sprintf("expected field selection, method or predicate with a receiver, method expression, or predicate expression pattern, but got %v", p))
		}
	default:
		util.Violation(fmt.Sprintf("unexpected expression and type %v", n))
	}
	return st.UnknownType
}

func (t *TypeInfoImpl) exprExtendedMemberType(symbol st.TypeMember, recv ast.PType, kind string) st.Type {
	ty := t.MemberType(symbol)
	if fn, ok := ty.(*st.FunctionT); ok {
		return t.ExtendFunctionType(fn, t.TypeSymbType(recv))
	}
	util.Violation(fmt.Sprintf("a %s should be typed to a function type, but got %v", kind, ty))
	return st.UnknownType
}

func (t *TypeInfoImpl) exprBuiltInMemberType(symbol st.TypeMember, recv func() st.Type, extend bool, kind string) st.Type {
	ty := t.MemberType(symbol)
	if abstract, ok := ty.(*st.AbstractType); ok {
		r := recv()
		args := []st.Type{r}
		fn, ok := abstract.Typing().Lift()(args)
		if !ok {
			util.Violation(fmt.Sprintf("expected AbstractType to be defined for %v", r))
		}
		if extend {
			return t.ExtendFunctionType(fn, r)
		}
		return fn
	}
	util.Violation(fmt.Sprintf("a built-in %s should be typed to a AbstractType, but got %v", kind, ty))
	return st.UnknownType
}

func exprParamTypes(params []ast.PParameter, typ func(ast.PMisc) st.Type) []st.Type {
	args := make([]st.Type, len(params))
	for i, p := range params {
		args[i] = typ(p)
	}
	return args
}

func exprImportedFunctionType(symbol interface{ st.WithArguments; st.WithResult }) st.Type {
	ctx := symbol.Context().(miscMemberContext)
	return st.NewFunctionT(exprParamTypes(symbol.Args(), ctx.TypOfMisc), ctx.TypOfMisc(symbol.Result()))
}

// ExprOrTypeType types expression nodes and yields SortT for type-only nodes.
func (t *TypeInfoImpl) ExprOrTypeType(n ast.PExpressionOrType) st.Type {
	switch x := n.(type) {
	case ast.PExpression:
		return t.ExprType(x)
	case ast.PType:
		return st.SortT
	default:
		util.Violation(fmt.Sprintf("expected an expression or type, got %v", n))
		return st.UnknownType
	}
}

// exprOrTypeType is the spelling used by the ghost typing mixins.
func (t *TypeInfoImpl) exprOrTypeType(n ast.PExpressionOrType) st.Type {
	return t.ExprOrTypeType(n)
}

// IsExpr rejects types; an assertion is still an expression.
func (t *TypeInfoImpl) IsExpr(n ast.PExpressionOrType) ValidityMessages {
	t.lazyMu.Lock()
	if t.exprTyping.isExpr.memo == nil {
		t.exprTyping.isExpr = CreateWellDef(t, "isExpr", func(n ast.PExpressionOrType) []sourcebase.Message {
			e, _ := t.ExprOrType(n)
			return sourcebase.ErrorMessage(n, fmt.Sprintf("expected expression, but got %v", n), e == nil)
		})
	}
	attr := t.exprTyping.isExpr
	t.lazyMu.Unlock()
	return attr.Apply(n)
}

// IsExprOut returns the diagnostics of IsExpr.
func (t *TypeInfoImpl) IsExprOut(n ast.PExpressionOrType) []sourcebase.Message { return t.IsExpr(n).Out() }

func (t *TypeInfoImpl) isExprOut(n ast.PExpressionOrType) []sourcebase.Message { return t.IsExprOut(n) }

// WellDefAndExpr checks both well-definedness and expression status.
func (t *TypeInfoImpl) WellDefAndExpr() WellDefinedness[ast.PExpression] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.exprTyping.wellDefAndExpr.memo == nil {
		t.exprTyping.wellDefAndExpr = CreateWellDef(t, "wellDefAndExpr", func(n ast.PExpression) []sourcebase.Message {
			return exprMessages(t.WellDefExpr().Out(n), t.IsExprOut(n))
		})
	}
	return t.exprTyping.wellDefAndExpr
}

func (t *TypeInfoImpl) exprWellDefinedness() WellDefinedness[ast.PExpression] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.baseTyping.wellDefExpr.memo == nil {
		t.baseTyping.wellDefExpr = CreateWellDef(t, "wellDefExpr", t.wellDefExpr)
	}
	return t.baseTyping.wellDefExpr
}

func (t *TypeInfoImpl) wellDefExpr(node ast.PExpression) []sourcebase.Message {
	switch n := node.(type) {
	case ast.PActualExpression:
		return t.wellDefActualExpr(n)
	case ast.PGhostExpression:
		return t.wellDefGhostExpr(n)
	default:
		util.Violation(fmt.Sprintf("unexpected expression %v", n))
		return nil
	}
}

// Scala message vectors are immutable; concatenating must not mutate a cached Go slice.
func exprMessages(groups ...[]sourcebase.Message) []sourcebase.Message {
	var out []sourcebase.Message
	for _, messages := range groups {
		out = append(out, messages...)
	}
	return out
}

func exprOption(value any, defined bool) string {
	if !defined {
		return "None"
	}
	return fmt.Sprintf("Some(%v)", value)
}

func sourceExprOption(e ast.SourceAstOption[ast.PExpression]) string {
	if e.IsEmpty() { return "None" }
	return fmt.Sprintf("Some(%v)", e.Get())
}

func (t *TypeInfoImpl) wellDefActualExpr(expr ast.PActualExpression) []sourcebase.Message {
	switch n := expr.(type) {
	case *ast.PBoolLit, *ast.PNilLit, *ast.PStringLit:
		return nil
	case *ast.PIntLit:
		return t.numExprWithinTypeBounds(n)
	case *ast.PIota:
		_, enclosing := t.EnclosingPConstDecl().Apply(n)()
		return sourcebase.ErrorMessage(n, "cannot use iota outside of constant declaration", !enclosing)
	case *ast.PFloatLit:
		return sourcebase.ErrorMessage(n, "floating point literals are not yet supported.", true)
	case *ast.PCompositeLit:
		mayInit := t.IsEnclosingMayInit(n)
		var ty st.Type
		switch typ := n.Typ.(type) {
		case *ast.PImplicitSizeArrayType:
			ty = st.NewArrayT(big.NewInt(int64(n.Lit.Elems.Len())), t.TypeSymbType(typ.Elem))
		case ast.PType:
			ty = t.TypeSymbType(typ)
		default:
			util.Violation(fmt.Sprintf("unexpected composite literal type %v", n.Typ))
		}
		return t.LiteralAssignableTo().Errors(literalTriple{n.Lit, ty, mayInit}, n)
	case *ast.PCompositeLitOrPredConstructor:
		// PredicateConstructorRewriter must resolve this before type checking.
		return sourcebase.ErrorMessage(n, fmt.Sprintf("internal error: unresolved composite-literal/predicate-constructor ambiguity at %v", n), true)
	case *ast.PFunctionLit:
		var out []sourcebase.Message
		for _, v := range t.CapturedLocalVariables(n.Decl) {
			e, ok := t.EnclosingExpr().Apply(v)()
			if !ok {
				util.Violation(fmt.Sprintf("captured variable %v has no enclosing expression", v))
			}
			out = append(out, t.Addressable().Errors(e, v)...)
		}
		out = append(out, t.wellDefVariadicArgs(n.GetArgs())...)
		if n.Id.IsDefined() {
			out = append(out, t.WellDefID().Out(n.Id.Get())...)
		}
		out = append(out, sourcebase.ErrorMessage(n, "Opaque function literals are not yet supported.", n.GetSpec().IsOpaque)...)
		return append(out, t.wellDefIfPureClosure(n)...)
	case *ast.PInvoke:
		return t.wellDefInvoke(n)
	case *ast.PBitNegation:
		mayInit := t.IsEnclosingMayInit(n)
		ty := t.ExprType(n.Operand)
		unbounded := sourcebase.ErrorMessage(n, "bitwise operations are not defined for the `integer` type",
			!t.isUntypedIntConstExpr(n.Operand) && exprHasIntegerKind(ty, util.UnboundedInteger))
		return exprMessages(t.IsExprOut(n.Operand), t.AssignableTo().Errors(assignTriple{ty, t.UntypedIntConst(), mayInit}, n.Operand), unbounded)
	case *ast.PIndexedExp:
		return exprMessages(t.IsExprOut(n.Base), t.IsExprOut(n.Index), t.wellDefIndexedExp(n))
	case *ast.PSliceExp:
		out := exprMessages(t.IsExprOut(n.Base))
		for _, b := range []ast.SourceAstOption[ast.PExpression]{n.Low, n.High, n.Cap} {
			if b.IsDefined() {
				out = append(out, t.IsExprOut(b.Get())...)
			}
		}
		return append(out, t.wellDefSliceExp(n)...)
	case *ast.PTypeAssertion:
		out := exprMessages(t.IsExprOut(n.Base), t.IsType(n.Typ).Out())
		base := t.ExprType(n.Base)
		switch ty := t.UnderlyingType().Apply(base).(type) {
		case *st.InterfaceT:
			at := t.TypeSymbType(n.Typ)
			return append(out, t.Implements(at, ty).AsReason(n.Typ, func() string {
				return fmt.Sprintf("type error: type %v does not implement the interface %v", at, base)
			})...)
		default:
			return append(out, sourcebase.ErrorMessage(n.Base, fmt.Sprintf("type error: got %v expected interface", ty), true)...)
		}
	case *ast.PReceive:
		out := exprMessages(t.IsExprOut(n.Operand))
		ty := t.ExprType(n.Operand)
		if ch, ok := ty.(*st.ChannelT); ok && (ch.Mod() == st.Bi || ch.Mod() == st.Recv) {
			return out
		}
		return append(out, sourcebase.ErrorMessage(n.Operand, fmt.Sprintf("expected receive-permitting channel but got %v", ty), true)...)
	case *ast.PReference:
		return exprMessages(t.IsExprOut(n.Operand), t.EffAddressable().Errors(n.Operand, n.Operand))
	case *ast.PNegation:
		mayInit := t.IsEnclosingMayInit(n)
		return exprMessages(t.IsExprOut(n.Operand), t.AssignableTo().Errors(assignTriple{t.ExprType(n.Operand), st.BooleanT, mayInit}, n.Operand))
	case ast.PBinaryExp:
		return t.wellDefBinaryExp(n)
	case *ast.PUnfolding:
		out := exprMessages(t.IsExprOut(n.Op), t.isPureExpr(n.Op), t.wellDefFoldable(n.Pred))
		p, _ := t.Resolve(n.Pred.Pred)
		_, predExpr := p.(*ap.PredExprInstance)
		return append(out, sourcebase.ErrorMessage(n.Pred, fmt.Sprintf("unfolding predicate expression instance %v not supported", n.Pred), predExpr)...)
	case *ast.PAsserting:
		return exprMessages(t.assignableToSpec(n.Ass), t.IsExprOut(n.Op), t.isPureExpr(n.Op))
	case *ast.PLength:
		out := exprMessages(t.IsExprOut(n.Exp))
		switch ty := t.UnderlyingType().Apply(t.ExprType(n.Exp)).(type) {
		case *st.ArrayT, *st.SliceT, *st.GhostSliceT, *st.VariadicT, *st.MapT, *st.MathMapT:
			return out
		case *st.SequenceT, *st.SetT, *st.MultisetT, *st.AdtT:
			return append(out, t.isPureExpr(n.Exp)...)
		default:
			if ty == st.StringT || exprIsActualArrayPtr(ty) {
				return out
			}
			return append(out, sourcebase.ErrorMessage(n.Exp, fmt.Sprintf("expected an array, string, sequence or slice type, but got %v", ty), true)...)
		}
	case *ast.PCapacity:
		out := exprMessages(t.IsExprOut(n.Exp))
		switch ty := t.UnderlyingType().Apply(t.ExprType(n.Exp)).(type) {
		case *st.ArrayT, *st.SliceT, *st.GhostSliceT:
			return out
		default:
			return append(out, sourcebase.ErrorMessage(n.Exp, fmt.Sprintf("expected an array or slice type, but got %v", ty), !exprIsActualArrayPtr(ty))...)
		}
	case *ast.PNew:
		return nil
	case *ast.PMake:
		return t.wellDefMake(n)
	case *ast.PBlankIdentifier:
		parents := t.tree.Parent().Apply(n)
		if len(parents) == 0 {
			util.Violation("blank identifier always has a parent")
		}
		switch p := parents[0].(type) {
		case *ast.PAssignment, *ast.PAssForRange, *ast.PSelectAssRecv:
			return nil
		default:
			return sourcebase.ErrorMessage(n, fmt.Sprintf("blank identifier is not allowed in %v", p), true)
		}
	case *ast.PUnpackSlice:
		ty := t.UnderlyingType().Apply(t.ExprType(n.Elem))
		_, slice := ty.(*st.SliceT)
		return sourcebase.ErrorMessage(n, fmt.Sprintf("Tried to unpack value of type %v, which is not a slice type", ty), !slice)
	case *ast.PPredConstructor:
		return exprMessages(t.WellDefMisc().Out(n.Id), t.wellDefPredConstructorApp(n))
	case ast.PExpressionAndType:
		return t.WellDefExprAndType().Out(n)
	default:
		util.Violation(fmt.Sprintf("unexpected actual expression %v", n))
		return nil
	}
}

func (t *TypeInfoImpl) wellDefInvoke(n *ast.PInvoke) []sourcebase.Message {
	mayInit := t.IsEnclosingMayInit(n)
	inCritical := t.IsEnclosingCritical().Apply(n)
	enc, hasEnc := t.TryEnclosingFunctionOrMethod().Apply(n)()
	inGhostFunc := hasEnc && t.IsEnclosingGhost().Apply(enc)
	var encOpensInvs bool
	switch f := enc.(type) {
	case *ast.PFunctionDecl:
		encOpensInvs = f.Spec.OpensInvs
	case *ast.PMethodDecl:
		encOpensInvs = f.Spec.OpensInvs
	}
	callee, typ := t.ExprOrType(n.Base)
	r, _ := t.Resolve(n)
	if p, ok := r.(*ap.Conversion); typ != nil && ok {
		ty := t.TypeSymbType(p.Typ)
		var bounds []sourcebase.Message
		if u, ok := t.UnderlyingTypeP(p.Typ); ok {
			if _, integer := u.(ast.PIntegerType); integer {
				bounds = t.intExprWithinTypeBounds(p.Arg, ty)
			}
		}
		return exprMessages(
			sourcebase.ErrorMessage(n, "Only calls to pure functions and pure methods can be revealed: Cannot reveal a conversion.", n.Reveal),
			t.ConvertibleTo().Errors(convTriple{t.ExprType(p.Arg), ty, mayInit}, n), t.IsExprOut(p.Arg), bounds)
	}
	if callee != nil {
		switch p := r.(type) {
		case *ap.FunctionCall:
			isOpaque, isMayInit, isImported, isPure, isGhost, opensInvs := false, true, false, false, false, true
			switch f := p.Callee.GetSymb().(type) {
			case *st.Function:
				isOpaque, isMayInit, isImported, isPure, isGhost, opensInvs = f.IsOpaque(), f.Decl.Spec.MayBeUsedInInit, f.Context() != t, f.IsPure(), f.Ghost(), f.Decl.Spec.OpensInvs
			case *st.MethodImpl:
				isOpaque, isMayInit, isImported, isPure, isGhost, opensInvs = f.IsOpaque(), f.Decl.Spec.MayBeUsedInInit, f.Context() != t, f.IsPure(), f.Ghost(), f.Decl.Spec.OpensInvs
			}
			inCriticalMsgs := sourcebase.ErrorMessage(n, "Call to ghost method annotated with 'opensInvariants' in critical region is not allowed", isGhost && inCritical && opensInvs)
			outsideOpenMsgs := sourcebase.ErrorMessage(n, "Ghost function not annotated with `opensInvariants` calls ghost function annotated with `opensInvariants`.",
				inGhostFunc && !encOpensInvs && isGhost && !inCritical && opensInvs)
			var interfaceMsgs []sourcebase.Message
			if m, ok := p.Callee.(*ap.ReceivedMethod); ok {
				recv := t.ExprType(m.Recv)
				if t.IsLocallyDefinedContextualType(recv) {
					_, isInterface := t.UnderlyingType().Apply(recv).(*st.InterfaceT)
					interfaceMsgs = sourcebase.ErrorMessage(n, "Call to interface method whose receiver is of an interface type defined in this package is disallowed within code that may run during the initialization of this package.", isInterface && mayInit)
				}
			}
			revealMsgs := sourcebase.ErrorMessage(n, "Cannot reveal call to non-opaque function.", n.Reveal && !isOpaque)
			_, isFunction := p.Callee.(*ap.Function)
			initMsgs := sourcebase.ErrorMessage(n, fmt.Sprintf("%s function is not callable", util.InitFuncName), isFunction && p.Callee.CalleeID().Name == util.InitFuncName)
			argsMsgs := t.wellDefFunctionLikeArgs(n, callee, mayInit, true)
			// Pure functions cannot assume the package invariant, so mayInit may always call them.
			mayInitMsgs := sourcebase.ErrorMessage(n, "Function called from 'mayInit' context is not 'mayInit'.", !isImported && mayInit && !(isMayInit || isPure))
			return exprMessages(outsideOpenMsgs, inCriticalMsgs, interfaceMsgs, revealMsgs, initMsgs, argsMsgs, mayInitMsgs)
		case *ap.ClosureCall:
			return exprMessages(
				sourcebase.ErrorMessage(n, "Only calls to pure functions and pure methods can be revealed: Cannot reveal a closure call.", n.Reveal),
				t.wellDefCallWithSpec(n),
				sourcebase.ErrorMessage(n, "Closures may not be called from code that may be executed during initialization", mayInit))
		case *ap.PredicateCall:
			var recvMsgs []sourcebase.Message
			switch pred := p.Predicate.(type) {
			case *ap.Predicate, *ap.PredicateExpr, *ap.BuiltInPredicate, *ap.BuiltInPredicateExpr, *ap.ImplicitlyReceivedInterfacePredicate:
			case *ap.PredExprInstance:
				for _, arg := range pred.Args {
					recvMsgs = append(recvMsgs, t.isPureExpr(arg)...)
				}
			case *ap.ReceivedPredicate:
				recvMsgs = exprMessages(t.isPureExpr(pred.Recv))
			case *ap.BuiltInReceivedPredicate:
				recvMsgs = exprMessages(t.isPureExpr(pred.Recv))
			default:
				util.Violation(fmt.Sprintf("unexpected predicate call target %v", pred))
			}
			var pureArgs []sourcebase.Message
			for _, arg := range p.Args {
				pureArgs = append(pureArgs, t.isPureExpr(arg)...)
			}
			return exprMessages(
				sourcebase.ErrorMessage(n, "Only calls to pure functions and pure methods can be revealed: Cannot reveal a predicate instance.", n.Reveal),
				recvMsgs, pureArgs, t.wellDefFunctionLikeArgs(n, callee, mayInit, false))
		case *ap.PredExprInstance:
			ty := t.ExprType(callee)
			pred, ok := ty.(*st.PredT)
			if !ok {
				util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", ty))
			}
			return exprMessages(
				sourcebase.ErrorMessage(n, "Only calls to pure functions and pure methods can be revealed: Cannot reveal a predicate expression instance.", n.Reveal),
				t.wellDefInvocationArgs(n, pred.Args(), mayInit))
		default:
			if !n.Spec.IsDefined() {
				base, _ := t.Resolve(callee)
				if _, spec := base.(*ap.ClosureSpec); !spec {
					if _, fn := t.UnderlyingType().Apply(t.ExprType(callee)).(*st.FunctionT); fn {
						return sourcebase.ErrorMessage(n, fmt.Sprintf("closures can only be called with a closure spec, e.g., '%v as spec', where 'spec' is a closure spec declaration or a named function literal", n), true)
					}
				}
			}
		}
	}
	return sourcebase.ErrorMessage(n, fmt.Sprintf("expected a call to a conversion, function, or predicate, but got %v", n), true)
}

func (t *TypeInfoImpl) exprArgTypes(args []ast.PExpression) []st.Type {
	ty := make([]st.Type, len(args))
	for i, arg := range args {
		ty[i] = t.ExprType(arg)
	}
	return ty
}

func (t *TypeInfoImpl) exprArgsMessages(args []ast.PExpression) []sourcebase.Message {
	var out []sourcebase.Message
	for _, arg := range args {
		out = append(out, t.IsExprOut(arg)...)
	}
	return out
}

func (t *TypeInfoImpl) wellDefFunctionLikeArgs(n *ast.PInvoke, callee ast.PExpression, mayInit, allowSpec bool) []sourcebase.Message {
	switch ty := t.ExprType(callee).(type) {
	case *st.FunctionT:
		if allowSpec && n.Spec.IsDefined() {
			return t.wellDefCallWithSpec(n)
		}
		return t.wellDefInvocationArgs(n, ty.Args(), mayInit)
	case *st.AbstractType:
		return ty.Messages()(n, t.exprArgTypes(n.Args.Values()))
	default:
		return sourcebase.ErrorMessage(n.Base, fmt.Sprintf("type error: got %v but expected function type or AbstractType", ty), true)
	}
}

func (t *TypeInfoImpl) wellDefInvocationArgs(n *ast.PInvoke, params []st.Type, mayInit bool) []sourcebase.Message {
	if n.Args.Len() == 0 && len(params) == 0 {
		return nil
	}
	return exprMessages(t.MultiAssignableTo().Errors(multiAssignTriple{t.exprArgTypes(n.Args.Values()), params, mayInit}, n), t.exprArgsMessages(n.Args.Values()))
}

// An index acts on single values. Maps alone allow a noninteger index and retry
// assignability with the underlying index type, matching the Scala model.
func (t *TypeInfoImpl) wellDefIndexedExp(n *ast.PIndexedExp) []sourcebase.Message {
	mayInit := t.IsEnclosingMayInit(n)
	base, index := t.ExprType(n.Base), t.ExprType(n.Index)
	ub, ui := t.UnderlyingType().Apply(base), t.UnderlyingType().Apply(index)
	b, bok := st.Single.Unapply(ub)
	i, iok := st.Single.Unapply(ui)
	if !bok || !iok {
		return sourcebase.ErrorMessage(n.Index, fmt.Sprintf("%v index is not a proper index of %v", ui, ub), true)
	}
	if key, _, ok := exprMapParts(b); ok {
		assign := t.AssignableTo()
		if assign.Apply(assignTriple{index, key, mayInit}) {
			return nil
		}
		return sourcebase.ErrorMessage(n.Index, fmt.Sprintf("%v is not assignable to map key of %v", i, key), !assign.Apply(assignTriple{i, key, mayInit}))
	}
	if _, integer := i.(*st.IntT); integer {
		if array, ok := exprIndexArray(b); ok {
			idx, known := t.IntConstantEval(n.Index)
			return sourcebase.ErrorMessage(n.Index, fmt.Sprintf("index %v is out of bounds", n.Index), known && (idx.Sign() < 0 || idx.Cmp(array.Length()) >= 0))
		}
		switch b {
		case st.StringT:
			s, sok := t.StringConstantEvaluation(n.Base)
			if sok {
				idx, iok := t.IntConstantEvaluation(n.Index)
				if iok && (idx.Sign() < 0 || s.Length().Cmp(idx) <= 0) {
					// GoString overrides hashCode but not toString in Scala.
					return sourcebase.ErrorMessage(n, fmt.Sprintf("%v is not a valid index of string viper.gobra.util.GoString@%x.", idx, uint32(s.HashCode())), true)
				}
			}
			return nil
		}
		switch b.(type) {
		case *st.SequenceT, *st.SliceT, *st.GhostSliceT, *st.VariadicT:
			return nil
		}
	}
	return sourcebase.ErrorMessage(n.Index, fmt.Sprintf("%v index is not a proper index of %v", i, b), true)
}

func exprIndexArray(ty st.Type) (*st.ArrayT, bool) {
	if p, ok := ty.(st.PointerT); ok {
		ty = p.Elem()
	}
	a, ok := ty.(*st.ArrayT)
	return a, ok
}

func exprIsActualArrayPtr(ty st.Type) bool {
	if p, ok := ty.(*st.ActualPointerT); ok {
		_, array := p.Elem().(*st.ArrayT)
		return array
	}
	return false
}

func exprMapParts(ty st.Type) (key, elem st.Type, ok bool) {
	switch m := ty.(type) {
	case *st.MapT:
		return m.Key(), m.Elem(), true
	case *st.MathMapT:
		return m.Key(), m.Elem(), true
	default:
		return nil, nil, false
	}
}

func (t *TypeInfoImpl) exprOptionalType(e ast.SourceAstOption[ast.PExpression]) st.Type {
	if e.IsEmpty() {
		return nil
	}
	return t.ExprType(e.Get())
}

func exprOptionalIntType(ty st.Type) bool {
	_, integer := ty.(*st.IntT)
	return ty == nil || integer
}

func (t *TypeInfoImpl) wellDefSliceExp(n *ast.PSliceExp) []sourcebase.Message {
	b := t.UnderlyingType().Apply(t.ExprType(n.Base))
	l, h, c := t.exprOptionalType(n.Low), t.exprOptionalType(n.High), t.exprOptionalType(n.Cap)
	intBounds := exprOptionalIntType(l) && exprOptionalIntType(h) && exprOptionalIntType(c)
	switch ty := b.(type) {
	case *st.ArrayT:
		if intBounds {
			return exprMessages(t.arraySliceBounds(n, ty.Length()), sourcebase.ErrorMessage(n.Base, fmt.Sprintf("array %v is not addressable", n.Base), !t.Addressable().Apply(n.Base)))
		}
	case *st.SequenceT:
		var out []sourcebase.Message
		if n.Low.IsDefined() {
			_, integer := l.(*st.IntT)
			out = append(out, sourcebase.ErrorMessage(n.Low, fmt.Sprintf("expected an integer but found %v", l), !integer)...)
		}
		if n.High.IsDefined() {
			_, integer := h.(*st.IntT)
			out = append(out, sourcebase.ErrorMessage(n.High, fmt.Sprintf("expected an integer but found %v", h), !integer)...)
		}
		return append(out, sourcebase.ErrorMessage(n.Cap, "sequence slice expressions do not allow specifying a capacity", n.Cap.IsDefined())...)
	case *st.ActualPointerT:
		if a, ok := ty.Elem().(*st.ArrayT); ok && intBounds {
			return t.arraySliceBounds(n, a.Length())
		}
	case *st.SliceT, *st.GhostSliceT:
		if intBounds {
			return t.arraySliceBounds(n, nil)
		}
	default:
		if b == st.StringT && exprOptionalIntType(l) && exprOptionalIntType(h) && c == nil {
			var length *big.Int
			if s, ok := t.StringConstantEval(n.Base); ok {
				length = s.Length()
			}
			return t.arraySliceBounds(n, length)
		}
	}
	return sourcebase.ErrorMessage(n, exprInvalidSliceMessage(b, l, h, c), true)
}

func exprInvalidSliceMessage(b, l, h, c st.Type) string {
	return fmt.Sprintf("invalid slice with base %v and indexes %s, %s, and %s", b, exprOption(l, l != nil), exprOption(h, h != nil), exprOption(c, c != nil))
}

// Equality and inequality admit types as operands. Other PBinaryExp nodes use
// two expressions, shared with ConstantEvaluation's operand extractor.
func exprBinaryOperands(n ast.PBinaryExp) (ast.PExpressionOrType, ast.PExpressionOrType) {
	switch x := n.(type) {
	case *ast.PEquals:
		return x.Left, x.Right
	case *ast.PUnequals:
		return x.Left, x.Right
	default:
		l, r := binaryOperands(n)
		return l, r
	}
}

func (t *TypeInfoImpl) wellDefBinaryExp(n ast.PBinaryExp) []sourcebase.Message {
	mayInit := t.IsEnclosingMayInit(n)
	left, right := exprBinaryOperands(n)
	l, r := t.ExprOrTypeType(left), t.ExprOrTypeType(right)
	assign := t.AssignableTo()
	assignErr := func(from, to st.Type, src ast.PNode) []sourcebase.Message {
		return assign.Errors(assignTriple{from, to, mayInit}, src)
	}
	mergeErr := func() []sourcebase.Message { return t.MergeableTypes().Errors(typePair{l, r}, n) }
	switch n.(type) {
	case *ast.PEquals, *ast.PUnequals, *ast.PLess, *ast.PAtMost, *ast.PGreater, *ast.PAtLeast, *ast.PAnd, *ast.POr:
		fst, snd := assignErr(l, r, n), assignErr(r, l, n)
		if len(fst) != 0 && len(snd) != 0 {
			return sourcebase.ErrorMessage(n, "neither operand is assignable to the type of the other operand", true)
		}
		switch n.(type) {
		case *ast.PEquals, *ast.PUnequals:
			return t.ComparableTypes().Errors(typePair{l, r}, n)
		case *ast.PLess, *ast.PAtMost, *ast.PGreater, *ast.PAtLeast:
			order := property.Orderability{UnderlyingType: t.UnderlyingType().Apply}
			ordered := order.OrderedType()
			return exprMessages(ordered.Errors(l, left), ordered.Errors(r, right))
		case *ast.PAnd, *ast.POr:
			return exprMessages(assignErr(l, st.AssertionT, left), assignErr(r, st.AssertionT, right))
		}
	}
	if _, add := n.(*ast.PAdd); add && l == st.StringT && r == st.StringT {
		return nil
	}
	switch n.(type) {
	case *ast.PAdd, *ast.PSub, *ast.PMul, *ast.PDiv:
		if exprIsBuiltinFloat(l) || exprIsBuiltinFloat(r) {
			return mergeErr()
		}
	}
	switch n.(type) {
	case *ast.PAdd, *ast.PSub, *ast.PMul, *ast.PMod, *ast.PDiv:
		if l == st.PermissionT || r == st.PermissionT || t.getTypeFromCtxt(n) == st.PermissionT {
			return exprMessages(assignErr(l, st.PermissionT, left), assignErr(r, st.PermissionT, right))
		}
	}
	switch op := n.(type) {
	case *ast.PAdd, *ast.PSub, *ast.PMul, *ast.PMod, *ast.PDiv, *ast.PBitAnd, *ast.PBitOr, *ast.PBitXor, *ast.PBitClear:
		lInt, rInt := assignErr(l, t.UntypedIntConst(), left), assignErr(r, t.UntypedIntConst(), right)
		merge := mergeErr()
		var bounds, unbounded []sourcebase.Message
		if len(merge) == 0 {
			typ, ok := t.TypeMerge(l, r)
			if !ok {
				util.Violation(fmt.Sprintf("types %v and %v are mergeable but have no merged type", l, r))
			}
			// A constant operand must fit the result type, as must the whole expression.
			bounds = exprMessages(t.intExprWithinTypeBounds(left.(ast.PExpression), typ),
				t.intExprWithinTypeBounds(right.(ast.PExpression), typ), t.intExprWithinTypeBounds(n, typ))
		}
		switch op.(type) {
		case *ast.PBitAnd, *ast.PBitOr, *ast.PBitXor, *ast.PBitClear:
			le, lok := t.AsExpr(left)
			re, rok := t.AsExpr(right)
			const msg = "bitwise operations are not defined for the `integer` type"
			unbounded = exprMessages(
				sourcebase.ErrorMessage(n, msg, !(lok && t.isUntypedIntConstExpr(le)) && exprHasIntegerKind(l, util.UnboundedInteger)),
				sourcebase.ErrorMessage(n, msg, !(rok && t.isUntypedIntConstExpr(re)) && exprHasIntegerKind(r, util.UnboundedInteger)))
		}
		return exprMessages(lInt, rInt, merge, bounds, unbounded)
	case *ast.PShiftLeft, *ast.PShiftRight:
		integers := exprMessages(assignErr(l, t.UntypedIntConst(), left), assignErr(r, t.UntypedIntConst(), right))
		le, lok := t.AsExpr(left)
		unbounded := sourcebase.ErrorMessage(n, "shift operations are not defined for the `integer` type",
			!(lok && t.isUntypedIntConstExpr(le)) && exprHasIntegerKind(l, util.UnboundedInteger))
		if len(integers) != 0 {
			return exprMessages(integers, unbounded)
		}
		v, known := t.IntConstantEval(right.(ast.PExpression))
		if !known {
			return unbounded
		}
		if _, shiftLeft := n.(*ast.PShiftLeft); shiftLeft {
			lower := sourcebase.ErrorMessage(right, fmt.Sprintf("constant %v overflows uint", right), v.Sign() < 0)
			bits := exprMaxShift
			under := t.UnderlyingType().Apply(t.ExprOrTypeType(left))
			if it, ok := under.(*st.IntT); ok {
				if bounded, ok := it.Kind().(util.BoundedIntegerKind); ok {
					bits = bounded.NBits()
				} else if it.Kind() != util.UnboundedInteger {
					util.Violation(fmt.Sprintf("unexpected type %v", under))
				}
			} else {
				util.Violation(fmt.Sprintf("unexpected type %v", under))
			}
			upper := sourcebase.ErrorMessage(right, fmt.Sprintf("shift count %v too large for type %v", right, t.ExprOrTypeType(left)), v.Cmp(big.NewInt(int64(bits))) > 0)
			return exprMessages(unbounded, lower, upper)
		}
		// Right shifts check only the lower bound.
		return exprMessages(unbounded, sourcebase.ErrorMessage(n, fmt.Sprintf("constant %v overflows uint", r), v.Sign() < 0))
	default:
		return sourcebase.ErrorMessage(n, fmt.Sprintf("%v and %v are invalid type arguments for %v", l, r, n), true)
	}
}

func exprHasIntegerKind(ty st.Type, kind util.IntegerKind) bool {
	i, ok := ty.(*st.IntT)
	return ok && i.Kind() == kind
}

func exprIsBuiltinFloat(ty st.Type) bool { return ty == st.UnboundedFloatT || ty == st.Float32T || ty == st.Float64T }

func (t *TypeInfoImpl) wellDefMake(n *ast.PMake) []sourcebase.Message {
	mayInit := t.IsEnclosingMayInit(n)
	var out []sourcebase.Message
	for _, arg := range n.Args.Values() {
		out = append(out, t.AssignableTo().Errors(assignTriple{t.ExprType(arg), t.INT_TYPE(), mayInit}, arg)...)
		v, ok := t.IntConstantEval(arg)
		out = append(out, sourcebase.ErrorMessage(arg, "arguments to make must be non-negative", ok && v.Sign() < 0)...)
	}
	ty, ok := t.UnderlyingTypeP(n.Typ)
	if !ok {
		util.Violation(fmt.Sprintf("unexpected case reached: underlyingTypeP(%v) returned None", n.Typ))
	}
	switch typ := ty.(type) {
	case *ast.PSliceType, *ast.PGhostSliceType:
		out = append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("too many arguments to make(%v)", n.Typ), n.Args.Len() > 2)...)
		out = append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("missing len argument to make(%v)", n.Typ), n.Args.Len() == 0)...)
		if n.Args.Len() == 2 {
			l, lok := t.IntConstantEval(n.Args.At(0))
			c, cok := t.IntConstantEval(n.Args.At(1))
			out = append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("len larger than cap in make(%v)", n.Typ), lok && cok && l.Cmp(c) > 0)...)
		}
	case *ast.PChannelType:
		out = append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("too many arguments passed to make(%v)", n.Typ), n.Args.Len() > 1)...)
	case *ast.PMapType:
		out = append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("too many arguments passed to make(%v)", n.Typ), n.Args.Len() > 1)...)
		out = append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("key type %v is not comparable", typ.Key), !t.ComparableType().Apply(t.SymbType(typ.Key)))...)
	default:
		out = append(out, sourcebase.ErrorMessage(n.Typ, fmt.Sprintf("cannot make type %v", n.Typ), true)...)
	}
	return out
}

func (t *TypeInfoImpl) wellDefPredConstructorApp(n *ast.PPredConstructor) []sourcebase.Message {
	mayInit := t.IsEnclosingMayInit(n)
	base := n.Id
	ty := t.MiscType(base)
	var given []ast.PExpression
	for _, arg := range n.Args.Values() {
		if arg.IsDefined() {
			given = append(given, arg.Get())
		}
	}
	check := func(expected []st.Type) []sourcebase.Message {
		if len(given) == 0 && len(expected) == 0 {
			return nil
		}
		return exprMessages(t.MultiAssignableTo().Errors(multiAssignTriple{t.exprArgTypes(given), expected, mayInit}, n), t.exprArgsMessages(given))
	}
	switch v := ty.(type) {
	case *st.FunctionT:
		if v.Result() == st.AssertionT {
			var expected []st.Type
			for i, a := range v.Args() {
				if i >= n.Args.Len() || n.Args.At(i).IsDefined() {
					expected = append(expected, a)
				}
			}
			return check(expected)
		}
	case *st.AbstractType:
		// Context cannot infer partial built-in predicate application yet.
		if len(given) != n.Args.Len() {
			return sourcebase.ErrorMessage(n, "partial application is not supported for built-in predicates", true)
		}
		types := t.exprArgTypes(given)
		if msgs := v.Messages()(n, types); len(msgs) != 0 {
			return msgs
		}
		fn, ok := v.Typing().Lift()(types) // defined when messages are empty
		if !ok {
			util.Violation(fmt.Sprintf("expected typing function in AbstractType to be defined for %v", types))
		}
		if fn.Result() == st.AssertionT {
			return check(fn.Args())
		}
		return sourcebase.ErrorMessage(n, fmt.Sprintf("expected function type for resolved AbstractType but got %v", fn), true)
	}
	var id *ast.PIdnUse
	switch b := base.(type) {
	case *ast.PFPredBase:
		id = b.Id
	case *ast.PDottedBase:
		id = b.GetID()
	}
	return sourcebase.ErrorMessage(n, fmt.Sprintf("expected base of function type, got %v of type %v", id, ty), true)
}

// A nil length or constant encodes None (unknown or omitted where not filled in).
func (t *TypeInfoImpl) arraySliceBounds(n *ast.PSliceExp, length *big.Int) []sourcebase.Message {
	constant := func(arg ast.SourceAstOption[ast.PExpression], fallback *big.Int) *big.Int {
		if arg.IsDefined() {
			if v, ok := t.IntConstantEval(arg.Get()); ok {
				return v
			}
			return nil
		}
		return fallback
	}
	l, h, c := constant(n.Low, big.NewInt(0)), constant(n.High, length), constant(n.Cap, nil)
	within := func(x *big.Int) bool { return x != nil && x.Sign() >= 0 && (length == nil || x.Cmp(length) <= 0) }
	return exprMessages(
		sourcebase.ErrorMessage(n.Low, fmt.Sprintf("index %s is out of bounds", sourceExprOption(n.Low)), l != nil && !within(l)),
		sourcebase.ErrorMessage(n.High, fmt.Sprintf("index %s is out of bounds", sourceExprOption(n.High)), h != nil && !within(h)),
		sourcebase.ErrorMessage(n.Cap, fmt.Sprintf("index %s is out of bounds", sourceExprOption(n.Cap)), c != nil && !within(c)),
		// Report relative errors only when both indices are in bounds.
		sourcebase.ErrorMessage(n, "invalid slice indices: low > high", within(l) && within(h) && l.Cmp(h) > 0),
		sourcebase.ErrorMessage(n, "invalid slice indices: high > cap", within(h) && within(c) && h.Cmp(c) > 0))
}

func (t *TypeInfoImpl) numExprWithinTypeBounds(num ast.PNumExpression) []sourcebase.Message {
	return t.intExprWithinTypeBounds(num, t.numExprType(num))
}

func (t *TypeInfoImpl) intExprWithinTypeBounds(exp ast.PExpression, typ st.Type) []sourcebase.Message {
	if t.isUntypedIntConst(typ) {
		ty := t.getNonInterfaceTypeFromCtxt(exp)
		if ty == nil {
			return nil // no type inferred from context
		}
		u := t.UnderlyingType().Apply(ty)
		if i, ok := u.(*st.IntT); ok {
			return t.AssignableWithinBounds().Errors(typeExprPair{i, exp}, exp)
		}
		return sourcebase.ErrorMessage(exp, fmt.Sprintf("%v is not assignable to type %v", exp, u), true)
	}
	return t.AssignableWithinBounds().Errors(typeExprPair{typ, exp}, exp)
}

// ExprType computes and memoizes the type of a well-defined expression.
func (t *TypeInfoImpl) ExprType(n ast.PExpression) st.Type {
	wd := t.WellDefExpr()
	t.lazyMu.Lock()
	if t.exprTyping.exprType.memo == nil {
		t.exprTyping.exprType = CreateTyping("exprType", t.inferExprType, wd)
	}
	attr := t.exprTyping.exprType
	t.lazyMu.Unlock()
	return attr.Apply(n)
}

// exprType is the spelling used by the ghost typing mixins.
func (t *TypeInfoImpl) exprType(n ast.PExpression) st.Type { return t.ExprType(n) }

func (t *TypeInfoImpl) inferExprType(n ast.PExpression) st.Type {
	var ty st.Type
	switch expr := n.(type) {
	case ast.PActualExpression:
		ty = t.actualExprType(expr)
	case ast.PGhostExpression:
		ty = t.ghostExprType(expr)
	default:
		util.Violation(fmt.Sprintf("unexpected expression %v", n))
	}
	if decl, ok := ty.(*st.DeclaredT); ok {
		if alias, ok := decl.Decl().(*ast.PTypeAlias); ok {
			return decl.Context().(interface{ SymbType(ast.PType) st.Type }).SymbType(alias.Right)
		}
	}
	return ty
}

func (t *TypeInfoImpl) actualExprType(n ast.PActualExpression) st.Type {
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
		return t.ExpectedCompositeLitType(expr)
	case *ast.PCompositeLitOrPredConstructor:
		return st.UnknownType
	case *ast.PFunctionLit:
		return st.NewFunctionT(exprParamTypes(expr.Decl.Args.Values(), t.MiscType), t.MiscType(expr.Decl.Result))
	case *ast.PInvoke:
		callee, typ := t.ExprOrType(expr.Base)
		resolved, _ := t.Resolve(expr)
		if typ != nil {
			if p, ok := resolved.(*ap.Conversion); ok {
				return t.TypeSymbType(p.Typ)
			}
		} else if callee != nil {
			switch resolved.(type) {
			case *ap.PredExprInstance:
				return st.AssertionT // an invocation fully applies the predicate arguments
			case *ap.FunctionCall, *ap.PredicateCall, *ap.ClosureCall:
				switch ty := t.ExprType(callee).(type) {
				case *st.FunctionT:
					return ty.Result()
				case *st.AbstractType:
					args := t.exprArgTypes(expr.Args.Values())
					if fn, ok := ty.Typing().Lift()(args); ok {
						return fn.Result()
					}
					util.Violation(fmt.Sprintf("expected typing function in AbstractType to be defined for %v", args))
				default:
					util.Violation(fmt.Sprintf("expected function type or AbstractType but got %v", ty))
				}
			}
		}
		util.Violation(fmt.Sprintf("expected conversion, function call, predicate call, or predicate expression instance, but got %v", resolved))
	case *ast.PIndexedExp:
		return t.indexedExprType(expr)
	case *ast.PSliceExp:
		return t.sliceExprType(expr)
	case *ast.PTypeAssertion:
		return exprCommaOK(t.TypeSymbType(expr.Typ))
	case *ast.PReceive:
		ty := t.ExprType(expr.Operand)
		if ch, ok := ty.(*st.ChannelT); ok && (ch.Mod() == st.Bi || ch.Mod() == st.Recv) {
			return exprCommaOK(ch.Elem())
		}
		util.Violation(fmt.Sprintf("expected receive-permitting channel but got %v", ty))
	case *ast.PReference:
		if t.EffAddressable().Apply(expr.Operand) {
			if t.IsGhostLocation(expr.Operand) {
				return st.NewGhostPointerT(t.ExprType(expr.Operand))
			}
			return st.NewActualPointerT(t.ExprType(expr.Operand))
		}
		util.Violation(fmt.Sprintf("unexpected expression %v", n))
	case *ast.PAnd:
		mayInit := t.IsEnclosingMayInit(expr)
		l, r := t.ExprType(expr.Left), t.ExprType(expr.Right)
		assign := t.AssignableTo()
		if assign.Apply(assignTriple{l, st.BooleanT, mayInit}) && assign.Apply(assignTriple{r, st.BooleanT, mayInit}) {
			return st.BooleanT
		}
		return st.AssertionT
	case *ast.PNegation, *ast.PEquals, *ast.PUnequals, *ast.POr, *ast.PLess, *ast.PAtMost, *ast.PGreater, *ast.PAtLeast:
		return st.BooleanT
	case *ast.PLength:
		return t.typeOfPLength(expr)
	case *ast.PCapacity:
		return t.INT_TYPE()
	case ast.PNumExpression:
		ty := t.numExprType(expr)
		if t.isUntypedIntConst(ty) {
			if inferred := t.getNonInterfaceTypeFromCtxt(expr); inferred != nil {
				return inferred
			}
		}
		return ty
	case *ast.PUnfolding:
		return t.ExprType(expr.Op)
	case *ast.PAsserting:
		return t.ExprType(expr.Op)
	case ast.PExpressionAndType:
		return t.exprAndTypeType(expr)
	case *ast.PBlankIdentifier:
		return t.GetBlankIdType(expr)
	case *ast.PNew:
		if t.IsEnclosingGhost().Apply(expr) {
			return st.NewGhostPointerT(t.TypeSymbType(expr.Typ))
		}
		return st.NewActualPointerT(t.TypeSymbType(expr.Typ))
	case *ast.PMake:
		return t.TypeSymbType(expr.Typ)
	case *ast.PPredConstructor:
		return t.predConstructorType(expr)
	case *ast.PUnpackSlice:
		ty := t.UnderlyingType().Apply(t.ExprType(expr.Elem))
		if slice, ok := ty.(*st.SliceT); ok {
			return st.NewVariadicT(slice.Elem())
		}
		util.Violation(fmt.Sprintf("expression %v cannot be unpacked", ty))
	case *ast.PIota:
		return t.UntypedIntConst()
	default:
		util.Violation(fmt.Sprintf("unexpected expression %v", n))
	}
	return st.UnknownType
}

func exprCommaOK(value st.Type) st.Type {
	return st.NewInternalSingleMulti(value, st.NewInternalTupleT([]st.Type{value, st.BooleanT}))
}

func (t *TypeInfoImpl) indexedExprType(n *ast.PIndexedExp) st.Type {
	mayInit := t.IsEnclosingMayInit(n)
	base, index := t.ExprType(n.Base), t.ExprType(n.Index)
	ub, ui := t.UnderlyingType().Apply(base), t.UnderlyingType().Apply(index)
	if b, ok := st.Single.Unapply(ub); ok {
		if i, ok := st.Single.Unapply(ui); ok {
			if key, elem, ok := exprMapParts(b); ok {
				assign := t.AssignableTo()
				if assign.Apply(assignTriple{index, key, mayInit}) || assign.Apply(assignTriple{i, key, mayInit}) {
					return exprCommaOK(elem)
				}
			}
			if _, integer := i.(*st.IntT); integer {
				if a, ok := exprIndexArray(b); ok {
					return a.Elem()
				}
				switch ty := b.(type) {
				case *st.SequenceT:
					return ty.Elem()
				case *st.SliceT:
					return ty.Elem()
				case *st.GhostSliceT:
					return ty.Elem()
				case *st.VariadicT:
					return ty.Elem()
				default:
					if b == st.StringT {
						return st.NewIntT(util.Byte)
					}
				}
			}
			util.Violation(fmt.Sprintf("%v is not a valid index for the the base %v", i, b))
		}
	}
	util.Violation(fmt.Sprintf("%v is not a valid index for the the base %v", ui, ub))
	return st.UnknownType
}

func (t *TypeInfoImpl) sliceExprType(n *ast.PSliceExp) st.Type {
	base := t.ExprType(n.Base)
	b := t.UnderlyingType().Apply(base)
	l, h, c := t.exprOptionalType(n.Low), t.exprOptionalType(n.High), t.exprOptionalType(n.Cap)
	if exprOptionalIntType(l) && exprOptionalIntType(h) {
		switch ty := b.(type) {
		case *st.ArrayT:
			if exprOptionalIntType(c) && t.Addressable().Apply(n.Base) {
				return st.NewSliceT(ty.Elem())
			}
		case *st.ActualPointerT:
			if a, ok := ty.Elem().(*st.ArrayT); ok && exprOptionalIntType(c) {
				return st.NewSliceT(a.Elem())
			}
		case *st.SequenceT:
			if !n.Cap.IsDefined() {
				return base
			}
		case *st.SliceT, *st.GhostSliceT:
			if exprOptionalIntType(c) {
				return base
			}
		default:
			if b == st.StringT && !n.Cap.IsDefined() {
				return base
			}
		}
	}
	util.Violation(exprInvalidSliceMessage(b, l, h, c))
	return st.UnknownType
}

func (t *TypeInfoImpl) predConstructorType(n *ast.PPredConstructor) st.Type {
	var typ st.Type
	switch base := n.Id.(type) {
	case *ast.PFPredBase:
		typ = t.IdType(base.Id)
	case *ast.PDottedBase:
		p, _ := t.Resolve(base.RecvWithId)
		switch p.(type) {
		case *ap.Predicate, *ap.ReceivedPredicate, *ap.ImplicitlyReceivedInterfacePredicate, *ap.PredicateExpr:
			typ = t.ExprOrTypeType(base.RecvWithId)
		default:
			util.Violation(fmt.Sprintf("unexpected base %v for predicate constructor", base))
		}
	default:
		util.Violation(fmt.Sprintf("unexpected base %v for predicate constructor", base))
	}
	switch ty := typ.(type) {
	case *st.FunctionT:
		if ty.Result() == st.AssertionT {
			var unapplied []st.Type
			for i, arg := range ty.Args() {
				if i < n.Args.Len() && !n.Args.At(i).IsDefined() {
					unapplied = append(unapplied, arg)
				}
			}
			return st.NewPredT(unapplied)
		}
	case *st.AbstractType:
		return st.NewPredT(nil) // built-in predicates do not support partial application
	}
	util.Violation(fmt.Sprintf("expected function or AbstractType for base of a predicate constructor but got %v", typ))
	return st.UnknownType
}

// For an interface destination the untyped constant takes the default integer type.
func (t *TypeInfoImpl) getNonInterfaceTypeFromCtxt(expr ast.PExpression) st.Type {
	ty := t.getTypeFromCtxt(expr)
	if ty == nil || ty == st.UnknownType {
		return ty
	}
	if _, isInterface := ty.(*st.InterfaceT); isInterface {
		ty = t.DEFAULT_INTEGER_TYPE()
	}
	if single, ok := st.Single.Unapply(ty); ok {
		return single
	}
	util.Violation(fmt.Sprintf("unexpected case reached %v", ty))
	return st.UnknownType
}

func exprContextIndex(nodes []ast.PExpression, expr ast.PExpression) int {
	for i, n := range nodes {
		if n == expr { // the Scala comparison here is node identity, not structural equality
			return i
		}
	}
	return -1
}

func exprContextArg(types []st.Type, index int) st.Type {
	if index < 0 || index >= len(types) {
		return nil
	}
	return types[index]
}

// getTypeFromCtxt returns nil when the surrounding syntax implies no type.
func (t *TypeInfoImpl) getTypeFromCtxt(expr ast.PExpression) st.Type {
	parents := t.tree.Parent().Apply(expr)
	if len(parents) == 0 {
		util.Violation(fmt.Sprintf("Only the root has no parent, but got %v", expr))
		return nil
	}
	switch p := parents[0].(type) {
	case *ast.PShortVarDecl:
		id := p.Left.At(exprContextIndex(p.Right.Values(), expr))
		if _, wildcard := id.(*ast.PWildcard); wildcard || t.IsDef(id.(*ast.PIdnUnk)) {
			return t.DEFAULT_INTEGER_TYPE()
		}
		return t.IdType(id)
	case *ast.PAssignmentWithOp:
		return t.ExprType(p.Left)
	case *ast.PAssignment:
		assignee := p.Left.At(exprContextIndex(p.Right.Values(), expr))
		if _, blank := assignee.(*ast.PBlankIdentifier); blank {
			return t.DEFAULT_INTEGER_TYPE()
		}
		return t.ExprType(assignee)
	case *ast.PConstSpec:
		if p.Typ.IsDefined() {
			return t.TypeSymbType(p.Typ.Get())
		}
		return t.UntypedIntConst()
	case *ast.PVarDecl:
		if p.Typ.IsDefined() {
			return t.TypeSymbType(p.Typ.Get())
		}
	case *ast.PMake:
		return t.INT_TYPE()
	case *ast.PReturn:
		i := exprContextIndex(p.Exps.Values(), expr)
		params := t.ReturnParamsAndTypes(p)
		if i < len(params) {
			return params[i].Type
		}
	case *ast.PInvoke:
		return t.getInvokeArgTypeFromCtxt(p, expr)
	case *ast.PPredConstructor:
		i := -1
		for index, arg := range p.Args.Values() {
			if arg.IsDefined() && arg.Get() == expr {
				i = index
				break
			}
		}
		if i < 0 {
			util.Violation(fmt.Sprintf("violation of assumption: a numeric expression %v does not occur as an argument of its parent %v", expr, p))
		}
		ty := t.MiscType(p.Id)
		switch base := ty.(type) {
		case *st.FunctionT:
			if base.Result() == st.AssertionT {
				return base.Args()[i]
			}
		case *st.AbstractType:
			return nil // contextual typing of an abstract callee would create a cycle
		default:
			if ty == st.UnknownType { // a missing dotted field may survive well-definedness
				return nil
			}
		}
		util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", ty))
	case ast.PStatement:
		return t.DEFAULT_INTEGER_TYPE()
	case ast.PCompositeVal:
		return t.getCompositeElementTypeFromCtxt(p)
	}
	return nil
}

func (t *TypeInfoImpl) getInvokeArgTypeFromCtxt(n *ast.PInvoke, expr ast.PExpression) st.Type {
	index := func(args []ast.PExpression) int {
		i := exprContextIndex(args, expr)
		if i < 0 {
			util.Violation(fmt.Sprintf("violation of assumption: a numeric expression %v does not occur as an argument of its parent %v", expr, n))
		}
		return i
	}
	p, _ := t.Resolve(n)
	switch r := p.(type) {
	case *ap.FunctionCall:
		i := index(r.Args())
		ty := t.TypOfExprOrType(n.Base)
		switch fun := ty.(type) {
		case *st.FunctionT:
			args := fun.Args()
			if len(args) > 0 && i >= len(args)-1 {
				if variadic, ok := args[len(args)-1].(*st.VariadicT); ok {
					return variadic.Elem()
				}
			}
			return exprContextArg(args, i)
		case *st.AbstractType:
			// Resolving an abstract callee here would require the argument types.
			return nil
		default:
			if ty == st.UnknownType {
				return nil
			}
			util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", ty))
		}
	case *ap.PredicateCall:
		i := index(r.Args)
		ty := t.TypOfExprOrType(n.Base)
		switch fun := ty.(type) {
		case *st.FunctionT:
			if fun.Result() == st.AssertionT {
				return exprContextArg(fun.Args(), i)
			}
		case *st.AbstractType:
			return nil
		default:
			if ty == st.UnknownType {
				return nil
			}
		}
		util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", ty))
	case *ap.PredExprInstance:
		i := index(r.Args)
		ty := t.ExprType(r.Base)
		if pred, ok := ty.(*st.PredT); ok {
			return exprContextArg(pred.Args(), i)
		}
		util.Violation(fmt.Sprintf("predicate expression instance has base %v with unsupported type %v", r.Base, ty))
	}
	return nil
}

// Infer literal element (but not key) types for collection literal values.
func (t *TypeInfoImpl) getCompositeElementTypeFromCtxt(comp ast.PCompositeVal) st.Type {
	parents := t.tree.Parent().Apply(comp)
	if len(parents) == 0 {
		return nil
	}
	keyed, ok := parents[0].(*ast.PKeyedElement)
	if !ok {
		return nil
	}
	// ExprTyping.scala compares the two Scala case-class products, not their
	// native reference identity or non-constructor body and position state.
	equal, known := ast.ScopedAstExactProductEqual(keyed.Exp, comp)
	if !known {
		util.Violation("composite element context source equality unavailable")
	}
	if !equal {
		return nil
	}
	parents = t.tree.Parent().Apply(keyed)
	if len(parents) == 0 {
		return nil
	}
	value, ok := parents[0].(*ast.PLiteralValue)
	if !ok {
		return nil
	}
	parents = t.tree.Parent().Apply(value)
	if len(parents) == 0 {
		return nil
	}
	lit, ok := parents[0].(*ast.PCompositeLit)
	if !ok {
		return nil
	}
	switch ty := lit.Typ.(type) {
	case *ast.PSequenceType:
		return t.TypeSymbType(ty.Elem)
	case *ast.PSetType:
		return t.TypeSymbType(ty.Elem)
	case *ast.PMultisetType:
		return t.TypeSymbType(ty.Elem)
	case *ast.PSliceType:
		return t.TypeSymbType(ty.Elem)
	case *ast.PGhostSliceType:
		return t.TypeSymbType(ty.Elem)
	case *ast.PArrayType:
		return t.TypeSymbType(ty.Elem)
	default:
		return nil
	}
}

// GetBlankIdType infers a blank identifier's type from its assignment context.
func (t *TypeInfoImpl) GetBlankIdType(b *ast.PBlankIdentifier) st.Type {
	parents := t.tree.Parent().Apply(b)
	if len(parents) == 0 {
		util.Violation("blank identifier always has a parent")
		return st.UnknownType
	}
	switch p := parents[0].(type) {
	case *ast.PAssignment:
		return t.GetBlankAssigneeType(b, idTypingNodes(p.Left.Values()), p.Right.Values())
	case *ast.PAssForRange:
		return t.GetBlankAssigneeTypeRange(b, idTypingNodes(p.Ass.Values()), p.Range)
	case *ast.PSelectAssRecv:
		// The pinned source explicitly has ??? for this branch.
		util.Violation("blank identifier typing is not implemented for select receive assignments")
	default:
		util.Violation(fmt.Sprintf("blank identifier not supported in node %v", p))
	}
	return st.UnknownType
}

func (t *TypeInfoImpl) numExprType(expr ast.PNumExpression) st.Type {
	var typ st.Type
	switch n := expr.(type) {
	case *ast.PIntLit:
		typ = t.UntypedIntConst()
	case *ast.PFloatLit:
		typ = st.UnboundedFloatT
	case *ast.PLength:
		typ = t.typeOfPLength(n)
	case *ast.PCapacity:
		typ = t.INT_TYPE()
	case *ast.PBitNegation:
		typ = t.ExprOrTypeType(n.Operand)
	case ast.PBinaryExp:
		left, right := exprBinaryOperands(n)
		switch n.(type) {
		case *ast.PShiftLeft, *ast.PShiftRight:
			typ = t.ExprOrTypeType(left)
		default:
			typ = st.UnknownType
			if merged, ok := t.TypeMerge(t.ExprOrTypeType(left), t.ExprOrTypeType(right)); ok {
				typ = merged
			}
		}
	default:
		util.Violation(fmt.Sprintf("unexpected expression %v while type-checking integer expressions.", n))
	}
	if single, ok := st.Single.Unapply(typ); ok {
		return single
	}
	if typ == st.UnknownType {
		return typ
	}
	util.Violation(fmt.Sprintf("unexpected type %v", typ))
	return st.UnknownType
}

// ExpectedCompositeLitType includes inferred array lengths and ADT result types.
func (t *TypeInfoImpl) ExpectedCompositeLitType(lit *ast.PCompositeLit) st.Type {
	switch ty := lit.Typ.(type) {
	case *ast.PImplicitSizeArrayType:
		return st.NewArrayT(big.NewInt(int64(lit.Lit.Elems.Len())), t.TypeSymbType(ty.Elem))
	case ast.PType:
		typ := t.TypeSymbType(ty)
		if clause, ok := typ.(*st.AdtClauseT); ok {
			return clause.DeclaredType() // ADT constructors return the defined type.
		}
		return typ
	default:
		util.Violation(fmt.Sprintf("unexpected composite literal type %v", lit.Typ))
		return st.UnknownType
	}
}

func (t *TypeInfoImpl) wellDefIfConstExpr(expr ast.PExpression) []sourcebase.Message {
	ty := t.UnderlyingType().Apply(t.ExprType(expr))
	if ty == st.BooleanT {
		_, ok := t.BoolConstantEval(expr)
		return sourcebase.ErrorMessage(expr, fmt.Sprintf("expected constant boolean expression, but got %v instead", expr), !ok)
	}
	if _, integer := t.UnderlyingType().Apply(ty).(*st.IntT); integer {
		_, ok := t.IntConstantEval(expr)
		return sourcebase.ErrorMessage(expr, fmt.Sprintf("expected constant int expression, but got %v instead", expr), !ok)
	}
	switch ty {
	case st.StringT:
		_, ok := t.StringConstantEval(expr)
		return sourcebase.ErrorMessage(expr, fmt.Sprintf("expected constant string expression, but got %v instead", expr), !ok)
	case st.PermissionT:
		_, denom, ok := t.PermConstantEval(expr)
		return exprMessages(
			sourcebase.ErrorMessage(expr, fmt.Sprintf("expected constant perm expression, but got %v instead", expr), !ok),
			sourcebase.ErrorMessage(expr, fmt.Sprintf("the divisor of the perm expression %v evaluates to 0", expr), ok && denom.Sign() == 0))
	default:
		return sourcebase.ErrorMessage(expr, fmt.Sprintf("expected a constant expression, but got %v instead", expr), true)
	}
}

func (t *TypeInfoImpl) closureSpecOnlyUsedInSpecInstance(n ast.PNameOrDot) []sourcebase.Message {
	parents := t.tree.Parent().Apply(n)
	var inSpec bool
	if len(parents) > 0 {
		_, inSpec = parents[0].(*ast.PClosureSpecInstance)
	}
	return sourcebase.ErrorMessage(n, fmt.Sprintf("closure spec %v can only be used to specify closures, e.g., in '... as %v' or '... implements %v', but not as an expression", n, n, n), !inSpec)
}

func (t *TypeInfoImpl) wellDefCallWithSpec(n *ast.PInvoke) []sourcebase.Message {
	mayInit := t.IsEnclosingMayInit(n)
	base := rt.As[ast.PExpression](n.Base)
	matches := t.wellDefIfClosureMatchesSpec(base, requiredClosureCallSpec(n))
	closureTy := t.ExprType(base)
	specTy := t.MiscType(requiredClosureCallSpec(n))
	closureFun, closureOK := closureTy.(*st.FunctionT)
	_, specOK := specTy.(*st.FunctionT)
	if closureOK && specOK {
		out := t.exprArgsMessages(n.Args.Values())
		if n.Args.Len() != 0 || len(closureFun.Args()) != 0 {
			out = append(out, t.MultiAssignableTo().Errors(multiAssignTriple{t.exprArgTypes(n.Args.Values()), closureFun.Args(), mayInit}, base)...)
		}
		return exprMessages(matches, out)
	}
	return exprMessages(matches, sourcebase.ErrorMessage(base, fmt.Sprintf("expected function type, but got %v", closureTy), true))
}

// requiredClosureCallSpec mirrors each n.spec.get in wellDefCallWithSpec.
func requiredClosureCallSpec(n *ast.PInvoke) *ast.PClosureSpecInstance {
	if !n.Spec.IsDefined() {
		panic(rt.NewNoSuchElementException("None.get"))
	}
	return n.Spec.Get()
}

func (t *TypeInfoImpl) wellDefIfClosureMatchesSpec(closure ast.PExpression, spec *ast.PClosureSpecInstance) []sourcebase.Message {
	out := exprMessages(t.IsExprOut(closure))
	ct, styp := t.ExprType(closure), t.MiscType(spec)
	_, closureOK := ct.(*st.FunctionT)
	_, specOK := styp.(*st.FunctionT)
	if closureOK && specOK {
		return append(out, sourcebase.ErrorMessage(spec, fmt.Sprintf("expected type %v, got %v of type %v", ct, spec, styp), !t.IdenticalTypes().Apply(typePair{ct, styp}))...)
	}
	return append(out, sourcebase.ErrorMessage(closure, fmt.Sprintf("expected function type, but got %v", ct), true)...)
}

func (t *TypeInfoImpl) typeOfPLength(expr *ast.PLength) st.Type {
	ty := t.UnderlyingType().Apply(t.ExprType(expr.Exp))
	switch ty.(type) {
	case *st.ArrayT, *st.SliceT, *st.GhostSliceT, *st.VariadicT, *st.MapT:
		return t.INT_TYPE()
	case *st.SequenceT, *st.SetT, *st.MultisetT, *st.MathMapT, *st.AdtT:
		return t.UntypedIntConst()
	default:
		if ty == st.StringT || exprIsActualArrayPtr(ty) {
			return t.INT_TYPE()
		}
		util.Violation(fmt.Sprintf("unexpected argument %v of type %v passed to len", expr.Exp, ty))
		return st.UnknownType
	}
}

// IsEffectfulConversion recognizes conversions that can allocate a fresh slice.
func (t *TypeInfoImpl) IsEffectfulConversion(c *ap.Conversion) bool {
	from := t.UnderlyingType().Apply(t.ExprType(c.Arg))
	to := t.UnderlyingType().Apply(t.TypeSymbType(c.Typ))
	slice, ok := to.(*st.SliceT)
	return from == st.StringT && ok && exprHasIntegerKind(slice.Elem(), util.Byte)
}
