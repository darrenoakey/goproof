// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/MiscTyping.scala
// at baa53cceb32035d0edf36bad9f132a92a16d8d06; blob d0266bc371db89f548c4e4fa649cf72c0e4ad9c7.
//
// Source-only, not compiled. The lazy vals of the trait live in TypeInfoImpl.miscTyping
// and baseTyping.wellDefMisc and are built on first use under t.lazyMu; the lock is
// never held while an attribute is evaluated, since evaluation is recursive.
// ScalaTypeEquals is the hub's Scala Type case-class ==, used only in a diagnostic;
// it is distinct from IdenticalTypes.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// miscTypingAttrs is stored in TypeInfoImpl.miscTyping. Attributes must not be shared between type-checking contexts.
type miscTypingAttrs struct {
	miscType Typing[ast.PMisc]
	expectedMiscType *sourcebase.CachedAttribute[ast.PShortCircuitMisc, st.Type]
	memberType *sourcebase.CachedAttribute[st.TypeMember, st.Type]
}

// miscWellDefinedness is Scala's implicit lazy val wellDefMisc; BaseTyping's
// WellDefMisc accessor delegates to it.
func (t *TypeInfoImpl) miscWellDefinedness() WellDefinedness[ast.PMisc] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.baseTyping.wellDefMisc.memo == nil {
		t.baseTyping.wellDefMisc = CreateWellDef(t, "wellDefMisc", t.wellDefMisc)
	}
	return t.baseTyping.wellDefMisc
}

func (t *TypeInfoImpl) wellDefMisc(misc ast.PMisc) []sourcebase.Message {
	switch n := misc.(type) {
	case ast.PActualMisc:
		return t.wellDefActualMisc(n)
	case ast.PGhostMisc:
		return t.wellDefGhostMisc(n)
	default:
		util.Violation(fmt.Sprintf("unexpected miscellaneous node %v", misc))
		return nil
	}
}

func (t *TypeInfoImpl) wellDefActualMisc(misc ast.PActualMisc) []sourcebase.Message {
	switch n := misc.(type) {
	case *ast.PRange:
		// Copy: Out returns the memoized slice, which append must never write into.
		out := append([]sourcebase.Message{}, t.IsExpr(n.Exp).Out()...)
		typ := t.UnderlyingType().Apply(t.ExprType(n.Exp))
		rangeable := false
		switch r := typ.(type) {
		case *st.ArrayT, *st.SliceT, *st.GhostSliceT, *st.MapT:
			rangeable = true
		case st.PointerT:
			_, rangeable = r.Elem().(*st.ArrayT)
		case *st.ChannelT:
			rangeable = r.Mod() == st.Recv || r.Mod() == st.Bi
		}
		return append(out, sourcebase.ErrorMessage(n, fmt.Sprintf("type error: got %v but expected rangeable type", typ), !rangeable)...)
	case ast.PParameter:
		return t.IsType(n.GetType()).Out()
	case *ast.PNamedReceiver:
		return t.IsType(n.Typ).Out()
	case *ast.PUnnamedReceiver:
		return t.IsType(n.Typ).Out()
	case *ast.PResult:
		return sourcebase.NoMessages() // children already taken care of
	case *ast.PEmbeddedName:
		return t.IsType(n.Typ).Out()
	case *ast.PEmbeddedPointer:
		return t.IsType(n.Typ).Out()
	case *ast.PExpCompositeVal:
		return t.IsExpr(n.Exp).Out()
	case *ast.PLiteralValue, *ast.PKeyedElement, ast.PCompositeVal:
		return sourcebase.NoMessages() // checked at the composite literal
	case *ast.PClosureDecl:
		return sourcebase.NoMessages() // checked at the PFunctionLit
	case *ast.PMethodImplementationProof:
		validPureCheck := t.wellDefIfPureMethodImplementationProof(n)
		if len(validPureCheck) != 0 {
			return validPureCheck
		}
		entity := t.Entity().Apply(n.Id)
		spec, ok := entity.(*st.MethodSpec)
		if !ok {
			util.Violation(fmt.Sprintf("expected a method signature of an interface, but got %v", entity))
			return nil
		}
		args := make([]st.Type, n.Args.Len())
		for i, arg := range n.Args.Values() {
			args[i] = t.MiscType(arg)
		}
		implSig := st.NewFunctionT(args, t.MiscType(n.Result))
		specSig := t.MemberType(spec)
		matchingSignature := property.FailedProp(func() string {
			// Preserve the source's diagnostic, including its literal "nad".
			return fmt.Sprintf("implementation proof and interface member have a different signature (should be '%v', but is %v nad %v)", specSig, implSig, t.ScalaTypeEquals(implSig, specSig))
		}, !t.IdenticalTypes().Apply(typePair{implSig, specSig}))
		matchingPure := property.FailedProp(func() string {
			return "The pure annotation does not match with the pure annotation of the interface member"
		}, n.IsPure != spec.IsPure())
		_, _, hasMethod := t.TryMethodLikeLookup(t.MiscType(n.Receiver), n.Id)
		receiverHasMethod := property.FailedProp(func() string {
			return fmt.Sprintf("The type %v does not have member %v", n.Receiver.GetType(), n.Id)
		}, !hasMethod)
		rightShape := t.miscImplementationProofShape(n)
		return matchingSignature.And(matchingPure).And(receiverHasMethod).And(rightShape).AsReason(n, func() string {
			return "invalid method of an implementation proof"
		})
	default:
		util.Violation(fmt.Sprintf("unexpected actual miscellaneous node %v", misc))
		return nil
	}
}

// Extracted only to keep the source's rightShape local block readable.
func (t *TypeInfoImpl) miscImplementationProofShape(n *ast.PMethodImplementationProof) property.PropertyResult {
	if !n.Body.IsDefined() {
		return property.FailedProp(func() string { return "A method in an implementation proof must not be abstract" }, true)
	}
	block := n.Body.Get().Second()
	receiver := miscNamedArgument(n.Receiver)
	args := make([]ast.PExpression, 0, n.Args.Len())
	for _, arg := range n.Args.Values() {
		if named := miscNamedArgument(arg); named != nil {
			args = append(args, named)
		}
	}
	if receiver == nil || len(args) != n.Args.Len() {
		return property.FailedProp(func() string { return "Receiver and arguments must be named so that they can be used in a call" }, true)
	}
	expected := ast.NewPInvoke(ast.NewPDot(receiver, n.Id), ast.NewSourceInvokeArgsVectorFromMapped(args), ast.NewSourceAstNone[*ast.PClosureSpecInstance](), false)
	matches := func(invoke *ast.PInvoke) bool { return miscMatchesExpectedInvoke(invoke, expected) }
	if n.IsPure {
		stmts := block.NonEmptyStmts().Values()
		if len(stmts) == 1 {
			if ret, ok := stmts[0].(*ast.PReturn); ok && ret.Exps.Len() == 1 {
				return t.pureImplementationProofHasRightShape(ret.Exps.Values()[0], matches, expected.String())
			}
		}
		return property.SuccessProp() // already checked by validPureCheck
	}
	return t.implementationProofBodyHasRightShape(block, matches, expected.String(), n.Result)
}

func miscNamedArgument(parameter ast.PParameter) *ast.PNamedOperand {
	if ghost, ok := parameter.(*ast.PExplicitGhostParameter); ok {
		parameter = ghost.Actual
	}
	if named, ok := parameter.(*ast.PNamedParameter); ok {
		return ast.NewPNamedOperand(ast.Init(&ast.PIdnUse{Name: named.Id.Name}))
	}
	return nil
}

// Scala case-class equality specialized to the exact expected tree constructed
// above: receiver.method(namedArgs...), without a closure spec or reveal flag.
// Compare identifier constructors and names, not pointer identity or formatting.
func miscMatchesExpectedInvoke(exp ast.PExpression, expected *ast.PInvoke) bool {
	invoke, ok := exp.(*ast.PInvoke)
	if !ok || invoke.Spec.IsDefined() || invoke.Reveal != expected.Reveal || invoke.Args.Len() != expected.Args.Len() {
		return false
	}
	dot, ok := invoke.Base.(*ast.PDot)
	if !ok || dot.Id.Name != expected.Base.(*ast.PDot).Id.Name {
		return false
	}
	matchesName := func(actual ast.PExpressionOrType, want *ast.PNamedOperand) bool {
		named, ok := actual.(*ast.PNamedOperand)
		if !ok {
			return false
		}
		return named.Id.Name == want.Id.Name
	}
	if !matchesName(dot.Base, expected.Base.(*ast.PDot).Base.(*ast.PNamedOperand)) {
		return false
	}
	for i, arg := range invoke.Args.Values() {
		if !matchesName(arg, expected.Args.Values()[i].(*ast.PNamedOperand)) {
			return false
		}
	}
	return true
}

// miscType is the spelling used by the ghost typing mixins.
func (t *TypeInfoImpl) miscType(misc ast.PMisc) st.Type { return t.MiscType(misc) }

// MiscType mirrors `lazy val miscType: Typing[PMisc]`.
func (t *TypeInfoImpl) MiscType(misc ast.PMisc) st.Type {
	wellDef := t.miscWellDefinedness()
	t.lazyMu.Lock()
	if t.miscTyping.miscType.memo == nil {
		t.miscTyping.miscType = CreateTyping("miscType", func(n ast.PMisc) st.Type {
			switch m := n.(type) {
			case ast.PActualMisc:
				return t.actualMiscType(m)
			case ast.PGhostMisc:
				return t.ghostMiscType(m)
			default:
				util.Violation(fmt.Sprintf("unexpected miscellaneous node %v", n))
				return nil
			}
		}, wellDef)
	}
	typing := t.miscTyping.miscType
	t.lazyMu.Unlock()
	return typing.Apply(misc)
}

func (t *TypeInfoImpl) actualMiscType(misc ast.PActualMisc) st.Type {
	switch n := misc.(type) {
	case *ast.PRange:
		typ := t.UnderlyingType().Apply(t.ExprType(n.Exp))
		indexed := func(elem st.Type) st.Type {
			index := st.NewIntT(t.config.TypeBounds().Int)
			return st.NewInternalSingleMulti(index, st.NewInternalTupleT([]st.Type{index, elem}))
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
			return st.NewInternalSingleMulti(r.Key(), st.NewInternalTupleT([]st.Type{r.Key(), r.Elem()}))
		case *st.ChannelT:
			if r.Mod() == st.Recv || r.Mod() == st.Bi {
				return r.Elem()
			}
		}
		util.Violation(fmt.Sprintf("unexpected range type %v", typ))
		return nil
	case ast.PParameter:
		return t.TypeSymbType(n.GetType())
	case *ast.PNamedReceiver:
		return t.TypeSymbType(n.Typ)
	case *ast.PUnnamedReceiver:
		return t.TypeSymbType(n.Typ)
	case *ast.PResult:
		if n.Outs.Len() == 1 {
			return t.MiscType(n.Outs.At(0))
		}
		outs := make([]st.Type, n.Outs.Len())
		for i, out := range n.Outs.Values() {
			outs[i] = t.MiscType(out)
		}
		return st.NewInternalTupleT(outs)
	case *ast.PClosureDecl:
		args := make([]st.Type, n.Args.Len())
		for i, arg := range n.Args.Values() {
			args[i] = t.TypOfMisc(arg)
		}
		return st.NewFunctionT(args, t.MiscType(n.Result))
	case *ast.PEmbeddedName:
		return t.TypeSymbType(n.Typ)
	case *ast.PEmbeddedPointer:
		return st.NewActualPointerT(t.TypeSymbType(n.Typ))
	case *ast.PLiteralValue:
		return t.ExpectedMiscType(n)
	case *ast.PKeyedElement:
		return t.MiscType(n.Exp)
	case *ast.PExpCompositeVal:
		return t.ExprType(n.Exp)
	case *ast.PLitCompositeVal:
		return t.ExpectedMiscType(n)
	case *ast.PMethodImplementationProof:
		return st.UnknownType
	default:
		util.Violation(fmt.Sprintf("unexpected actual miscellaneous node %v", misc))
		return nil
	}
}

func (t *TypeInfoImpl) ExpectedMiscType(misc ast.PShortCircuitMisc) st.Type {
	t.lazyMu.Lock()
	if t.miscTyping.expectedMiscType == nil {
		t.miscTyping.expectedMiscType = sourcebase.AttrWithName[ast.PShortCircuitMisc]("expectedMiscType", t.expectedMiscType)
	}
	attribute := t.miscTyping.expectedMiscType
	t.lazyMu.Unlock()
	return attribute.Apply(misc)
}

func (t *TypeInfoImpl) expectedMiscType(misc ast.PShortCircuitMisc) st.Type {
	parents := t.tree.Parent().Apply(misc)
	if len(parents) != 0 {
		parent := parents[0]
		switch n := misc.(type) {
		case *ast.PLiteralValue:
			switch p := parent.(type) {
			case *ast.PCompositeLit:
				return t.ExpectedCompositeLitType(p)
			case ast.PCompositeVal:
				return t.ExpectedMiscType(p)
			default:
				util.Violation(fmt.Sprintf("found unexpected literal: %v", parent))
				return nil
			}
		case *ast.PKeyedElement:
			if literal, ok := parent.(*ast.PLiteralValue); ok {
				typ := t.UnderlyingType().Apply(t.ExpectedMiscType(literal))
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
				return t.ExpectedMiscType(element)
			}
		}
	}
	util.Violation(fmt.Sprintf("This case should be unreachable, but got %v", misc))
	return nil
}

func (t *TypeInfoImpl) MemberType(member st.TypeMember) st.Type {
	t.lazyMu.Lock()
	if t.miscTyping.memberType == nil {
		t.miscTyping.memberType = sourcebase.AttrWithName[st.TypeMember]("memberType", func(m st.TypeMember) st.Type {
			switch n := m.(type) {
			case st.ActualTypeMember:
				return t.actualMemberType(n)
			case st.GhostTypeMember:
				return t.ghostMemberType(n)
			default:
				util.Violation(fmt.Sprintf("unexpected type member %v", m))
				return nil
			}
		})
	}
	attribute := t.miscTyping.memberType
	t.lazyMu.Unlock()
	return attribute.Apply(member)
}

// ExtendFunctionType adds a type as the first argument type.
func (t *TypeInfoImpl) ExtendFunctionType(functionT *st.FunctionT, base st.Type) st.Type {
	return st.NewFunctionT(append([]st.Type{base}, functionT.Args()...), functionT.Result())
}

// SymbolTable's context interface is intentionally narrower than ExternalTypeInfo.
// These are existing ExternalTypeInfo methods, not invented context services.
type miscMemberContext interface {
	TypOfMisc(ast.PMisc) st.Type
	SymbType(ast.PType) st.Type
}

func (t *TypeInfoImpl) actualMemberType(member st.ActualTypeMember) st.Type {
	switch m := member.(type) {
	case *st.MethodImpl:
		context := m.Context().(miscMemberContext)
		args := make([]st.Type, m.Decl.Args.Len())
		for i, arg := range m.Decl.Args.Values() {
			args[i] = context.TypOfMisc(arg)
		}
		return st.NewFunctionT(args, context.TypOfMisc(m.Decl.Result))
	case *st.MethodSpec:
		context := m.Context().(miscMemberContext)
		args := make([]st.Type, m.Spec.Args.Len())
		for i, arg := range m.Spec.Args.Values() {
			args[i] = context.TypOfMisc(arg)
		}
		return st.NewFunctionT(args, context.TypOfMisc(m.Spec.Result))
	case *st.Field:
		return m.Context().(miscMemberContext).SymbType(m.Decl.Typ)
	case *st.Embbed:
		return m.Context().(miscMemberContext).TypOfMisc(m.Decl.Typ)
	case *st.BuiltInMethod:
		return t.TypOfBuiltInMemberTag(m.Tag())
	default:
		util.Violation(fmt.Sprintf("unexpected actual type member %v", member))
		return nil
	}
}
