// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/IdTyping.scala
// at baa53cceb32035d0edf36bad9f132a92a16d8d06; blob 0875686f440718c3f8ec9f2c868b483f9646d561.
//
// PROVISIONAL: TypeInfoImpl needs an idTyping idTypingAttrs field, and the
// BaseTyping accessors must delegate to idWellDefinedness and labelWellDefinedness.
// The expression/type/misc and ghost attributes and AST printer still need hub
// integration, and SymbolTable's overlapping regular markers need disambiguation.
// Cycle checks use canonical Go symbol-table entries for Scala's Set[Entity];
// Scala structural entity equality is not ported here.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type idTypingAttrs struct {
	idSymType Typing[ast.PIdnNode]
	idType    Typing[ast.PIdnNode]
}

func (t *TypeInfoImpl) idWellDefinedness() WellDefinedness[ast.PIdnNode] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.baseTyping.wellDefID.memo == nil {
		t.baseTyping.wellDefID = CreateWellDefWithValidityMessages(t, "wellDefID", t.wellDefID)
	}
	return t.baseTyping.wellDefID
}

func (t *TypeInfoImpl) wellDefID(id ast.PIdnNode) ValidityMessages {
	entity := t.Entity().Apply(id)
	switch e := entity.(type) {
	case *st.UnknownEntity:
		return ValidityMessagesOf(sourcebase.ErrorMessage(id, "got unknown identifier "+id.String(), true))
	case *st.MultipleEntity:
		return ValidityMessagesOf(sourcebase.ErrorMessage(id, "got duplicate identifier "+id.String(), true))
	case *st.ErrorMsgEntity:
		return ValidityMessagesOf(e.Messages())
	}
	if e, ok := entity.(st.Regular); ok && e.Context() != t {
		return ValidityMessagesOf(sourcebase.NoMessages()) // imported entities are assumed to be well-formed
	}
	switch e := entity.(type) {
	case st.BuiltInEntity:
		return ValidityMessagesOf(sourcebase.NoMessages()) // built-in entities are assumed to be well-formed
	case st.ActualRegular:
		return t.omitMessagesForUseLikeId(id, t.wellDefActualRegular(e, id))
	case st.GhostRegular:
		return t.omitMessagesForUseLikeId(id, t.ghostIDValidity(e, id))
	default:
		util.Violation("untypable")
		return nil
	}
}

// PROVISIONAL: GhostIdTyping currently represents its unsafe result as a synthetic
// message rather than BaseTyping's UnsafeForwardMessage. Normalize that sentinel at
// the boundary; once the ghost method returns ValidityMessages this bridge is unnecessary.
func (t *TypeInfoImpl) ghostIDValidity(entity st.GhostRegular, id ast.PIdnNode) ValidityMessages {
	msgs := t.wellDefGhostRegular(entity, id)
	if len(msgs) == 1 && msgs[0].Subject == nil && msgs[0].Label == "unsafe" && msgs[0].Severity == sourcebase.Error {
		return UnsafeMessage(true)
	}
	return ValidityMessagesOf(msgs)
}

func (t *TypeInfoImpl) omitMessagesForUseLikeId(id ast.PIdnNode, msgs ValidityMessages) ValidityMessages {
	// The definition already reports these messages; preserve invalidity at a use.
	switch n := id.(type) {
	case ast.PUseLikeId:
		return UnsafeMessage(!msgs.Valid())
	case *ast.PIdnUnk:
		if !t.IsDef(n) {
			return UnsafeMessage(!msgs.Valid())
		}
	}
	return msgs
}

func (t *TypeInfoImpl) isNotCyclic(n ast.PNode, visited map[*st.SingleConstant]struct{}) ValidityMessages {
	if t.hasCyclicID(n, visited) {
		return ValidityMessagesOf(sourcebase.ErrorMessage(n, "got cyclic structure starting at "+n.String(), true))
	}
	return ValidityMessagesOf(sourcebase.NoMessages())
}

// Only the validity of each recursive call is used by the source. Keep the
// recorded entities local to the current path (Scala adds to an immutable set).
func (t *TypeInfoImpl) hasCyclicID(n ast.PNode, visited map[*st.SingleConstant]struct{}) bool {
	if id, ok := n.(ast.PIdnNode); ok {
		constant, ok := t.Entity().Apply(id).(*st.SingleConstant)
		if !ok {
			return false
		}
		if _, seen := visited[constant]; seen {
			return true
		}
		// Imports cannot point back to this package, so don't follow their constants.
		if constant.Context() != t {
			return false
		}
		visited[constant] = struct{}{}
		defer delete(visited, constant)
		return t.hasCyclicID(constant.Exp, visited)
	}
	for _, child := range t.Children(n) {
		if t.hasCyclicID(child, visited) {
			return true
		}
	}
	return false
}

func (t *TypeInfoImpl) labelWellDefinedness() WellDefinedness[ast.PLabelNode] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.baseTyping.wellDefLabel.memo == nil {
		t.baseTyping.wellDefLabel = CreateWellDef(t, "wellDefLabel", t.wellDefLabel)
	}
	return t.baseTyping.wellDefLabel
}

func (t *TypeInfoImpl) wellDefLabel(id ast.PLabelNode) []sourcebase.Message {
	switch t.Label().Apply(id).(type) {
	case *st.UnknownEntity:
		return sourcebase.ErrorMessage(id, "got unknown label "+id.String(), true)
	case *st.MultipleEntity:
		return sourcebase.ErrorMessage(id, "got duplicate label "+id.String(), true)
	default:
		return sourcebase.NoMessages()
	}
}

func (t *TypeInfoImpl) wellDefActualRegular(entity st.ActualRegular, id ast.PIdnNode) ValidityMessages {
	switch e := entity.(type) {
	case *st.SingleConstant:
		cyclicMsg := t.isNotCyclic(e.Exp, map[*st.SingleConstant]struct{}{e: {}})
		if !cyclicMsg.Valid() {
			return cyclicMsg
		}
		return UnsafeMessage(!(t.validIDTypeOption(e.Opt) || t.validSingleIDExpr(e.Exp)))
	case *st.SingleLocalVariable:
		return UnsafeMessage(!(t.validIDTypeOption(e.Opt()) || t.validSingleIDExprOption(e.Exp())))
	case *st.MultiLocalVariable:
		return UnsafeMessage(!t.validMultiIDExpr(e.Exp, e.Idx))
	case *st.GlobalVariable:
		if e.IsSingleModeDecl {
			return UnsafeMessage(!(t.validIDTypeOption(e.TypOpt) || t.validSingleIDExprOption(e.ExpOpt)))
		}
		return UnsafeMessage(e.ExpOpt.IsDefined() && !t.validMultiIDExpr(e.ExpOpt.Get(), e.Idx))
	case *st.Function:
		return UnsafeMessage(!t.validIDSignature(e.Args(), e.Result()))
	case *st.Closure:
		return UnsafeMessage(!t.validIDSignature(e.Args(), e.Result()))
	case *st.NamedType:
		return ValidityMessagesOf(sourcebase.NoMessages())
	case *st.TypeAlias:
		return UnsafeMessage(!t.WellDefAndType().Valid(e.Decl.Right))
	case *st.InParameter:
		return UnsafeMessage(!t.WellDefAndType().Valid(e.Decl.Typ))
	case *st.ReceiverParameter:
		return UnsafeMessage(!t.WellDefAndType().Valid(e.Decl.Typ))
	case *st.OutParameter:
		return UnsafeMessage(!t.WellDefAndType().Valid(e.Decl.Typ))
	case *st.TypeSwitchVariable:
		if typ, ok := t.idTypeSwitchConstraint(id); ok {
			return UnsafeMessage(!t.WellDefAndType().Valid(typ))
		}
		return UnsafeMessage(!t.WellDefAndExpr().Valid(e.Decl.Exp))
	case *st.RangeVariable:
		return UnsafeMessage(!validIDTupleIndex(t.MiscType(e.Exp), e.Idx))
	case *st.RangeEnumerateVariable:
		return ValidityMessagesOf(sourcebase.NoMessages())
	case *st.Field:
		return UnsafeMessage(!t.WellDefAndType().Valid(e.Decl.Typ))
	case *st.Embbed:
		return UnsafeMessage(!t.WellDefMisc().Valid(e.Decl.Typ))
	case *st.MethodImpl, *st.MethodSpec, *st.Import, *st.Wildcard:
		return ValidityMessagesOf(sourcebase.NoMessages())
	default:
		util.Violation("untypable")
		return nil
	}
}

func (t *TypeInfoImpl) validIDTypeOption(typ ast.SourceAstOption[ast.PType]) bool {
	return typ.IsDefined() && t.WellDefAndType().Valid(typ.Get())
}

func (t *TypeInfoImpl) validSingleIDExprOption(exp ast.SourceAstOption[ast.PExpression]) bool {
	return exp.IsDefined() && t.validSingleIDExpr(exp.Get())
}

func (t *TypeInfoImpl) validSingleIDExpr(exp ast.PExpression) bool {
	if !t.WellDefAndExpr().Valid(exp) {
		return false
	}
	_, ok := st.Single.Unapply(t.ExprType(exp))
	return ok
}

func (t *TypeInfoImpl) validMultiIDExpr(exp ast.PExpression, idx int) bool {
	if !t.WellDefAndExpr().Valid(exp) {
		return false
	}
	return validIDTupleIndex(t.ExprType(exp), idx)
}

func (t *TypeInfoImpl) validIDSignature(args []ast.PParameter, result *ast.PResult) bool {
	for _, arg := range args {
		if !t.WellDefMisc().Valid(arg) {
			return false
		}
	}
	return t.MiscType(result) != st.UnknownType
}

func (t *TypeInfoImpl) idTypeSwitchConstraint(id ast.PIdnNode) (ast.PType, bool) {
	constraints := t.TypeSwitchConstraints(id)
	if constraints.Len() != 1 {
		return nil, false
	}
	typ, ok := constraints.At(0).(ast.PType)
	return typ, ok
}

func (t *TypeInfoImpl) IdSymType(id ast.PIdnNode) st.Type {
	wellDef := t.idWellDefinedness()
	t.lazyMu.Lock()
	if t.idTyping.idSymType.memo == nil {
		t.idTyping.idSymType = CreateTyping("idSymType", t.inferIdSymType, wellDef)
	}
	typing := t.idTyping.idSymType
	t.lazyMu.Unlock()
	return typing.Apply(id)
}

func (t *TypeInfoImpl) inferIdSymType(id ast.PIdnNode) st.Type {
	switch e := t.Entity().Apply(id).(type) {
	case *st.NamedType:
		return e.Context().(interface{ DeclaredSymbType(ast.PTypeDecl) *st.DeclaredT }).DeclaredSymbType(e.Decl)
	case *st.TypeAlias:
		return e.Context().(idTypingContext).SymbType(e.Decl.Right)
	case *st.Import:
		return st.NewImportT(e.Decl, ast.DefaultPrettyPrinter)
	case *st.AdtClause:
		// An ADT clause has a name but is not a NamedType.
		return e.Context().(interface{ AdtClauseSymbType(*ast.PAdtClause) *st.AdtClauseT }).AdtClauseSymbType(e.Decl)
	case *st.BuiltInType:
		return e.Tag().(st.BuiltInTypeTag).Typ()
	default:
		util.Violation("expected type, but got " + id.String())
		return nil
	}
}

func (t *TypeInfoImpl) IdType(id ast.PIdnNode) st.Type {
	wellDef := t.idWellDefinedness()
	t.lazyMu.Lock()
	if t.idTyping.idType.memo == nil {
		t.idTyping.idType = CreateTyping("idType", t.inferIdType, wellDef)
	}
	typing := t.idTyping.idType
	t.lazyMu.Unlock()
	return typing.Apply(id)
}

func (t *TypeInfoImpl) inferIdType(id ast.PIdnNode) st.Type {
	switch e := t.Entity().Apply(id).(type) {
	case st.ActualRegular:
		return t.actualEntityType(e, id)
	case st.GhostRegular:
		return t.ghostEntityType(e, id)
	default:
		util.Violation("untypable")
		return nil
	}
}

// SymbolTable's context interface is narrower than ExternalTypeInfo. These are
// existing ExternalTypeInfo operations, used in the declaring context.
type idTypingContext interface {
	SymbType(ast.PType) st.Type
	TypOfExpr(ast.PExpression) st.Type
	TypOfMisc(ast.PMisc) st.Type
}

func (t *TypeInfoImpl) actualEntityType(entity st.ActualRegular, id ast.PIdnNode) st.Type {
	switch e := entity.(type) {
	case *st.SingleConstant:
		ctx := e.Context().(idTypingContext)
		if e.Opt.IsDefined() {
			return ctx.SymbType(e.Opt.Get())
		}
		return idSingleType(ctx.TypOfExpr(e.Exp))
	case *st.SingleLocalVariable:
		ctx := e.Context().(idTypingContext)
		if opt := e.Opt(); opt.IsDefined() {
			return ctx.SymbType(opt.Get())
		}
		return idSingleType(ctx.TypOfExpr(idRequiredExpression(e.Exp())))
	case *st.MultiLocalVariable:
		return idTupleEntry(e.Context().(idTypingContext).TypOfExpr(e.Exp), e.Idx)
	case *st.GlobalVariable:
		ctx := e.Context().(idTypingContext)
		if e.TypOpt.IsDefined() {
			return ctx.SymbType(e.TypOpt.Get())
		}
		typ := ctx.TypOfExpr(idRequiredExpression(e.ExpOpt))
		if e.IsSingleModeDecl {
			return idSingleType(typ)
		}
		return idTupleEntry(typ, e.Idx)
	case *st.Function:
		return idFunctionType(e.Context().(idTypingContext), e.Args(), e.Result())
	case *st.Closure:
		return idFunctionType(e.Context().(idTypingContext), e.Args(), e.Result())
	case *st.MethodSpec:
		// This case is only used inside an interface; the receiver is implicit.
		return idFunctionType(e.Context().(idTypingContext), e.Spec.Args.Values(), e.Spec.Result)
	case *st.BuiltInFunction:
		return t.TypOfBuiltInMemberTag(e.Tag())
	case *st.BuiltInType:
		return e.Tag().(st.BuiltInTypeTag).Typ()
	case *st.NamedType:
		return st.SortT
	case *st.TypeAlias:
		return e.Context().(idTypingContext).SymbType(e.Decl.Right)
	case *st.InParameter:
		return e.Context().(idTypingContext).SymbType(e.Decl.Typ)
	case *st.ReceiverParameter:
		return e.Context().(idTypingContext).SymbType(e.Decl.Typ)
	case *st.OutParameter:
		return e.Context().(idTypingContext).SymbType(e.Decl.Typ)
	case *st.TypeSwitchVariable:
		ctx := e.Context().(idTypingContext)
		if typ, ok := t.idTypeSwitchConstraint(id); ok {
			return ctx.SymbType(typ)
		}
		return ctx.TypOfExpr(e.Decl.Exp)
	case *st.RangeVariable:
		return idTupleEntry(e.Context().(idTypingContext).TypOfMisc(e.Exp), e.Idx)
	case *st.RangeEnumerateVariable:
		return t.RangeEnumeratorType(t.UnderlyingType().Apply(e.Context().(idTypingContext).TypOfExpr(e.Exp.Exp)))
	case *st.Field:
		return e.Context().(idTypingContext).SymbType(e.Decl.Typ)
	case *st.Embbed:
		return e.Context().(idTypingContext).TypOfMisc(e.Decl.Typ)
	case *st.Import:
		return st.NewImportT(e.Decl, ast.DefaultPrettyPrinter)
	case *st.Wildcard:
		return t.GetWildcardType(e.Decl)
	default:
		util.Violation(fmt.Sprintf("untypable: %v", entity))
		return nil
	}
}

func idFunctionType(ctx idTypingContext, args []ast.PParameter, result *ast.PResult) *st.FunctionT {
	params := make([]st.Type, len(args))
	for idx, arg := range args {
		params[idx] = ctx.TypOfMisc(arg)
	}
	return st.NewFunctionT(params, ctx.TypOfMisc(result))
}

func idRequiredExpression(exp ast.SourceAstOption[ast.PExpression]) ast.PExpression {
	return exp.Get()
}

func idSingleType(typ st.Type) st.Type {
	if single, ok := st.Single.Unapply(typ); ok {
		return single
	}
	util.Violation(fmt.Sprintf("expected single Type but got %v", typ))
	return nil
}

func idAssignedTuple(typ st.Type) ([]st.Type, bool) {
	assigned, ok := st.Assign.Unapply(typ)
	if ok {
		if tuple, ok := assigned.(*st.InternalTupleT); ok {
			return tuple.Ts(), true
		}
	}
	return nil, false
}

func validIDTupleIndex(typ st.Type, idx int) bool {
	entries, ok := idAssignedTuple(typ)
	return ok && idx < len(entries)
}

func idTupleEntry(typ st.Type, idx int) st.Type {
	if entries, ok := idAssignedTuple(typ); ok && idx < len(entries) {
		return entries[idx]
	}
	util.Violation(fmt.Sprintf("expected tuple but got %v", typ))
	return nil
}

// GetBlankAssigneeType gets the type of a blank identifier in the left list.
func (t *TypeInfoImpl) GetBlankAssigneeType(n ast.PNode, left []ast.PNode, right []ast.PExpression) st.Type {
	pos := blankAssigneeIndex(n, left)
	switch property.StrictAssignMode(len(left), len(right)) {
	case property.Single:
		return t.ExprType(right[pos])
	case property.Multi:
		var entries []st.Type
		switch typ := t.ExprType(right[0]).(type) {
		case *st.InternalTupleT:
			entries = typ.Ts()
		case *st.InternalSingleMulti:
			entries = typ.Mul().Ts()
		}
		if pos < len(entries) {
			return entries[pos]
		}
		// A non-tuple in multi mode or a missing entry cannot be typed.
		return st.UnknownType
	case property.Error, property.Variadic:
		util.Violation("ill formed assignment")
	}
	panic("unmatched assignment mode")
}

func (t *TypeInfoImpl) GetBlankAssigneeTypeRange(n ast.PNode, left []ast.PNode, r *ast.PRange) st.Type {
	pos := blankAssigneeIndex(n, left)
	underlying := t.UnderlyingType().Apply(t.ExprType(r.Exp))
	if ch, ok := underlying.(*st.ChannelT); ok && (ch.Mod() == st.Recv || ch.Mod() == st.Bi) {
		return ch.Elem()
	}
	return t.MiscType(r).(*st.InternalSingleMulti).Mul().Ts()[pos]
}

func blankAssigneeIndex(n ast.PNode, left []ast.PNode) int {
	switch n.(type) {
	case ast.PIdnNode, *ast.PBlankIdentifier:
	default:
		panic("require failed: expected identifier or blank identifier")
	}
	for idx, lhs := range left {
		// Go's AST node pointers preserve the source's reference equality (eq).
		if n == lhs {
			return idx
		}
	}
	util.Violation("did not find expression corresponding to " + n.String())
	return -1
}

func (t *TypeInfoImpl) GetWildcardType(w *ast.PWildcard) st.Type {
	parents := t.tree.Parent().Apply(w)
	if len(parents) == 1 {
		switch p := parents[0].(type) {
		case *ast.PShortVarDecl:
			return t.GetBlankAssigneeType(w, idTypingNodes(p.Left.Values()), p.Right.Values())
		case *ast.PVarDecl:
			if p.Typ.IsDefined() {
				return t.SymbType(p.Typ.Get())
			}
			return t.GetBlankAssigneeType(w, idTypingNodes(p.Left.Values()), p.Right.Values())
		case *ast.PConstSpec:
			if p.Typ.IsDefined() {
				return t.SymbType(p.Typ.Get())
			}
			return t.GetBlankAssigneeType(w, idTypingNodes(p.Left.Values()), p.Right.Values())
		case *ast.PShortForRange:
			return t.GetBlankAssigneeTypeRange(w, idTypingNodes(p.Shorts.Values()), p.Range)
		case *ast.PRange:
			if w == p.Enumerated {
				return t.RangeEnumeratorType(t.UnderlyingType().Apply(t.ExprType(p.Exp)))
			}
			util.Violation("did not find expression corresponding to " + w.String())
		}
	}
	panic("wildcard typing not implemented for this parent") // Scala ???
}

func idTypingNodes[N ast.PNode](ids []N) []ast.PNode {
	nodes := make([]ast.PNode, len(ids))
	for i, id := range ids {
		nodes[i] = id
	}
	return nodes
}

func (t *TypeInfoImpl) RangeEnumeratorType(typ st.Type) st.Type {
	switch ty := typ.(type) {
	case *st.SliceT, *st.ArrayT:
		return st.NewIntT(t.config.TypeBounds().Int)
	case *st.MapT:
		return st.NewSetT(ty.Key())
	default:
		util.Violation(fmt.Sprintf("type %v is not supported for range", typ))
		return nil
	}
}
