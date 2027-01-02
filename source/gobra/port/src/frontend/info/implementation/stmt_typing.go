// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/StmtTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/theory"
	"gobra-direct/util"
)

// stmtWellDefinedness is StmtTyping's lazy wellDefStmt attribute; BaseTyping exposes it.
func (t *TypeInfoImpl) stmtWellDefinedness() WellDefinedness[ast.PStatement] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.baseTyping.wellDefStmt.memo == nil {
		t.baseTyping.wellDefStmt = CreateWellDef(t, "wellDefStmt", func(stmt ast.PStatement) []sourcebase.Message {
			switch n := stmt.(type) {
			case ast.PActualStatement:
				return t.wellDefActualStmt(n)
			case ast.PGhostStatement:
				return t.wellDefGhostStmt(n)
			default:
				panic(fmt.Sprintf("%v was not handled", stmt))
			}
		})
	}
	return t.baseTyping.wellDefStmt
}

// The parent-pair extractor in Scala can express a PExprSwitchCase branch even though
// PExprSwitchCase is not a PStatement. Widen the switch input, not the attribute's domain.
func (t *TypeInfoImpl) wellDefActualStmt(stmt ast.PNode) []sourcebase.Message {
	var out []sourcebase.Message
	err := sourcebase.ErrorMessage
	assigned := t.AssignableTo
	multi := t.MultiAssignableTo
	mayInit := t.IsEnclosingMayInit
	executable := &property.Executability{Resolve: t.Resolve}
	pointsTo := &property.PointsTo{Entity: t.Entity().Apply}
	allData := func(ids []ast.PUnkLikeId) bool {
		return stmtAll(ids, func(id ast.PUnkLikeId) bool { return pointsTo.PointsToData().Apply(id) })
	}
	declaration := func(node ast.PNode, typ ast.SourceAstOption[ast.PType], right []ast.PExpression, left []ast.PDefLikeId) []sourcebase.Message {
		init := mayInit(node)
		msgs := t.stmtExprMessages(right)
		input := declarableTriple{Right: stmtMap(right, t.ExprType), HasOpt: typ.IsDefined(), MayInit: init}
		if typ.IsDefined() {
			input.Opt = t.TypeSymbType(typ.Get())
		}
		input.Left = stmtMap(left, func(id ast.PDefLikeId) st.Type { return t.IdType(id) })
		return append(msgs, t.DeclarableTo().Errors(input, node)...)
	}

	switch n := stmt.(type) {
	case *ast.PConstDecl:
		for _, spec := range n.Specs.Values() {
			out = append(out, declaration(spec, spec.Typ, spec.Right.Values(), spec.Left.Values())...)
		}
		return out
	case *ast.PVarDecl:
		if t.IsGlobalVarDeclaration(n) { // MemberTyping checks global declarations.
			return nil
		}
		return declaration(n, n.Typ, n.Right.Values(), n.Left.Values())
	case ast.PTypeDecl:
		var rhs ast.PType
		var name *ast.PIdnDef
		switch d := n.(type) {
		case *ast.PTypeDef:
			rhs, name = d.Right, d.Left
		case *ast.PTypeAlias:
			rhs, name = d.Right, d.Left
		default:
			panic("unknown type declaration")
		}
		out = t.IsType(rhs).Out()
		switch s := rhs.(type) {
		case *ast.PStructType:
			out = append(out, err(n, "invalid recursive type "+name.Name, t.CyclicStructDef(s, name))...)
		case *ast.PInterfaceType:
			for _, m := range s.MethSpecs.Values() {
				out = append(out, err(m, "Interface method signatures cannot be opaque.", m.Spec.IsOpaque)...)
			}
			out = append(out, err(n, "invalid recursive type "+name.Name, t.CyclicInterfaceDef(s, name))...)
		}
		return out
	case *ast.PExpressionStmt:
		return append(t.IsExpr(n.Exp).Out(), executable.IsExecutable().Errors(n.Exp, n)...)
	case *ast.PSendStmt:
		init := mayInit(n)
		out = append(t.IsExpr(n.Channel).Out(), t.IsExpr(n.Msg).Out()...)
		ch, msg := t.ExprType(n.Channel), t.ExprType(n.Msg)
		if c, ok := ch.(*st.ChannelT); ok && (c.Mod() == st.Bi || c.Mod() == st.Send) {
			return append(out, assigned().Errors(assignTriple{msg, c.Elem(), init}, n)...)
		}
		return append(out, err(n, fmt.Sprintf("type error: got %v but expected send-permitting channel", ch), true)...)
	case *ast.PAssignment:
		init := mayInit(n)
		out = t.stmtExprMessages(n.Right.Values())
		for _, a := range n.Left.Values() {
			out = append(out, t.IsExpr(a).Out()...)
		}
		for _, a := range n.Left.Values() {
			out = append(out, t.Assignable().Errors(a, a)...)
		}
		return append(out, multi().Errors(multiAssignTriple{stmtMap(n.Right.Values(), t.ExprType), t.stmtAssigneeTypes(n.Left.Values()), init}, n)...)
	case *ast.PAssignmentWithOp:
		init := mayInit(n)
		out = append(t.IsExpr(n.Right).Out(), t.IsExpr(n.Left).Out()...)
		out = append(out, t.Assignable().Errors(n.Left, n)...)
		out = append(out, t.CompatibleWithAssOp().Errors(assOpPair{t.ExprType(n.Left), n.Op}, n)...)
		rhs := t.ExprType(n.Right)
		var target st.Type
		switch n.Op.(type) {
		case *ast.PShiftLeftOp, *ast.PShiftRightOp:
			target = t.UntypedIntConst()
		default:
			target = t.ExprType(n.Left)
		}
		return append(out, assigned().Errors(assignTriple{rhs, target, init}, n)...)
	case *ast.PShortVarDecl:
		init := mayInit(n)
		// As in Scala, this does not yet check that at least one variable is new.
		if !allData(n.Left.Values()) {
			return err(n, "at least one assignee in "+stmtVector(n.Left.Values())+" points to a type", true)
		}
		out = t.stmtExprMessages(n.Right.Values())
		return append(out, multi().Errors(multiAssignTriple{stmtMap(n.Right.Values(), t.ExprType), t.stmtShortIDTypes(n.Left.Values()), init}, n)...)
	case *ast.PLabeledStmt:
		return nil
	case *ast.PIfStmt:
		for _, clause := range n.Ifs.Values() {
			out = append(out, t.IsExpr(clause.Condition).Out()...)
			out = append(out, assigned().Errors(assignTriple{t.ExprType(clause.Condition), st.BooleanT, mayInit(clause)}, clause)...)
		}
		return out
	case *ast.PExprSwitchStmt:
		out = err(n, "found more than one default case", n.Dflt.Len() > 1)
		out = append(out, t.IsExpr(n.Exp).Out()...)
		return append(out, t.ComparableType().Errors(t.ExprType(n.Exp), n)...)
	case *ast.PExprSwitchCase:
		if parents := t.tree.Parent().Apply(n); len(parents) != 0 {
			if sw, ok := parents[0].(*ast.PExprSwitchStmt); ok {
				for _, e := range n.Left.Values() {
					out = append(out, t.IsExpr(e).Out()...)
					out = append(out, t.ComparableTypes().Errors(typePair{t.ExprType(e), t.ExprType(sw.Exp)}, n)...)
				}
				return out
			}
		}
	case *ast.PTypeSwitchStmt:
		out = err(n, "found more than one default case", n.Dflt.Len() > 1)
		out = append(out, t.IsExpr(n.Exp).Out()...)
		et := t.ExprType(n.Exp)
		_, isInterface := t.UnderlyingType().Apply(et).(*st.InterfaceT)
		out = append(out, err(n, fmt.Sprintf("type error: got %v but expected underlying interface type", et), !isInterface)...)
		expTyp := t.ExprOrTypeType(n.Exp)
		var latter []sourcebase.Message
		for _, c := range n.Cases.Values() {
			for _, x := range c.Left.Values() {
				switch x := x.(type) {
				case ast.PType:
					latter = append(latter, t.Implements(t.TypeSymbType(x), expTyp).AsReason(x, func() string {
						return fmt.Sprintf("impossible type switch case: %v (type %v) cannot have dynamic type %v", n.Exp, expTyp, x)
					})...)
				case ast.PExpression:
					_, isNil := x.(*ast.PNilLit)
					latter = append(latter, err(x, fmt.Sprintf("%v is not valid in type switch clauses", x), !isNil)...)
				}
			}
		}
		if len(out) == 0 {
			return latter
		}
		return out
	case *ast.PForStmt:
		var termination []sourcebase.Message
		if t.IsEnclosingGhost().Apply(n) {
			var measures []ast.PTerminationMeasure
			if n.Spec.TerminationMeasure.IsDefined() {
				measures = append(measures, n.Spec.TerminationMeasure.Get())
			}
			termination = t.guaranteedTerminationErrors(n, measures, "Loops occurring in ghost context must terminate")
		}
		out = t.IsExpr(n.Cond).Out()
		out = append(out, t.ComparableTypes().Errors(typePair{t.ExprType(n.Cond), st.BooleanT}, n)...)
		return append(out, termination...)
	case *ast.PShortForRange:
		init := mayInit(n)
		r := n.Range
		switch typ := t.UnderlyingType().Apply(t.ExprType(r.Exp)).(type) {
		case *st.ArrayT, *st.SliceT:
			out = multi().Errors(multiAssignTriple{[]st.Type{t.MiscType(r)}, t.stmtShortIDTypes(n.Shorts.Values()), init}, r)
			return append(out, assigned().Errors(assignTriple{t.MiscType(r), t.IdType(r.Enumerated), init}, r)...)
		case *st.MapT:
			out = multi().Errors(multiAssignTriple{[]st.Type{t.MiscType(r)}, t.stmtShortIDTypes(n.Shorts.Values()), init}, r)
			return append(out, assigned().Errors(assignTriple{st.NewSetT(typ.Key()), t.IdType(r.Enumerated), init}, r)...)
		default:
			return err(r, fmt.Sprintf("range not supported for type %v", typ), true)
		}
	case *ast.PAssForRange:
		init := mayInit(n)
		r := n.Range
		switch typ := t.UnderlyingType().Apply(t.ExprType(r.Exp)).(type) {
		case *st.ArrayT, *st.SliceT, *st.MapT:
			return multi().Errors(multiAssignTriple{[]st.Type{t.MiscType(r)}, t.stmtAssigneeTypes(n.Ass.Values()), init}, r)
		default:
			return err(r, fmt.Sprintf("range not supported for type %v", typ), true)
		}
	case *ast.PGoStmt:
		return append(t.IsExpr(n.Exp).Out(), executable.IsExecutable().Errors(n.Exp, n)...)
	case *ast.PSelectStmt:
		init := mayInit(n)
		for _, rec := range n.ARec.Values() {
			for _, a := range rec.Ass.Values() {
				out = append(out, t.IsExpr(a).Out()...)
			}
			out = append(out, multi().Errors(multiAssignTriple{[]st.Type{t.ExprType(rec.Recv)}, t.stmtAssigneeTypes(rec.Ass.Values()), init}, rec)...)
			for _, a := range rec.Ass.Values() {
				out = append(out, t.Assignable().Errors(a, a)...)
			}
		}
		for _, rec := range n.SRec.Values() {
			if stmtAll(rec.Shorts.Values(), func(id *ast.PIdnUnk) bool { return pointsTo.PointsToData().Apply(id) }) {
				left := stmtMap(rec.Shorts.Values(), func(id *ast.PIdnUnk) st.Type { return t.IdType(id) })
				out = append(out, multi().Errors(multiAssignTriple{[]st.Type{t.ExprType(rec.Recv)}, left, init}, rec)...)
			} else {
				out = append(out, err(n, "at least one assignee in "+stmtVector(rec.Shorts.Values())+" points to a type", true)...)
			}
		}
		return out
	case *ast.PReturn:
		init := mayInit(n)
		// An unstructured jump would skip the region's closing exhale.
		out = err(n, "return is not allowed inside a critical region.", t.IsEnclosingCritical().Apply(n))
		out = append(out, t.stmtExprMessages(n.Exps.Values())...)
		if n.Exps.Len() == 0 {
			return out
		}
		if _, inProof := t.TryEnclosingClosureImplementationProof().Apply(n)(); !inProof {
			root, ok := t.TryEnclosingCodeRootWithResult().Apply(n)()
			if !ok {
				return err(n, "Statement does not root in a CodeRoot", true)
			}
			for _, p := range root.GetResult().Outs.Values() {
				if !t.WellDefMisc().Valid(p) {
					return err(n, "return cannot be checked because the enclosing signature is incorrect", true)
				}
			}
		}
		right := stmtMap(n.Exps.Values(), t.ExprType)
		left := stmtMap(t.ReturnParamsAndTypes(n), func(p ReturnParamAndType) st.Type { return p.Type })
		return append(out, multi().Errors(multiAssignTriple{right, left, init}, n)...)
	case *ast.PDeferStmt:
		switch exp := n.Exp.(type) {
		case ast.PExpression:
			return append(t.IsExpr(exp).Out(), executable.IsExecutable().Errors(exp, n)...)
		case *ast.PUnfold, *ast.PFold:
			return nil
		}
	case *ast.PBlock, *ast.PSeq:
		return nil
	case *ast.POutline:
		var invalid []sourcebase.Message
		for _, child := range t.allChildren(n) {
			switch child := child.(type) {
			case *ast.POld, *ast.PLabeledOld:
				invalid = append(invalid, err(child, "outline statements must not contain old expressions, use a before expression instead.", true)...)
			case *ast.PDeferStmt:
				invalid = append(invalid, err(child, "Currently, outline statements are not allowed to contain defer statements.", true)...)
			case *ast.PReturn:
				invalid = append(invalid, err(child, "outline statements must not contain return statements.", true)...)
			}
		}
		out = err(n, "pure outline statements are not supported.", n.Spec.IsPure)
		out = append(out, err(n, "outline statements cannot be marked as atomic.", n.Spec.IsAtomic)...)
		out = append(out, err(n, "outline statements cannot be marked with 'opensInvariants'.", n.Spec.OpensInvs)...)
		out = append(out, err(n, "Opaque outline statements are not supported.", n.Spec.IsOpaque)...)
		return append(out, invalid...)
	case *ast.PCritical:
		return t.wellDefCriticalStmt(n)
	case *ast.PEmptyStmt:
		return nil
	case *ast.PGoto:
		// Like Scala's ???, goto is deliberately unsupported; supporting it would require
		// rejecting jumps out of critical regions so their closing exhale is not skipped.
		panic("goto is not implemented")
	case *ast.PBreak:
		return t.wellDefLoopJump(n, n.Label, "break")
	case *ast.PContinue:
		return t.wellDefLoopJump(n, n.Label, "continue")
	case *ast.PClosureImplProof:
		return t.wellDefClosureImplProof(n)
	}
	util.Violation(fmt.Sprintf("%v was not handled", stmt))
	return nil
}

func (t *TypeInfoImpl) stmtExprMessages(es []ast.PExpression) []sourcebase.Message {
	var out []sourcebase.Message
	for _, e := range es {
		out = append(out, t.IsExpr(e).Out()...)
	}
	return out
}

func (t *TypeInfoImpl) stmtAssigneeTypes(es []ast.PAssignee) []st.Type {
	return stmtMap(es, func(e ast.PAssignee) st.Type { return t.ExprType(e) })
}

func (t *TypeInfoImpl) stmtShortIDTypes(ids []ast.PUnkLikeId) []st.Type {
	return stmtMap(ids, func(id ast.PUnkLikeId) st.Type { return t.IdType(id) })
}

func stmtMap[A, B any](xs []A, f func(A) B) []B {
	out := make([]B, len(xs))
	for i, x := range xs {
		out[i] = f(x)
	}
	return out
}

func stmtAll[A any](xs []A, pred func(A) bool) bool {
	for _, x := range xs {
		if !pred(x) {
			return false
		}
	}
	return true
}

func stmtVector[A any](xs []A) string {
	parts := stmtMap(xs, func(x A) string { return fmt.Sprint(x) })
	return "Vector(" + strings.Join(parts, ", ") + ")"
}

func (t *TypeInfoImpl) wellDefCriticalStmt(n *ast.PCritical) []sourcebase.Message {
	validArgAtomicFuncCall := func(e ast.PExpression) bool {
		if t.IsExprGhost(e) {
			return true
		}
		switch e := e.(type) {
		case *ast.PIntLit, *ast.PFloatLit, *ast.PStringLit, *ast.PNilLit:
			return true
		case *ast.PNamedOperand:
			return t.Addressability(e) == theory.Exclusive
		case *ast.PDot:
			if t.Addressability(e) != theory.Exclusive {
				return false
			}
			switch e.Base.(type) {
			case ast.PType, *ast.PNamedOperand:
				return true
			}
		}
		return false
	}
	nonGhostAtomicFuncCall := func(i *ast.PInvoke) bool {
		p, _ := t.Resolve(i.Base)
		switch p := p.(type) {
		case *ap.Function:
			isGhost, isAtomic := p.Symb.Ghost(), p.Symb.Decl.Spec.IsAtomic
			argsAreFine := stmtAll(i.Args.Values(), validArgAtomicFuncCall)
			return !isGhost && isAtomic && argsAreFine
		case *ap.ReceivedMethod:
			spec := stmtMethodSpec(p.Symb)
			isGhost, isAtomic := p.Symb.Ghost(), spec.IsAtomic
			recvIsFine := validArgAtomicFuncCall(i.Base.(*ast.PDot).Base.(ast.PExpression))
			argsAreFine := stmtAll(i.Args.Values(), validArgAtomicFuncCall)
			return !isGhost && isAtomic && recvIsFine && argsAreFine
		default:
			return false
		}
	}
	isAtomicCall := func(e ast.PExpression) bool {
		call, ok := e.(*ast.PInvoke)
		return ok && nonGhostAtomicFuncCall(call)
	}
	var notGhostAtomicOp func(ast.PStatement) bool
	notGhostAtomicOp = func(s ast.PStatement) bool {
		switch s := s.(type) {
		case *ast.PExpressionStmt:
			return isAtomicCall(s.Exp)
		case *ast.PAssignment:
			leftOK := stmtAll(s.Left.Values(), func(a ast.PAssignee) bool {
				switch a := a.(type) {
				case *ast.PNamedOperand:
					return t.Addressability(a) == theory.Exclusive
				case *ast.PBlankIdentifier:
					return true
				default:
					return false
				}
			})
			return leftOK && s.Right.Len() == 1 && isAtomicCall(s.Right.At(0))
		case *ast.PLabeledStmt:
			return notGhostAtomicOp(s.Stmt)
		case *ast.PShortVarDecl:
			leftOK := stmtAll(s.Left.Values(), func(id ast.PUnkLikeId) bool { return t.AddressableVar(id) == theory.Exclusive })
			return leftOK && s.Right.Len() == 1 && isAtomicCall(s.Right.At(0))
		case *ast.PCritical:
			for _, child := range s.Stmts.Values() {
				if notGhostAtomicOp(child) {
					return true
				}
			}
		}
		return false
	}

	m, _ := t.TryEnclosingFunctionOrMethod().Apply(n)()
	var spec *ast.PFunctionSpec
	var inGhost bool
	switch m := m.(type) {
	case *ast.PFunctionDecl:
		inGhost, spec = t.IsEnclosingGhost().Apply(m), m.Spec
	case *ast.PMethodDecl:
		inGhost, spec = t.IsEnclosingGhost().Apply(m), m.Spec
	default:
		util.Violation("Unexpected case reached")
	}

	// Ghost statements and jumps are not part of the partition: jumps are rejected at
	// the point of the jump, not again by the critical region.
	var nonGhostStmts, atomicOps, invalid []ast.PStatement
	for _, s := range n.Stmts.Values() {
		if !t.IsStmtGhost(s) && !stmtIsUnstructuredJump(s) {
			nonGhostStmts = append(nonGhostStmts, s)
		}
	}
	for _, s := range nonGhostStmts {
		if notGhostAtomicOp(s) {
			atomicOps = append(atomicOps, s)
		} else {
			invalid = append(invalid, s)
		}
	}

	exprT := t.ExprType(n.Expr)
	pred, isPred := t.UnderlyingType().Apply(exprT).(*st.PredT)
	err := sourcebase.ErrorMessage
	out := err(n.Expr, fmt.Sprintf("Expression %v is of type %v but it should be of type pred()", n.Expr, exprT), !isPred || len(pred.Args()) != 0)
	for _, s := range invalid {
		out = append(out, err(s, fmt.Sprintf("Statement %v is not allowed in a critical region. The only non-ghost statements allowed in a critical region are calls to atomic operations.", s), true)...)
	}
	for i := 1; i < len(atomicOps); i++ {
		out = append(out, err(atomicOps[i], "At most one atomic operation is allowed in a critical region.", true)...)
	}
	return append(out, err(n, "Only ghost members marked with 'opensInvariants' may open invariants.", inGhost && !spec.OpensInvs)...)
}

func stmtMethodSpec(m st.Method) *ast.PFunctionSpec {
	switch m := m.(type) {
	case *st.MethodImpl:
		return m.Decl.Spec
	case *st.MethodSpec:
		return m.Spec.Spec
	default:
		util.Violation("this case should be unreachable")
		return nil
	}
}

func stmtIsUnstructuredJump(s ast.PStatement) bool {
	switch s := s.(type) {
	case *ast.PReturn, *ast.PBreak, *ast.PContinue, *ast.PGoto:
		return true
	case *ast.PLabeledStmt:
		return stmtIsUnstructuredJump(s.Stmt)
	default:
		return false
	}
}

func (t *TypeInfoImpl) wellDefLoopJump(n ast.PStatement, label ast.SourceAstOption[*ast.PLabelUse], kind string) []sourcebase.Message {
	err := sourcebase.ErrorMessage
	out := err(n, kind+" is not allowed inside a critical region.", t.IsEnclosingCritical().Apply(n))
	var r loopOrOutline
	if label.IsDefined() {
		r = t.stmtEnclosingLabeledLoop(label.Get(), n)
	} else {
		r = t.enclosingLoopUntilOutlineAttr().Apply(n)
	}
	if r.Loop != nil {
		return out
	}
	var message string
	if label.IsDefined() {
		message = kind + " label must point to an outer labeled loop"
	} else if r.Outline != nil {
		message = kind + " must be inside of a loop"
	} else {
		message = kind + " must be inside a loop"
	}
	if r.Outline != nil {
		message += " without an outline statement in between"
	}
	return append(out, err(n, message+".", true)...)
}

// Keep the Either's outline obstruction, which the public EnclosingLabeledLoop
// accessor projects away. This is the labeled lookup of Enclosing.scala.
func (t *TypeInfoImpl) stmtEnclosingLabeledLoop(label *ast.PLabelUse, n ast.PNode) loopOrOutline {
	for {
		r := t.enclosingLoopUntilOutlineAttr().Apply(n)
		if r.Loop == nil {
			return r
		}
		parents := t.tree.Parent().Apply(r.Loop)
		if len(parents) == 0 {
			return loopOrOutline{OutlineNil: true}
		}
		if l, ok := parents[0].(*ast.PLabeledStmt); ok && l.Label.Name == label.Name {
			return r
		}
		n = parents[0]
	}
}

// ReturnParamAndType is the (Type, PParameter) pair returned by returnParamsAndTypes.
type ReturnParamAndType struct {
	Type st.Type
	Param ast.PParameter
}

func (t *TypeInfoImpl) ReturnParamsAndTypes(n *ast.PReturn) []ReturnParamAndType {
	if proof, ok := t.TryEnclosingClosureImplementationProof().Apply(n)(); ok {
		pattern, _ := t.Resolve(proof.Impl.Spec.Func)
		target, ok := pattern.(ap.ClosureSpecTarget)
		if !ok {
			util.Violation("this case should be unreachable")
			return nil
		}
		result := t.IdType(target.CalleeID()).(*st.FunctionT).Result()
		params := target.GetSymb().(st.ClosureSpecTarget).Result().Outs.Values()
		types := []st.Type{result}
		if tuple, ok := result.(*st.InternalTupleT); ok {
			types = tuple.Ts()
		}
		out := make([]ReturnParamAndType, min(len(types), len(params)))
		for i := range out {
			out[i] = ReturnParamAndType{types[i], params[i]}
		}
		return out
	}
	root, ok := t.TryEnclosingCodeRootWithResult().Apply(n)()
	if !ok {
		panic("None.get: return does not root in a CodeRoot")
	}
	return stmtMap(root.GetResult().Outs.Values(), func(p ast.PParameter) ReturnParamAndType {
		return ReturnParamAndType{t.MiscType(p), p}
	})
}

func stmtNameFromParam(p ast.PParameter) (string, bool) {
	switch p := p.(type) {
	case *ast.PNamedParameter:
		return p.Id.Name, true
	case *ast.PExplicitGhostParameter:
		if n, ok := p.Actual.(*ast.PNamedParameter); ok {
			return n.Id.Name, true
		}
	}
	return "", false
}

func stmtParamNames(ps []ast.PParameter) []string {
	var names []string
	for _, p := range ps {
		if name, ok := stmtNameFromParam(p); ok {
			names = append(names, name)
		}
	}
	return names
}

func stmtNamedOperands(names []string) []ast.PExpression {
	return stmtMap(names, func(name string) ast.PExpression {
		return ast.NewPNamedOperand(ast.Init(&ast.PIdnUse{Name: name}))
	})
}

func (t *TypeInfoImpl) wellDefClosureImplProof(p *ast.PClosureImplProof) []sourcebase.Message {
	impl, body := p.Impl, p.Block
	closure, spec := impl.Closure, impl.Spec
	resolved, _ := t.Resolve(spec.Func)
	target, ok := resolved.(ap.ClosureSpecTarget)
	if !ok {
		util.Violation(fmt.Sprintf("expected a closure spec or closure, but got %v", spec.Func))
		return nil
	}
	fn := target.GetSymb().(st.ClosureSpecTarget)
	args := fn.Args()
	var specArgs []ast.PParameter
	if stmtAll(spec.Params.Values(), func(p *ast.PKeyedElement) bool { return !p.Key.IsDefined() }) {
		specArgs = args[min(len(args), spec.Params.Len()):]
	} else {
		paramSet := make(map[string]bool)
		for _, key := range spec.ParamKeys().Values() {
			paramSet[key] = true
		}
		for _, p := range args {
			if name, ok := stmtNameFromParam(p); !ok || !paramSet[name] {
				specArgs = append(specArgs, p)
			}
		}
	}
	isPure := fn.IsPure()

	var expectedCallArgs []ast.PExpression
	expectedArgsComputed := false
	isExpectedCall := func(i *ast.PInvoke) bool {
		if !stmtNodeEqual(i.Base, closure) {
			return false
		}
		if !expectedArgsComputed {
			expectedCallArgs = stmtNamedOperands(stmtParamNames(specArgs))
			expectedArgsComputed = true
		}
		return stmtNodeSeqEqual(i.Args.Values(), expectedCallArgs)
	}
	expectedCallString := func() string {
		p, _ := t.Resolve(closure)
		suffix := " [as _]"
		if _, isLocal := p.(*ap.LocalVariable); isLocal {
			suffix = " as _"
		}
		return fmt.Sprintf("%v(%s)%s", closure, strings.Join(stmtParamNames(specArgs), ","), suffix)
	}

	err := sourcebase.ErrorMessage
	wellDefIfNecessaryArgsNamed := func() []sourcebase.Message {
		allNamed := stmtAll(specArgs, func(p ast.PParameter) bool {
			switch p := p.(type) {
			case *ast.PUnnamedParameter:
				return false
			case *ast.PExplicitGhostParameter:
				_, unnamed := p.Actual.(*ast.PUnnamedParameter)
				return !unnamed
			default:
				return true
			}
		})
		return err(spec, fmt.Sprintf("cannot find a name for all arguments or results required by %v", spec), !allNamed)
	}
	wellDefIfArgNamesDoNotShadowClosure := func() []sourcebase.Message {
		names := make(map[string]bool)
		for _, name := range stmtParamNames(args) {
			names[name] = true
		}
		for _, name := range stmtParamNames(fn.Result().Outs.Values()) {
			names[name] = true
		}
		isShadowed := func(id ast.PIdnNode) bool {
			switch id.(type) {
			case *ast.PIdnUse, *ast.PIdnUnk:
				if outside, ok := t.TryLookupAt(id, impl); ok {
					inside, found := t.TryLookupAt(id, id)
					return found && inside == outside && names[id.GetName()]
				}
			}
			return false
		}
		var shadowedInside func(ast.PNode) ast.PIdnNode
		shadowedInside = func(n ast.PNode) ast.PIdnNode {
			if id, ok := n.(ast.PIdnNode); ok {
				if isShadowed(id) {
					return id
				}
				return nil
			}
			for _, child := range t.Children(n) {
				if id := shadowedInside(child); id != nil {
					return id
				}
			}
			return nil
		}
		shadowed := shadowedInside(closure)
		var printed any = ""
		if shadowed != nil {
			printed = shadowed
		}
		return err(impl, fmt.Sprintf("identifier %v in %v is shadowed by an argument or result with the same name in %v", printed, closure, spec.Func), shadowed != nil)
	}
	pureWellDefIfIsSinglePureReturnExpr := func() []sourcebase.Message {
		if isPure {
			return t.isPureBlock(body)
		}
		return nil
	}
	pureWellDefIfRightShape := func() []sourcebase.Message {
		if !isPure {
			return nil
		}
		stmts := body.NonEmptyStmts().Values()
		if len(stmts) == 1 {
			if ret, ok := stmts[0].(*ast.PReturn); ok && ret.Exps.Len() == 1 {
				e := ret.Exps.Values()[0]
				return t.pureImplementationProofHasRightShape(e, isExpectedCall, expectedCallString()).AsReason(e, func() string {
					return "invalid return expression of an implementation proof"
				})
			}
		}
		return err(body, "invalid body of a pure implementation proof: expected a single return", true)
	}
	wellDefIfRightShape := func() []sourcebase.Message {
		if isPure {
			return nil
		}
		return t.implementationProofBodyHasRightShape(body, isExpectedCall, expectedCallString(), fn.Result()).AsReason(body, func() string {
			return "invalid body of an implementation proof"
		})
	}
	wellDefIfTerminationMeasuresConsistent := func() []sourcebase.Message {
		if fn.Spec().TerminationMeasures.Len() == 0 {
			return nil
		}
		call := t.closureImplProofCallAttr().Apply(p)
		msg := fmt.Sprintf("spec %v has termination measures, so also %v(used inside the proof) must", p.Impl.Spec, call.Base)
		return err(p, msg, len(t.terminationMeasuresForProofCall(p)) == 0)
	}

	// Scala constructs the Seq eagerly, then selects the first nonempty message vector.
	checks := [][]sourcebase.Message{
		wellDefIfNecessaryArgsNamed(), wellDefIfArgNamesDoNotShadowClosure(), pureWellDefIfIsSinglePureReturnExpr(),
		pureWellDefIfRightShape(), wellDefIfRightShape(), wellDefIfTerminationMeasuresConsistent(),
	}
	for _, msgs := range checks {
		if len(msgs) != 0 {
			return msgs
		}
	}
	return nil
}

func (t *TypeInfoImpl) pureImplementationProofHasRightShape(retExpr ast.PExpression, isExpectedCall func(*ast.PInvoke) bool, expectedCall string) property.PropertyResult {
	e := retExpr
	for {
		switch n := e.(type) {
		case *ast.PInvoke:
			return property.FailedProp(func() string { return "The call must be " + expectedCall }, !isExpectedCall(n))
		case *ast.PUnfolding:
			e = n.Op
		case *ast.PAsserting:
			e = n.Op
		default:
			return stmtFailed("only unfolding/asserting expressions and the call " + expectedCall + " are allowed")
		}
	}
}

func stmtFailed(reason string) property.PropertyResult {
	return property.FailedProp(func() string { return reason }, true)
}

// The only computational statement in the proof body is the one call.
func (t *TypeInfoImpl) implementationProofBodyHasRightShape(body *ast.PBlock, isExpectedCall func(*ast.PInvoke) bool, expectedCall string, result *ast.PResult) property.PropertyResult {
	expectedResultsVector := ast.NewSourceMeasureTupleVectorFromMapped(stmtNamedOperands(stmtParamNames(result.Outs.Values())))
	expectedResults := expectedResultsVector.Values()
	allOutsNamed := len(expectedResults) == result.Outs.Len()
	exactCall := func(exps []ast.PExpression) bool {
		if len(exps) != 1 {
			return false
		}
		call, ok := exps[0].(*ast.PInvoke)
		return ok && isExpectedCall(call)
	}
	isExpectedReturn := func(ret *ast.PReturn) bool {
		if result.Outs.Len() == 0 {
			return ret.Exps.Len() == 0
		}
		return ret.Exps.Len() == 0 || allOutsNamed && stmtNodeSeqEqual(ret.Exps.Values(), expectedResults) || exactCall(ret.Exps.Values())
	}
	// The three Scala lazy vals belong to this invocation of the proof check.
	var returns []string
	expectedReturns := func() []string {
		if returns == nil {
			if result.Outs.Len() == 0 {
				returns = []string{"return"}
			} else if !allOutsNamed {
				returns = []string{"return", "return " + expectedCall}
			} else {
				namedReturn := ast.Init(&ast.PReturn{Exps: expectedResultsVector})
				returns = []string{"return", namedReturn.String(), "return " + expectedCall}
			}
		}
		return returns
	}
	var callStatement string
	callStatementComputed := false
	expectedCallStatement := func() string {
		if !callStatementComputed {
			if result.Outs.Len() == 0 {
				callStatement = expectedCall
			} else if !allOutsNamed {
				callStatement = "return " + expectedCall
			} else {
				parts := stmtMap(expectedResults, func(e ast.PExpression) string { return e.String() })
				callStatement = strings.Join(parts, ",") + " = " + expectedCall
			}
			callStatementComputed = true
		}
		return callStatement
	}
	var last ast.PStatement
	lastComputed := false
	lastStatement := func() ast.PStatement {
		if lastComputed {
			return last
		}
		var s ast.PStatement = body
		for {
			var stmts []ast.PStatement
			switch n := s.(type) {
			case *ast.PSeq:
				stmts = n.NonEmptyStmts().Values()
			case *ast.PBlock:
				stmts = n.NonEmptyStmts().Values()
			default:
				last = s
				lastComputed = true
				return last
			}
			s = stmts[len(stmts)-1]
		}
	}

	numImplementationCalls := 0
	var validStatements func([]ast.PStatement) property.PropertyResult
	validStatement := func(s ast.PStatement) property.PropertyResult {
		switch s := s.(type) {
		case *ast.PUnfold, *ast.PFold, *ast.PAssert, *ast.PRefute, *ast.PEmptyStmt:
			return property.SuccessProp()
		case *ast.PAssume, *ast.PInhale, *ast.PExhale:
			return stmtFailed("Assume, inhale, and exhale are forbidden in implementation proofs")
		case *ast.PBlock:
			return validStatements(s.NonEmptyStmts().Values())
		case *ast.PSeq:
			return validStatements(s.NonEmptyStmts().Values())
		case *ast.PAssignment:
			if exactCall(s.Right.Values()) && stmtNodeSeqEqual(expectedResults, s.Left.Values()) {
				numImplementationCalls++
				return property.SuccessProp()
			}
			if result.Outs.Len() == 0 || !allOutsNamed {
				reason := "Here, not all out-parameters have a name, so they cannot be assigned to."
				if result.Outs.Len() == 0 {
					reason = "Here, there are no out-parameters."
				}
				return stmtFailed("An assignment must assign to all out-parameters. " + reason)
			}
			return stmtFailed("The only allowed assignment is " + expectedCallStatement())
		case *ast.PExpressionStmt:
			if call, ok := s.Exp.(*ast.PInvoke); ok {
				if result.Outs.Len() != 0 {
					return stmtFailed(fmt.Sprintf("The call '%v' is missing the out-parameters", call))
				}
				if !isExpectedCall(call) {
					return stmtFailed("The only allowed call is " + expectedCall)
				}
				numImplementationCalls++
				return property.SuccessProp()
			}
		case *ast.PReturn:
			if !stmtNodeEqual(lastStatement(), s) {
				return stmtFailed("A return must be the last statement")
			}
			if isExpectedReturn(s) {
				if exactCall(s.Exps.Values()) {
					numImplementationCalls++
				}
				return property.SuccessProp()
			}
			return stmtFailed("A return must be one of " + strings.Join(expectedReturns(), ", "))
		}
		return stmtFailed("Only fold, unfold, assert, and one call to the implementation are allowed")
	}
	validStatements = func(stmts []ast.PStatement) property.PropertyResult {
		return property.BigAnd(stmtMap(stmts, validStatement))
	}

	bodyHasRightShape := validStatements(body.NonEmptyStmts().Values())
	exactlyOneCall := property.FailedProp(func() string {
		return "There must be exactly one call to the implementation " +
			"(with results and arguments in the right order '" + expectedCallStatement() + "')"
	}, numImplementationCalls != 1)
	return bodyHasRightShape.And(exactlyOneCall)
}

func (t *TypeInfoImpl) terminationMeasuresForProofCall(p *ast.PClosureImplProof) []ast.PTerminationMeasure {
	resolved, _ := t.Resolve(t.closureImplProofCallAttr().Apply(p))
	switch call := resolved.(type) {
	case *ap.FunctionCall:
		switch callee := call.Callee.(type) {
		case *ap.Function:
			return callee.Symb.Decl.Spec.TerminationMeasures.Values()
		case *ap.Closure:
			return callee.Symb.Lit.GetSpec().TerminationMeasures.Values()
		case *ap.ReceivedMethod:
			return stmtMethodSpec(callee.Symb).TerminationMeasures.Values()
		case *ap.ImplicitlyReceivedInterfaceMethod:
			return callee.Symb.Spec.Spec.TerminationMeasures.Values()
		case *ap.MethodExpr:
			return stmtMethodSpec(callee.Symb).TerminationMeasures.Values()
		}
	case *ap.ClosureCall:
		p, _ := t.Resolve(call.Spec.Func)
		if target, ok := p.(ap.ClosureSpecTarget); ok {
			return target.GetSymb().(st.ClosureSpecTarget).Spec().TerminationMeasures.Values()
		}
	}
	util.Violation("this case should be unreachable")
	return nil
}

func stmtNodeSeqEqual[A, B ast.PNode](a []A, b []B) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if !stmtNodeEqual(a[i], b[i]) {
			return false
		}
	}
	return true
}

// Scala AST case classes compare constructor values, not node identities or the
// memoized pretty-printer state. Go embeds that state in anonymous marker fields.
func stmtNodeEqual(a, b ast.PNode) bool {
	return stmtProductEqual(reflect.ValueOf(a), reflect.ValueOf(b))
}

func stmtProductEqual(a, b reflect.Value) bool {
	if !a.IsValid() || !b.IsValid() {
		return a.IsValid() == b.IsValid()
	}
	if a.Type() != b.Type() {
		return false
	}
	switch a.Kind() {
	case reflect.Pointer, reflect.Interface:
		if a.IsNil() || b.IsNil() {
			return a.IsNil() == b.IsNil()
		}
		switch n := a.Interface().(type) {
        case *ast.SourceBodyPair:
            m,ok:=b.Interface().(*ast.SourceBodyPair)
            if !ok { return false }
            if n==m { return true }
            return stmtProductEqual(reflect.ValueOf(n.First()),reflect.ValueOf(m.First())) &&
                stmtProductEqual(reflect.ValueOf(n.Second()),reflect.ValueOf(m.Second()))
        case *big.Int:
			return n.Cmp(b.Interface().(*big.Int)) == 0
		case *big.Float:
			return n.Cmp(b.Interface().(*big.Float)) == 0
		}
		if _,ok:=b.Interface().(*ast.SourceBodyPair);ok { return false }
		return stmtProductEqual(a.Elem(), b.Elem())
	case reflect.Struct:
		if a.Type()==reflect.TypeFor[ast.SourceClosureSpecParamsVector]() {
            left,_:=ast.SourceClosureSpecParamsVectorElements(a.Interface())
            right,_:=ast.SourceClosureSpecParamsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceResultOutsVector]() {
            left,_:=ast.SourceResultOutsVectorElements(a.Interface())
            right,_:=ast.SourceResultOutsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
		if a.Type()==reflect.TypeFor[ast.SourceStatementVector]() {
            left,_:=ast.SourceStatementVectorElements(a.Interface())
            right,_:=ast.SourceStatementVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceLoopInvariantsVector]() {
            left,_:=ast.SourceLoopInvariantsVectorElements(a.Interface())
            right,_:=ast.SourceLoopInvariantsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceFunctionSpecClausesVector]() {
            left,_:=ast.SourceFunctionSpecClausesVectorElements(a.Interface())
            right,_:=ast.SourceFunctionSpecClausesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceFunctionSpecMeasuresVector]() {
            left,_:=ast.SourceFunctionSpecMeasuresVectorElements(a.Interface())
            right,_:=ast.SourceFunctionSpecMeasuresVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceFunctionSpecAnnotationsVector]() {
            left,_:=ast.SourceFunctionSpecAnnotationsVectorElements(a.Interface())
            right,_:=ast.SourceFunctionSpecAnnotationsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceTypeSwitchCaseLeftVector]() {
            left,_:=ast.SourceTypeSwitchCaseLeftVectorElements(a.Interface())
            right,_:=ast.SourceTypeSwitchCaseLeftVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceAdtClausesVector]() {
            left,_:=ast.SourceAdtClausesVectorElements(a.Interface())
            right,_:=ast.SourceAdtClausesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceStructEmbeddedVector]() {
            left,_:=ast.SourceStructEmbeddedVectorElements(a.Interface())
            right,_:=ast.SourceStructEmbeddedVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceFieldDeclsVector]() {
            left,_:=ast.SourceFieldDeclsVectorElements(a.Interface())
            right,_:=ast.SourceFieldDeclsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceAdtFieldGroupsVector]() {
            left,_:=ast.SourceAdtFieldGroupsVectorElements(a.Interface())
            right,_:=ast.SourceAdtFieldGroupsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceBackendAnnotationValuesVector]() {
            left,_:=ast.SourceBackendAnnotationValuesVectorElements(a.Interface())
            right,_:=ast.SourceBackendAnnotationValuesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceAddressabilityVector]() {
            left,_:=ast.SourceAddressabilityVectorElements(a.Interface())
            right,_:=ast.SourceAddressabilityVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceStructClausesVector]() {
            left,_:=ast.SourceStructClausesVectorElements(a.Interface())
            right,_:=ast.SourceStructClausesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceAssigneeVector]() {
            left,_:=ast.SourceAssigneeVectorElements(a.Interface())
            right,_:=ast.SourceAssigneeVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourcePkgInvariantsVector]() {
            left,_:=ast.SourcePkgInvariantsVectorElements(a.Interface())
            right,_:=ast.SourcePkgInvariantsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceFriendPkgDeclsVector]() {
            left,_:=ast.SourceFriendPkgDeclsVectorElements(a.Interface())
            right,_:=ast.SourceFriendPkgDeclsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceProgramDeclarationsVector]() {
            left,_:=ast.SourceProgramDeclarationsVectorElements(a.Interface())
            right,_:=ast.SourceProgramDeclarationsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceProgramImportsVector]() {
            left,_:=ast.SourceProgramImportsVectorElements(a.Interface())
            right,_:=ast.SourceProgramImportsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourcePackageProgramsVector]() {
            left,_:=ast.SourcePackageProgramsVectorElements(a.Interface())
            right,_:=ast.SourcePackageProgramsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceUnkLikeIdVector]() {
            left,_:=ast.SourceUnkLikeIdVectorElements(a.Interface())
            right,_:=ast.SourceUnkLikeIdVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceIdnUnkVector]() {
            left,_:=ast.SourceIdnUnkVectorElements(a.Interface())
            right,_:=ast.SourceIdnUnkVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceMeasureTupleVector]() {
            left,_:=ast.SourceMeasureTupleVectorElements(a.Interface())
            right,_:=ast.SourceMeasureTupleVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourcePredArgsVector]() {
            left,_:=ast.SourcePredArgsVectorElements(a.Interface())
            right,_:=ast.SourcePredArgsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceBoundVariablesVector]() {
            left,_:=ast.SourceBoundVariablesVectorElements(a.Interface())
            right,_:=ast.SourceBoundVariablesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceMatchStmtClausesVector]() {
            left,_:=ast.SourceMatchStmtClausesVectorElements(a.Interface())
            right,_:=ast.SourceMatchStmtClausesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceDomainFunctionsVector]() {
            left,_:=ast.SourceDomainFunctionsVectorElements(a.Interface())
            right,_:=ast.SourceDomainFunctionsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceDomainAxiomsVector]() {
            left,_:=ast.SourceDomainAxiomsVectorElements(a.Interface())
            right,_:=ast.SourceDomainAxiomsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceInterfaceEmbeddedVector]() {
            left,_:=ast.SourceInterfaceEmbeddedVectorElements(a.Interface())
            right,_:=ast.SourceInterfaceEmbeddedVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceInterfaceMethodSpecsVector]() {
            left,_:=ast.SourceInterfaceMethodSpecsVectorElements(a.Interface())
            right,_:=ast.SourceInterfaceMethodSpecsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceInterfacePredSpecsVector]() {
            left,_:=ast.SourceInterfacePredSpecsVectorElements(a.Interface())
            right,_:=ast.SourceInterfacePredSpecsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourcePredTypeArgsVector]() {
            left,_:=ast.SourcePredTypeArgsVectorElements(a.Interface())
            right,_:=ast.SourcePredTypeArgsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceMatchExpClausesVector]() {
            left,_:=ast.SourceMatchExpClausesVectorElements(a.Interface())
            right,_:=ast.SourceMatchExpClausesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceMatchExpDefaultsVector]() {
            left,_:=ast.SourceMatchExpDefaultsVectorElements(a.Interface())
            right,_:=ast.SourceMatchExpDefaultsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceMatchExpCasesVector]() {
            left,_:=ast.SourceMatchExpCasesVectorElements(a.Interface())
            right,_:=ast.SourceMatchExpCasesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceIfClausesVector]() {
            left,_:=ast.SourceIfClausesVectorElements(a.Interface())
            right,_:=ast.SourceIfClausesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceDefLikeIDsVector]() {
            left,_:=ast.SourceDefLikeIDsVectorElements(a.Interface())
            right,_:=ast.SourceDefLikeIDsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceSelectDfltVector]() {
            left,_:=ast.SourceSelectDfltVectorElements(a.Interface())
            right,_:=ast.SourceSelectDfltVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceSelectShortRecvVector]() {
            left,_:=ast.SourceSelectShortRecvVectorElements(a.Interface())
            right,_:=ast.SourceSelectShortRecvVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceSelectAssRecvVector]() {
            left,_:=ast.SourceSelectAssRecvVectorElements(a.Interface())
            right,_:=ast.SourceSelectAssRecvVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceSelectRecvVector]() {
            left,_:=ast.SourceSelectRecvVectorElements(a.Interface())
            right,_:=ast.SourceSelectRecvVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceSelectSendVector]() {
            left,_:=ast.SourceSelectSendVectorElements(a.Interface())
            right,_:=ast.SourceSelectSendVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceSwitchDefaultBlocksVector]() {
            left,_:=ast.SourceSwitchDefaultBlocksVectorElements(a.Interface())
            right,_:=ast.SourceSwitchDefaultBlocksVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceTypeSwitchCasesVector]() {
            left,_:=ast.SourceTypeSwitchCasesVectorElements(a.Interface())
            right,_:=ast.SourceTypeSwitchCasesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceExprSwitchCasesVector]() {
            left,_:=ast.SourceExprSwitchCasesVectorElements(a.Interface())
            right,_:=ast.SourceExprSwitchCasesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceMethodImplementationProofsVector]() {
            left,_:=ast.SourceMethodImplementationProofsVectorElements(a.Interface())
            right,_:=ast.SourceMethodImplementationProofsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceImplementationProofAliasesVector]() {
            left,_:=ast.SourceImplementationProofAliasesVectorElements(a.Interface())
            right,_:=ast.SourceImplementationProofAliasesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceConstSpecsVector]() {
            left,_:=ast.SourceConstSpecsVectorElements(a.Interface())
            right,_:=ast.SourceConstSpecsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceGhostCollectionUpdateClausesVector]() {
            left,_:=ast.SourceGhostCollectionUpdateClausesVectorElements(a.Interface())
            right,_:=ast.SourceGhostCollectionUpdateClausesVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceMatchPatternVector]() {
            left,_:=ast.SourceMatchPatternVectorElements(a.Interface())
            right,_:=ast.SourceMatchPatternVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceTriggerListVector]() {
            left,_:=ast.SourceTriggerListVectorElements(a.Interface())
            right,_:=ast.SourceTriggerListVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceTriggerExpressionsVector]() {
            left,_:=ast.SourceTriggerExpressionsVectorElements(a.Interface())
            right,_:=ast.SourceTriggerExpressionsVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceShareableParametersVector]() {
            left,_:=ast.SourceShareableParametersVectorElements(a.Interface())
            right,_:=ast.SourceShareableParametersVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceImportPresVector]() {
            left,_:=ast.SourceImportPresVectorElements(a.Interface())
            right,_:=ast.SourceImportPresVectorElements(b.Interface())
            return stmtProductEqual(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[ast.SourceAstOption[*ast.PLabelUse]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[ast.PCompositeKey]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[*ast.PIdnDef]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[*ast.PClosureSpecInstance]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[ast.PType]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[ast.PTerminationMeasure]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[ast.PExpression]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[*ast.SourceBodyPair]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[ast.PSimpleStmt]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[*ast.PBlock]]() || a.Type()==reflect.TypeFor[ast.SourceAstOption[ast.PStatement]]() {
			left,_:=ast.SourceAstNodeOptionProduct(a.Interface())
			right,_:=ast.SourceAstNodeOptionProduct(b.Interface())
			if len(left)!=len(right){return false}
			if len(left)==0{return true}
			return stmtProductEqual(reflect.ValueOf(left[0]),reflect.ValueOf(right[0]))
		}
		if a.Type().PkgPath() == "gobra-direct/ast/frontend" {
			for i := 0; i < a.NumField(); i++ {
				if !a.Type().Field(i).Anonymous && !stmtProductEqual(a.Field(i), b.Field(i)) {
					return false
				}
			}
			return true
		}
	case reflect.Slice, reflect.Array:
		if a.Len() != b.Len() {
			return false
		}
		for i := 0; i < a.Len(); i++ {
			if !stmtProductEqual(a.Index(i), b.Index(i)) {
				return false
			}
		}
		return true
	}
	return reflect.DeepEqual(a.Interface(), b.Interface())
}
