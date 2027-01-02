// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/MemberTyping.scala
// Revision: baa53cceb32035d0edf36bad9f132a92a16d8d06
// Git blob: acdfb202400e24e450f890087f5a2439a0c4b6f0
// Source SHA256: 1375fd19028ca3eb4de236bdd59f8e89790a126425b5801745519308463707fb
//
// PROVISIONAL: BaseTyping.WellDefMember must delegate to memberWellDefinedness.
// Its child checks, the receiver and expression hooks, and the typing and ghost
// dispatchers still depend on sibling traits being wired on TypeInfoImpl.
package implementation

import (
	"fmt"
	"strings"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// memberWellDefinedness mirrors the lazy createWellDef member attribute.
func (t *TypeInfoImpl) memberWellDefinedness() WellDefinedness[ast.PMember] {
	t.lazyMu.Lock()
	defer t.lazyMu.Unlock()
	if t.baseTyping.wellDefMember.memo == nil {
		t.baseTyping.wellDefMember = CreateWellDef(t, "wellDefMember", t.wellDefMember)
	}
	return t.baseTyping.wellDefMember
}

func (t *TypeInfoImpl) wellDefMember(member ast.PMember) []sourcebase.Message {
	switch n := member.(type) {
	case ast.PActualMember:
		return t.wellDefActualMember(n)
	case ast.PGhostMember:
		return t.wellDefGhostMember(n)
	default:
		util.Violation("unmatched member")
		return nil
	}
}

func (t *TypeInfoImpl) wellDefActualMember(member ast.PActualMember) []sourcebase.Message {
	switch n := member.(type) {
	case *ast.PFunctionDecl:
		return t.wellDefFunctionDecl(n)
	case *ast.PMethodDecl:
		return t.wellDefMethodDecl(n)
	case *ast.PConstDecl:
		var out []sourcebase.Message
		for _, spec := range n.Specs.Values() {
			out = append(out, t.wellDefConstSpec(spec)...)
		}
		return out
	case *ast.PVarDecl:
		if t.IsGlobalVarDeclaration(n) {
			return t.wellDefGlobalVarDecl(n)
		}
		return t.WellDefStmt().Out(n)
	case ast.PActualStatement:
		return t.WellDefStmt().Out(n)
	case *ast.PImplementationProof:
		return t.wellDefImplementationProof(n)
	default:
		util.Violation("unmatched actual member")
		return nil
	}
}

func (t *TypeInfoImpl) wellDefFunctionDecl(n *ast.PFunctionDecl) []sourcebase.Message {
	out := t.wellDefVariadicArgs(n.Args.Values())
	out = append(out, t.wellDefIfPureFunction(n)...)
	out = append(out, t.wellDefIfInitBlock(n)...)
	out = append(out, t.wellDefIfMain(n)...)
	out = append(out, t.wellDefIfGhost(n)...)
	return append(out, t.atomicMemberIsWellFormed(n)...)
}

func (t *TypeInfoImpl) wellDefMethodDecl(m *ast.PMethodDecl) []sourcebase.Message {
	out := t.wellDefVariadicArgs(m.Args.Values())
	// PROVISIONAL: shared UnderlyingType.isReceiverType error hook, also used by GhostMemberTyping.
	out = append(out, t.isReceiverTypeErrors(t.TypOfMisc(m.Receiver), m)...)
	out = append(out, t.wellDefIfPureMethod(m)...)
	out = append(out, t.wellDefIfGhost(m)...)
	return append(out, t.atomicMemberIsWellFormed(m)...)
}

func (t *TypeInfoImpl) wellDefGlobalVarDecl(g *ast.PVarDecl) []sourcebase.Message {
	// Check the identifiers explicitly for redeclarations (upstream PR #186).
	// The remaining checks assume the identifiers are well-defined.
	var idsOKMsgs []sourcebase.Message
	for _, left := range g.Left.Values() {
		idsOKMsgs = append(idsOKMsgs, t.WellDefID().Out(left)...)
	}
	if len(idsOKMsgs) != 0 {
		return idsOKMsgs
	}

	var out []sourcebase.Message
	for _, right := range g.Right.Values() {
		// PROVISIONAL: ExprTyping.isExpr(...).out, also used by the ghost typing traits.
		out = append(out, t.isExprOut(right)...)
	}
	rightTypes := memberTypingTypes(g.Right.Values(), t.TypOfExpr)
	var declaredType st.Type
	if g.Typ.IsDefined() {
		declaredType = t.SymbType(g.Typ.Get())
	}
	out = append(out, t.DeclarableTo().Errors(declarableTriple{
		Right: rightTypes, Opt: declaredType, HasOpt: g.Typ.IsDefined(),
		Left: memberTypingTypes(g.Left.Values(), func(id ast.PDefLikeId) st.Type { return t.TypOfId(id) }),
		MayInit: !memberTypingWildcardAssertion(g),
	}, g)...)
	return append(out, t.AcyclicGlobalDeclaration().Errors(g, g)...)
}

// Allow declarations such as `var _ pkg.I = T{}`: a wildcard cannot be used
// as a method receiver, so this declaration can be a compile-time assertion.
func memberTypingWildcardAssertion(g *ast.PVarDecl) bool {
	for _, left := range g.Left.Values() {
		if _, ok := left.(*ast.PWildcard); !ok {
			return false
		}
	}
	return property.StrictAssignMode(g.Left.Len(), g.Right.Len()) == property.Single && g.Typ.IsDefined()
}

func (t *TypeInfoImpl) wellDefImplementationProof(ip *ast.PImplementationProof) []sourcebase.Message {
	subType, superType := t.SymbType(ip.SubT), t.SymbType(ip.SuperT)
	out := t.SyntaxImplements(subType, superType).AsReason(ip, func() string {
		return fmt.Sprintf("%s does not implement the interface %s", ip.SubT, ip.SuperT)
	})
	if len(out) != 0 {
		return out
	}

	t.AddDemandedImplements(subType, superType)
	out = t.memberProofReceiverErrors(ip, subType)
	return append(out, t.memberProofPredicateErrors(ip, subType, superType)...)
}

func (t *TypeInfoImpl) memberProofReceiverErrors(ip *ast.PImplementationProof, subType st.Type) []sourcebase.Message {
	receivers := memberTypingTypes(ip.MemberProofs.Values(), func(m *ast.PMethodImplementationProof) st.Type {
		return t.TypOfMisc(m.Receiver)
	})
	identical := t.IdenticalTypes()
	seen := make(map[string][]st.Type)
	var bad []string
	for _, typ := range receivers {
		if identical.Apply(typePair{typ, subType}) {
			continue
		}
		label := fmt.Sprint(typ)
		if memberProofReceiverSeen(identical, seen[label], typ) {
			continue
		}
		seen[label] = append(seen[label], typ)
		bad = append(bad, label)
	}
	if len(bad) == 0 {
		return sourcebase.NoMessages()
	}
	return sourcebase.ErrorMessage(ip, fmt.Sprintf(
		"The receiver of all methods included in the implementation proof must be %s, but encountered: %s",
		subType, strings.Join(bad, ", ")), true)
}

// PROVISIONAL: Scala's diagnostic uses case-class equality for Vector.distinct.
// Preserve first occurrence, using the port's type identity plus the rendered spelling.
func memberProofReceiverSeen(identical property.Property[typePair], seen []st.Type, typ st.Type) bool {
	for _, previous := range seen {
		if previous == typ || identical.Apply(typePair{previous, typ}) {
			return true
		}
	}
	return false
}

type memberTypingPredicateSpec struct {
	name string
	symb *st.MPredicateSpec
}

func (t *TypeInfoImpl) memberProofPredicateErrors(ip *ast.PImplementationProof, subType, superType st.Type) []sourcebase.Message {
	predicates := resolution.Collect(t.MemberSet(superType), func(name string, member st.TypeMember) (memberTypingPredicateSpec, bool) {
		symb, ok := member.(*st.MPredicateSpec)
		return memberTypingPredicateSpec{name: name, symb: symb}, ok
	})
	results := make([]property.PropertyResult, 0, len(predicates))
	for _, pred := range predicates {
		_, _, found := t.TryMethodLikeLookup(subType, ast.Init(&ast.PIdnUse{Name: pred.name}))
		valid := found || memberProofHasPredicateAlias(ip, pred.name)
		results = append(results, property.FailedProp(func() string {
			return memberProofMissingPredicate(subType, pred)
		}, !valid))
	}
	return property.BigAnd(results).AsReason(ip, func() string { return "Some predicate definitions are missing" })
}

func memberProofHasPredicateAlias(ip *ast.PImplementationProof, name string) bool {
	for _, alias := range ip.Alias.Values() {
		if alias.Left.Name == name {
			return true
		}
	}
	return false
}

func memberProofMissingPredicate(subType st.Type, pred memberTypingPredicateSpec) string {
	// SymbolTable only exposes a narrow context interface. Use the predicate's
	// own package context (ExternalTypeInfo.TypOfMisc) to type its parameters.
	context := pred.symb.Context().(interface{ TypOfMisc(ast.PMisc) st.Type })
	params := pred.symb.Args()
	argTypes := make([]string, 0, len(params))
	for _, param := range params {
		argTypes = append(argTypes, fmt.Sprint(context.TypOfMisc(param)))
	}
	args := strings.Join(argTypes, ", ")
	forwardedArgs := ""
	if len(argTypes) != 0 {
		forwardedArgs = ", " + args
	}
	return fmt.Sprintf("predicate %s is not defined for type %s. "+
		"Either declare a predicate 'pred (%s) %s(%s)' "+
		"or declare a predicate 'pred p(%s%s)' with some name p and add 'pred %s := p' to the implementation proof.",
		pred.name, subType, subType, pred.name, args, subType, forwardedArgs, pred.name)
}

func (t *TypeInfoImpl) wellDefConstSpec(spec *ast.PConstSpec) []sourcebase.Message {
	hasInitExpr := sourcebase.ErrorMessage(spec, "missing init expr for "+memberTypingVector(spec.Left.Values()), spec.Right.Len() == 0)
	mayInit := t.IsEnclosingMayInit(spec)
	// Report only the first failing stage to avoid redundant diagnostics.
	if len(hasInitExpr) != 0 {
		return hasInitExpr
	}
	// Scala canAssignInitExpr is lazy, but error's label and condition are strict.
	canAssignInitExpr := sourcebase.ErrorMessage(spec,
		memberTypingVector(spec.Right.Values())+" cannot be assigned to "+memberTypingVector(spec.Left.Values()),
		!t.constSpecInitAssignable(spec, mayInit))
	if len(canAssignInitExpr) != 0 {
		return canAssignInitExpr
	}
	var out []sourcebase.Message
	for _, expr := range spec.Right.Values() {
		// PROVISIONAL: shared constant-expression diagnostic from ExprTyping.
		out = append(out, t.wellDefIfConstExpr(expr)...)
	}
	return out
}

func (t *TypeInfoImpl) constSpecInitAssignable(spec *ast.PConstSpec, mayInit bool) bool {
	// Keep the upstream positional order (left, right, mayInit) even though
	// multiAssignableTo names its tuple fields (right, left, mayInit).
	assignable := t.MultiAssignableTo()
	leftTypes := memberTypingTypes(spec.Left.Values(), func(id ast.PDefLikeId) st.Type { return t.TypOfId(id) })
	rightTypes := memberTypingTypes(spec.Right.Values(), t.TypOfExpr)
	if assignable.Apply(multiAssignTriple{Right: leftTypes, Left: rightTypes, MayInit: mayInit}) {
		return true
	}
	// Model untyped literals via the declared type's underlying type, as upstream.
	// The second operand of || evaluates its receiver and both maps independently.
	assignable = t.MultiAssignableTo()
	underlying := memberTypingTypes(spec.Left.Values(), func(id ast.PDefLikeId) st.Type {
		return t.UnderlyingType().Apply(t.TypOfId(id))
	})
	rightTypes = memberTypingTypes(spec.Right.Values(), t.TypOfExpr)
	return assignable.Apply(multiAssignTriple{Right: underlying, Left: rightTypes, MayInit: mayInit})
}

func memberTypingTypes[T any](nodes []T, typ func(T) st.Type) []st.Type {
	types := make([]st.Type, 0, len(nodes))
	for _, node := range nodes {
		types = append(types, typ(node))
	}
	return types
}

func memberTypingVector[T ast.PNode](nodes []T) string {
	parts := make([]string, 0, len(nodes))
	for _, node := range nodes {
		parts = append(parts, node.String())
	}
	return "Vector(" + strings.Join(parts, ", ") + ")"
}

func (t *TypeInfoImpl) wellDefVariadicArgs(args []ast.PParameter) []sourcebase.Message {
	var out []sourcebase.Message
	for i, param := range args {
		if i == len(args)-1 {
			break
		}
		if _, variadic := param.GetType().(*ast.PVariadicType); variadic {
			out = append(out, sourcebase.ErrorMessage(param,
				fmt.Sprintf("Only the last argument can be variadic, got %s instead", param), true)...)
		}
	}
	return out
}

func (t *TypeInfoImpl) wellDefIfInitBlock(n *ast.PFunctionDecl) []sourcebase.Message {
	if n.Id.Name != util.InitFuncName {
		return sourcebase.NoMessages()
	}
	isGhost := t.IsEnclosingGhost().Apply(n)
	noInputsAndOutputs := n.Args.Len() == 0 && n.Result.Outs.Len() == 0
	spec := n.Spec
	hasEmptySpec := !spec.IsPure && !spec.IsTrusted && spec.Clauses.Len() == 0 && spec.TerminationMeasures.Len() == 0
	out := sourcebase.ErrorMessage(n,
		"Currently, "+util.InitFuncName+" blocks cannot have specification. Instead, use package postconditions and import preconditions.", !hasEmptySpec)
	out = append(out, sourcebase.ErrorMessage(n,
		"func "+util.InitFuncName+" must have no arguments and no return values", !noInputsAndOutputs)...)
	return append(out, sourcebase.ErrorMessage(n, "func "+util.InitFuncName+" cannot be ghost", isGhost)...)
}

func (t *TypeInfoImpl) wellDefIfMain(n *ast.PFunctionDecl) []sourcebase.Message {
	// Match the Go compiler's diagnostic; upstream does not exempt ghost out-parameters.
	isMainFunc := n.Id.Name == util.MainFuncName
	noInputsAndOutputs := n.Args.Len() == 0 && n.Result.Outs.Len() == 0
	return sourcebase.ErrorMessage(n, "func "+util.MainFuncName+" must have no arguments and no return values",
		isMainFunc && !noInputsAndOutputs)
}
