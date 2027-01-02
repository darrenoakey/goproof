// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/GhostMemberTyping.scala.
//
// Placement: Scala `trait GhostMemberTyping extends BaseTyping { this: TypeInfoImpl => }` is a mixin on
// TypeInfoImpl, so it is translated as methods on *TypeInfoImpl in package implementation
// (same placement as the other ghost files; integration owner ruling, board 110455).
//
// Source-only, not compiled.
//
// Translation notes (behaviour preserved):
//   - Scala `error(n, msg, cond)` is sourcebase.ErrorMessage; `error(n, msg)` is an unconditional error.
//   - Scala `Violation.violation(cond, msg)` / `violation(msg)` is util.Violation, which panics.
//   - Scala `Either[Messages, Vector[...]]` is (values, messages, isRight), as errors.go consumes it.
//   - Scala `==` on types, member entities and AST declarations is case-class equality, see
//     scalaTypeEquals and implMemberPair.equals; it is never Go pointer identity.
//   - Scala Sets keep one representative per equality class. Their iteration order is unspecified in
//     Scala; here it is fixed by package id and then by insertion.
package implementation

import (
	"fmt"
	"slices"
	"sort"
	"strings"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// wellDefGhostMember returns the well-definedness messages of a ghost member.
// Scala: private[typing] def wellDefGhostMember(member: PGhostMember): Messages.
func (t *TypeInfoImpl) wellDefGhostMember(member ast.PGhostMember) []sourcebase.Message {
	switch m := member.(type) {
	case *ast.PExplicitGhostMember:
		return sourcebase.NoMessages()
	case *ast.PFPredicateDecl:
		return append(t.bodyFoldAssignable(m.Body), t.nonVariadicArguments(m.Args.Values())...)
	case *ast.PMPredicateDecl:
		out := t.bodyFoldAssignable(m.Body)
		out = append(out, t.isReceiverTypeErrors(t.miscType(m.Receiver), member)...)
		return append(out, t.nonVariadicArguments(m.Args.Values())...)
	case *ast.PClosureSpecDecl:
		return t.wellDefClosureSpecDecl(m)
	default:
		util.Violation("unmatched ghost member")
		return nil
	}
}

// bodyFoldAssignable is Scala body.fold(noMessages)(assignableToSpec).
func (t *TypeInfoImpl) bodyFoldAssignable(body ast.SourceAstOption[ast.PExpression]) []sourcebase.Message {
	if body.IsEmpty() {
		return sourcebase.NoMessages()
	}
	return t.assignableToSpec(body.Get())
}

// isReceiverType mirrors `lazy val isReceiverType: Property[Type]` of property/UnderlyingType.scala:207.
func (t *TypeInfoImpl) isReceiverType() property.Property[st.Type] {
	return property.CreateBinaryProperty("not a receiver type", func(typ st.Type) bool {
		switch r := typ.(type) {
		case *st.DeclaredT:
			return true
		case st.PointerT:
			_, declared := r.Elem().(*st.DeclaredT)
			return declared
		default:
			return false
		}
	})
}

// isReceiverTypeErrors is `isReceiverType.errors(typ)(src)`, also used by MemberTyping.
func (t *TypeInfoImpl) isReceiverTypeErrors(typ st.Type, src ast.PNode) []sourcebase.Message {
	return t.isReceiverType().Errors(typ, src)
}

// wellDefClosureSpecDecl checks a closure spec declaration. Modifiers of a closure spec declaration
// (i.e., `ghost` and `pure`) refer to the closures that are specified by it. Modifiers that only make
// sense for function and method declarations are rejected.
// Scala: private def wellDefClosureSpecDecl(decl: PClosureSpecDecl): Messages.
func (t *TypeInfoImpl) wellDefClosureSpecDecl(decl *ast.PClosureSpecDecl) []sourcebase.Message {
	spec := decl.Spec
	disallowed := func(modifier string, cond bool) []sourcebase.Message {
		return sourcebase.ErrorMessage(decl, fmt.Sprintf("Closure spec declarations cannot be annotated with '%s'.", modifier), cond)
	}

	modifierErrors := append(disallowed("trusted", spec.IsTrusted), disallowed("opaque", spec.IsOpaque)...)
	modifierErrors = append(modifierErrors, disallowed("atomic", spec.IsAtomic)...)

	var pureErrors []sourcebase.Message
	if spec.IsPure {
		pureErrors = append(t.wellDefPureSpec(decl), sourcebase.ErrorMessage(decl, pureFunctionsDoNotNeedMayInitMsg, spec.MayBeUsedInInit)...)
	}

	// the closures specified by a ghost spec have to terminate (for pure specs, wellDefPureSpec checks this)
	var terminationErrors []sourcebase.Message
	if decl.IsGhost && !spec.IsPure {
		terminationErrors = t.guaranteedTerminationErrors(decl, spec.TerminationMeasures.Values(), "Ghost closure specs must terminate")
	}

	out := append(t.wellDefVariadicArgs(decl.Args.Values()), modifierErrors...)
	out = append(out, pureErrors...)
	return append(out, terminationErrors...)
}

// pureFunctionsDoNotNeedMayInitMsg is the message for pure members annotated with mayInit.
const pureFunctionsDoNotNeedMayInitMsg = "Pure functions and methods cannot open package invariants," +
	"and thus, they must not be annotated with 'mayInit'."

// wellDefIfGhost requires that ghost functions and methods terminate on every call.
// Pure members, whether ghost or not, are checked uniformly in wellDefPureSpec, which is why they are excluded here.
// Scala: private[typing] def wellDefIfGhost(member: PMember): Messages.
func (t *TypeInfoImpl) wellDefIfGhost(member ast.PMember) []sourcebase.Message {
	var spec *ast.PFunctionSpec
	switch m := member.(type) {
	case *ast.PMethodDecl:
		spec = m.Spec
	case *ast.PFunctionDecl:
		spec = m.Spec
	default:
		util.Violation("Unexpected member type")
	}
	if t.IsEnclosingGhost().Apply(member) && !spec.IsPure {
		return t.guaranteedTerminationErrors(member, spec.TerminationMeasures.Values(), "Ghost functions and methods must terminate")
	}
	return sourcebase.NoMessages()
}

// wellDefIfPureMethod checks a pure method.
// Scala: private[typing] def wellDefIfPureMethod(member: PMethodDecl): Messages.
func (t *TypeInfoImpl) wellDefIfPureMethod(member *ast.PMethodDecl) []sourcebase.Message {
	if !member.Spec.IsPure {
		return sourcebase.NoMessages()
	}
	out := append(t.wellDefPureSpec(member), t.isSinglePureReturnExpr(member)...)
	return append(out, sourcebase.ErrorMessage(member, pureFunctionsDoNotNeedMayInitMsg, member.Spec.MayBeUsedInInit)...)
}

// pureMembersCannotHavePreserves: preserves clauses are unnecessary in pure functions. Any condition that
// holds on entry is guaranteed to hold on exit, thus it is redundant to make properties both pre- and postconditions.
// Scala: private[typing] def pureMembersCannotHavePreserves(member: PFunctionSpec): Messages.
func (t *TypeInfoImpl) pureMembersCannotHavePreserves(member *ast.PFunctionSpec) []sourcebase.Message {
	if !member.IsPure {
		panic("assertion failed") // Scala: assert(member.isPure)
	}
	var out []sourcebase.Message
	for _, c := range member.Clauses.Values() {
		if pres, ok := c.(*ast.PPreserves); ok {
			out = append(out, sourcebase.ErrorMessage(pres.Exp,
				"Pure functions and pure methods cannot have preserves clauses."+
					"Considering replacing this preserves clause with a precondition.", true)...)
		}
	}
	return out
}

// wellDefIfPureMethodImplementationProof checks a pure method implementation proof.
// Scala: private[typing] def wellDefIfPureMethodImplementationProof(implProof: PMethodImplementationProof).
func (t *TypeInfoImpl) wellDefIfPureMethodImplementationProof(implProof *ast.PMethodImplementationProof) []sourcebase.Message {
	if implProof.IsPure {
		return t.isSinglePureReturnExpr(implProof) // all other checks are taken care of by super implementation
	}
	return sourcebase.NoMessages()
}

// wellDefIfPureFunction checks a pure function.
// Scala: private[typing] def wellDefIfPureFunction(member: PFunctionDecl): Messages.
func (t *TypeInfoImpl) wellDefIfPureFunction(member *ast.PFunctionDecl) []sourcebase.Message {
	if !member.Spec.IsPure {
		return sourcebase.NoMessages()
	}
	out := append(t.wellDefPureSpec(member), t.isSinglePureReturnExpr(member)...)
	return append(out, sourcebase.ErrorMessage(member, pureFunctionsDoNotNeedMayInitMsg, member.Spec.MayBeUsedInInit)...)
}

// wellDefIfPureClosure checks a pure closure.
// Scala: private[typing] def wellDefIfPureClosure(lit: PFunctionLit): Messages.
func (t *TypeInfoImpl) wellDefIfPureClosure(lit *ast.PFunctionLit) []sourcebase.Message {
	if !lit.Spec.IsPure {
		return sourcebase.NoMessages()
	}
	out := append(t.wellDefPureSpec(lit.Decl), t.isSinglePureReturnExpr(lit.Decl)...)
	return append(out, sourcebase.ErrorMessage(lit, pureFunctionsDoNotNeedMayInitMsg, lit.Spec.MayBeUsedInInit)...)
}

// wellDefPureSpec is the well-definedness checks that every pure member must satisfy: exactly one result,
// pure postconditions without old expressions, no preserves clauses, non-variadic arguments, and termination
// measures that guarantee termination. Checks specific to a kind of member (e.g., mayInit) are added by callers.
// Scala: private[typing] def wellDefPureSpec(member: PCodeRootWithSpec): Messages.
func (t *TypeInfoImpl) wellDefPureSpec(member ast.PCodeRootWithSpec) []sourcebase.Message {
	if !member.GetSpec().IsPure {
		util.Violation("wellDefPureSpec may only be called for a pure member.")
	}
	var out []sourcebase.Message
	out = append(out, t.isSingleResultArg(member)...)
	out = append(out, t.isPurePostcondition(member.GetSpec())...)
	out = append(out, t.pureMembersCannotHavePreserves(member.GetSpec())...)
	out = append(out, t.nonVariadicArguments(member.GetArgs())...)
	return append(out, t.guaranteedTerminationErrors(member, member.GetSpec().TerminationMeasures.Values(), "Pure members must terminate")...)
}

// wellDefMethodSig is the well-definedness check for the signature of an interface method. It is the
// counterpart of wellDefActualMember for the members declared by an interface.
// Scala: private[typing] def wellDefMethodSig(sig: PMethodSig): Messages.
func (t *TypeInfoImpl) wellDefMethodSig(sig *ast.PMethodSig) []sourcebase.Message {
	// the semantics of wildcard termination measures in interface method specifications is not clear, thus they are rejected:
	var noWildcardMeasures []sourcebase.Message
	for _, m := range sig.Spec.TerminationMeasures.Values() {
		if w, ok := m.(*ast.PWildcardMeasure); ok {
			noWildcardMeasures = append(noWildcardMeasures, sourcebase.ErrorMessage(w, "Wildcard termination measures are not allowed in the specifications of interface methods.", true)...)
		}
	}
	out := sourcebase.ErrorMessage(sig, "Interface methods cannot be marked as atomic.", sig.Spec.IsAtomic)
	out = append(out, noWildcardMeasures...)
	switch {
	case sig.Spec.IsPure:
		return append(out, t.wellDefPureSpec(sig)...)
	case sig.IsGhost:
		return append(out, t.guaranteedTerminationErrors(sig, sig.Spec.TerminationMeasures.Values(), "Ghost interface methods must terminate")...)
	default:
		return out
	}
}

// atomicMemberIsWellFormed checks the atomic modifier of a function or method declaration.
// Scala: private[typing] def atomicMemberIsWellFormed(member: PMember): Messages.
func (t *TypeInfoImpl) atomicMemberIsWellFormed(member ast.PMember) []sourcebase.Message {
	var bodyNonEmpty bool
	var spec *ast.PFunctionSpec
	switch m := member.(type) {
	case *ast.PFunctionDecl:
		bodyNonEmpty = m.Body.IsDefined()
		spec = m.Spec
	case *ast.PMethodDecl:
		bodyNonEmpty = m.Body.IsDefined()
		spec = m.Spec
	default:
		util.Violation(fmt.Sprintf("Unexpected case: %v", member))
	}
	atomicsAreAbstract := sourcebase.ErrorMessage(member,
		"Gobra does not support proving that implementations are atomic. Thus, atomic members cannot contain a body.",
		spec.IsAtomic && bodyNonEmpty)

	isGhost := t.IsEnclosingGhost().Apply(member)
	atomicsAreActual := sourcebase.ErrorMessage(member, "Ghost members cannot be marked as atomic.", spec.IsAtomic && isGhost)

	var atomicMethodsTerminate []sourcebase.Message
	if spec.IsAtomic {
		atomicMethodsTerminate = t.guaranteedTerminationErrors(member, spec.TerminationMeasures.Values(), "Atomic members must be guaranteed to terminate on every call")
	}
	out := append(atomicsAreAbstract, atomicsAreActual...)
	return append(out, atomicMethodsTerminate...)
}

// isSingleResultArg is the requirement that pure members have exactly one result argument.
// Scala: private def isSingleResultArg(member: PCodeRootWithResult): Messages.
func (t *TypeInfoImpl) isSingleResultArg(member ast.PCodeRootWithResult) []sourcebase.Message {
	return sourcebase.ErrorMessage(member, "For now, pure methods and pure functions must have exactly one result argument", member.GetResult().Outs.Len() != 1)
}

// isSinglePureReturnExpr requires the body of a pure member to be a single return with a pure expression.
// Scala: private def isSinglePureReturnExpr(member: PWithBody): Messages.
func (t *TypeInfoImpl) isSinglePureReturnExpr(member ast.PWithBody) []sourcebase.Message {
	body := member.GetBody()
	if !body.IsDefined() {
		return sourcebase.NoMessages()
	}
	// Scala's third case, a body that is not a (_, PBlock), is ruled out by the type of GetBody.
	return t.isPureBlock(body.Get().Second())
}

// isPureBlock requires a block to be a single return with a pure expression.
// Scala: private[typing] def isPureBlock(block: PBlock): Messages.
func (t *TypeInfoImpl) isPureBlock(block *ast.PBlock) []sourcebase.Message {
	stmts := block.NonEmptyStmts().Values()
	if len(stmts) == 1 {
		if ret, ok := stmts[0].(*ast.PReturn); ok && ret.Exps.Len() == 1 {
			return t.isPureExpr(ret.Exps.Values()[0])
		}
	}
	return sourcebase.ErrorMessage(block, fmt.Sprintf("For now, the body of a pure block is expected to be a single return with a pure expression, got %s instead", memberTypingVector(stmts)), true)
}

// isPurePostcondition: pure members do not change the state, so their postconditions have no pre-state that
// old could refer to.
// Scala: private def isPurePostcondition(spec: PFunctionSpec): Messages.
func (t *TypeInfoImpl) isPurePostcondition(spec *ast.PFunctionSpec) []sourcebase.Message {
	var out []sourcebase.Message
	for _, post := range spec.Posts() {
		out = append(out, t.isPureExpr(post)...)
		for _, n := range append([]ast.PNode{post}, t.allChildren(post)...) {
			out = append(out, t.illegalOldNode(n, "postconditions of pure members")...)
		}
	}
	return out
}

// nonVariadicArguments requires that pure member arguments are not variadic.
// Scala: private[typing] def nonVariadicArguments(args: Vector[PParameter]): Messages.
func (t *TypeInfoImpl) nonVariadicArguments(args []ast.PParameter) []sourcebase.Message {
	var out []sourcebase.Message
	for _, p := range args {
		_, variadic := p.GetType().(*ast.PVariadicType)
		out = append(out, sourcebase.ErrorMessage(p, fmt.Sprintf("Pure members cannot have variadic arguments, but got %v", p), variadic)...)
	}
	return out
}

// LocalImplementationProofs collects the implementation proofs declared in the package.
// Scala: override lazy val localImplementationProofs: Vector[(Type, InterfaceT, Vector[String], Vector[String])].
func (t *TypeInfoImpl) LocalImplementationProofs() []info.ImplementationProof {
	var out []info.ImplementationProof
	for _, program := range t.tree.Root().(*ast.PPackage).Programs.Values() {
		for _, declaration := range program.Declarations.Values() {
			ip, ok := declaration.(*ast.PImplementationProof)
			if !ok {
				continue
			}
			subT, superT := t.SymbType(ip.SubT), t.UnderlyingType().Apply(t.SymbType(ip.SuperT))
			itf, isItf := superT.(*st.InterfaceT)
			if subT == st.UnknownType || !isItf {
				continue
			}
			alias := make([]string, ip.Alias.Len())
			for i, a := range ip.Alias.Values() {
				alias[i] = a.Left.Name
			}
			proofs := make([]string, ip.MemberProofs.Len())
			for i, proof := range ip.MemberProofs.Values() {
				proofs[i] = proof.Id.Name
			}
			out = append(out, info.ImplementationProof{Typ: subT, Itf: itf, Alias: alias, Proofs: proofs})
		}
	}
	return out
}

// wellImplementationProofs depends on which packages are loaded. Only call at the end of type checking.
// It returns either a set of errors caused by invalid or missing implementation proofs (isRight = false),
// or the implementation proofs that have to be generated (isRight = true).
// Scala: def wellImplementationProofs: Either[Messages, Vector[(Type, InterfaceT, MethodImpl, MethodSpec)]].
func (t *TypeInfoImpl) wellImplementationProofs() (missing []info.MissingImplProof, msgs []sourcebase.Message, isRight bool) {
	// the main context reports missing implementation proof for all packages (i.e. all packages that have been parsed & typechecked so far)
	if !t.isMainContext {
		return nil, sourcebase.NoMessages(), false
	}
	// we not only collect the type information for directly imported packages but for all transitively imported ones:
	typeInfos := sortedTypeInfos(t.GetTransitiveTypeInfos())
	var foundRequired, foundGuaranteed []info.ImplementsPair
	for _, ti := range typeInfos {
		foundRequired = append(foundRequired, ti.LocalRequiredImplements()...)
		foundGuaranteed = append(foundGuaranteed, ti.LocalGuaranteedImplements()...)
	}
	// Set difference: distinct required pairs without an equal guaranteed one.
	var allRequiredImplements []info.ImplementsPair
	for _, pair := range foundRequired {
		equal := func(other info.ImplementsPair) bool { return implementsPairEquals(pair, other) }
		if !slices.ContainsFunc(foundGuaranteed, equal) && !slices.ContainsFunc(allRequiredImplements, equal) {
			allRequiredImplements = append(allRequiredImplements, pair)
		}
	}
	if len(allRequiredImplements) == 0 {
		return nil, sourcebase.NoMessages(), false
	}

	// For every required implementation, check that there is at most one proof
	// and if not all predicates are defined, then check that there is a proof.
	var providedImplProofs []info.ImplementationProof
	for _, ti := range typeInfos {
		providedImplProofs = append(providedImplProofs, ti.LocalImplementationProofs()...)
	}
	groupedProofs := make([]groupedProof, len(allRequiredImplements))
	for i, pair := range allRequiredImplements {
		groupedProofs[i].pair = pair
		for _, proof := range providedImplProofs {
			if !implementsPairEquals(pair, info.ImplementsPair{Typ: proof.Typ, Itf: proof.Itf}) {
				continue
			}
			// providedImplProofs is a Set, so equal (alias, proofs) pairs count once.
			if !slices.ContainsFunc(groupedProofs[i].proofs, func(other info.ImplementationProof) bool {
				return slices.Equal(proof.Alias, other.Alias) && slices.Equal(proof.Proofs, other.Proofs)
			}) {
				groupedProofs[i].proofs = append(groupedProofs[i].proofs, proof)
			}
		}
	}

	for _, group := range groupedProofs {
		if len(group.proofs) > 1 {
			return nil, sourcebase.ErrorMessage(group.pair.Itf.Decl(),
				fmt.Sprintf("There is more than one proof for type %v implementing an interface", group.pair.Typ), true), false
		}
	}

	// groupedProofs2 maps (MethodImpl, MethodSpec) to the (Type, InterfaceT) pairs whose proof covers it.
	var groupedProofs2 []implSpecGroup
	for _, group := range groupedProofs {
		if len(group.proofs) == 0 {
			continue
		}
		var covered []implMemberPair // the keys of x; all of its values are group.pair
		for _, methodName := range group.proofs[0].Proofs {
			implMember, _, _ := t.GetMember(group.pair.Typ, methodName)
			itfMember, _, _ := t.GetMember(group.pair.Itf, methodName)
			implSymb, isImpl := implMember.(*st.MethodImpl)
			itfSymb, isSpec := itfMember.(*st.MethodSpec)
			if isImpl && isSpec {
				covered = addImplMemberPair(covered, implMemberPair{impl: implSymb, spec: itfSymb})
			}
		}
		for _, key := range covered {
			idx := slices.IndexFunc(groupedProofs2, func(other implSpecGroup) bool { return other.key.equals(key) })
			if idx < 0 {
				idx = len(groupedProofs2)
				groupedProofs2 = append(groupedProofs2, implSpecGroup{key: key})
			}
			groupedProofs2[idx].values = append(groupedProofs2[idx].values, group.pair)
		}
	}
	// if there is more than one proof for the same pair of implementation and spec (can happen with embedded interfaces)
	var multiples2 []implSpecGroup
	for _, group := range groupedProofs2 {
		if len(group.values) > 1 {
			multiples2 = append(multiples2, group)
		}
	}
	if len(multiples2) > 0 {
		first := multiples2[0].key.impl
		firstNode := first.Context().(info.ExternalTypeInfo).GetTypeInfo().Regular(first.Decl.Id).Rep()
		names := make([]string, len(multiples2))
		for i, group := range multiples2 {
			names[i] = group.key.impl.Decl.Id.Name
		}
		return nil, sourcebase.ErrorMessage(firstNode, fmt.Sprintf("There is more than one proof for %s.", strings.Join(names, ", ")), true), false
	}

	// check that all predicates are defined
	for _, group := range groupedProofs {
		if len(group.proofs) == 0 {
			msgs = append(msgs, t.allPredicatesDefined(group.pair)...)
		}
	}
	if len(msgs) != 0 {
		return nil, msgs, false
	}

	var requiredImplMethAndSuperMeth []implMemberPair
	for _, pair := range allRequiredImplements {
		for _, super := range collectNamedMembers[*st.MethodSpec](t.MemberSet(pair.Itf)) {
			member, _, _ := t.GetMember(pair.Typ, super.name)
			if implSymb, isImpl := member.(*st.MethodImpl); isImpl {
				requiredImplMethAndSuperMeth = addImplMemberPair(requiredImplMethAndSuperMeth, implMemberPair{impl: implSymb, spec: super.member})
			}
		}
	}

	// syntactically detect errors that prevent one method from implementing a spec
	var implErrors []sourcebase.Message
	for _, pair := range requiredImplMethAndSuperMeth {
		implErrors = append(implErrors, t.methodImplMightImplementSpec(pair.impl, pair.spec)...)
	}
	if len(implErrors) != 0 {
		return nil, implErrors, false
	}

	// compute missing implementation proofs
	for _, pair := range requiredImplMethAndSuperMeth {
		if slices.ContainsFunc(groupedProofs2, func(group implSpecGroup) bool { return group.key.equals(pair) }) {
			continue
		}
		missing = append(missing, info.MissingImplProof{
			Typ:  pair.impl.Context().(info.ExternalTypeInfo).SymbType(receiverPType(pair.impl.Decl.Receiver)),
			Itf:  pair.spec.ItfType(),
			Impl: pair.impl,
			Spec: pair.spec,
		})
	}
	return missing, nil, true
}

// allPredicatesDefined is the branch of wellImplementationProofs for a required pair without a proof.
func (t *TypeInfoImpl) allPredicatesDefined(pair info.ImplementsPair) []sourcebase.Message {
	impl, itf := pair.Typ, pair.Itf
	var results []property.PropertyResult
	for _, super := range collectNamedMembers[*st.MPredicateSpec](t.MemberSet(itf)) {
		name, symb := super.name, super.member
		_, _, valid := t.TryMethodLikeLookup(impl, ast.Init(&ast.PIdnUse{Name: name}))
		results = append(results, property.FailedProp(func() string {
			args := symb.Args()
			argTypes := make([]string, len(args))
			for i, arg := range args {
				argTypes[i] = fmt.Sprint(symb.Context().(info.ExternalTypeInfo).TypOfMisc(arg))
			}
			joined, separator := strings.Join(argTypes, ", "), ""
			if len(argTypes) != 0 {
				separator = ", "
			}
			return fmt.Sprintf("predicate %s is not defined for type %v. ", name, impl) +
				fmt.Sprintf("Either declare a predicate 'pred (%v) %s(%s)' ", impl, name, joined) +
				fmt.Sprintf("or declare a predicate 'pred p(%v%s%s)' with some name p and add 'pred %s := p' to the implementation proof.", impl, separator, joined, name)
		}, !valid))
	}
	return property.BigAnd(results).AsReason(t.tree.Root(), func() string {
		return fmt.Sprintf("The code requires that %v implements the interface %v. An implementation proof cannot be inferred because predicate definitions are missing.", impl, itf)
	})
}

// groupedProof is Scala's (impl, itf, Set[(alias, proofs)]) entry.
type groupedProof struct {
	pair   info.ImplementsPair
	proofs []info.ImplementationProof
}

// implMemberPair is Scala's (MethodImpl, MethodSpec) tuple, used as a Map key and a Set element.
type implMemberPair struct {
	impl *st.MethodImpl
	spec *st.MethodSpec
}

// implSpecGroup is one entry of groupedProofs2.
type implSpecGroup struct {
	key    implMemberPair
	values []info.ImplementsPair
}

// equals is the generated equality of `case class MethodImpl(decl, ghost, context)` and
// `case class MethodSpec(spec, itfDef, ghost, context)`; contexts are compared by reference.
func (p implMemberPair) equals(o implMemberPair) bool {
	sameImpl := p.impl == o.impl || p.impl.Ghost() == o.impl.Ghost() && p.impl.Context() == o.impl.Context() &&
		scalaDeclEquals(p.impl.Decl, o.impl.Decl)
	return sameImpl && (p.spec == o.spec || p.spec.Ghost() == o.spec.Ghost() && p.spec.Context() == o.spec.Context() &&
		scalaDeclEquals(p.spec.Spec, o.spec.Spec) && scalaDeclEquals(p.spec.ItfDef, o.spec.ItfDef))
}

// addImplMemberPair is `set + pair`.
func addImplMemberPair(set []implMemberPair, pair implMemberPair) []implMemberPair {
	if slices.ContainsFunc(set, pair.equals) {
		return set
	}
	return append(set, pair)
}

func implementsPairEquals(a, b info.ImplementsPair) bool {
	return scalaTypeEquals(a.Itf, b.Itf) && scalaTypeEquals(a.Typ, b.Typ)
}

func sortedTypeInfos(set map[info.ExternalTypeInfo]struct{}) []info.ExternalTypeInfo {
	out := make([]info.ExternalTypeInfo, 0, len(set))
	for ti := range set {
		out = append(out, ti)
	}
	id := func(ti info.ExternalTypeInfo) string { pkgInfo := ti.PkgInfo(); return pkgInfo.ID() }
	sort.SliceStable(out, func(i, j int) bool { return id(out[i]) < id(out[j]) })
	return out
}

type namedMember[M st.TypeMember] struct {
	name   string
	member M
}

// collectNamedMembers is `set.collect { case (n, m: M) => (n, m) }`, ordered by name.
func collectNamedMembers[M st.TypeMember](set *resolution.AdvancedMemberSet[st.TypeMember]) []namedMember[M] {
	out := resolution.Collect(set, func(name string, member st.TypeMember) (namedMember[M], bool) {
		m, ok := member.(M)
		return namedMember[M]{name: name, member: m}, ok
	})
	sort.Slice(out, func(i, j int) bool { return out[i].name < out[j].name })
	return out
}

// receiverPType is `receiver.typ`.
func receiverPType(receiver ast.PReceiver) ast.PType {
	switch r := receiver.(type) {
	case *ast.PNamedReceiver:
		return r.Typ
	case *ast.PUnnamedReceiver:
		return r.Typ
	default:
		util.Violation(fmt.Sprintf("unexpected receiver %v", receiver))
		return nil
	}
}

// methodImplMightImplementSpec is a syntactic check that a method implementation cannot possibly implement a
// specification. It is useful to provide feedback quickly, before verification.
// Scala: private def methodImplMightImplementSpec(mImpl: MethodImpl, mSpec: MethodSpec): Messages.
func (t *TypeInfoImpl) methodImplMightImplementSpec(mImpl *st.MethodImpl, mSpec *st.MethodSpec) []sourcebase.Message {
	if mSpec.Spec.Spec.TerminationMeasures.Len() > 0 && mImpl.Decl.Spec.TerminationMeasures.Len() == 0 {
		return sourcebase.ErrorMessage(mImpl.Decl.Spec,
			"This method tries to implement a terminating interface method, but it does not provide a termination measure.", true)
	}
	return sourcebase.NoMessages()
}
