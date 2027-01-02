// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/BaseTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl.
//
// Scala composes each well-definedness / typing as `new Attribution with Safety[A, R] with
// Memoization[A, R]`: apply(n) is `if safe(n) memo(compute)(n) else unsafe`, and
// Validity.valid(n) = !invalid(apply(n)). The Go port expresses that directly on a
// CachedAttribute (identity-keyed memoization, like Kiama's attr): Safe gates compute,
// Unsafe is returned otherwise. allChildren was translated in enclosing.go.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

// ValidityMessages mirrors `sealed trait ValidityMessages { def out: Messages; def valid: Boolean }`.
type baseTypingAttrs struct {
	wellDefStmt        WellDefinedness[ast.PStatement]
	wellDefExprAndType WellDefinedness[ast.PExpressionAndType]
	wellDefExpr        WellDefinedness[ast.PExpression]
	wellDefType        WellDefinedness[ast.PType]
	wellDefID          WellDefinedness[ast.PIdnNode]
	wellDefLabel       WellDefinedness[ast.PLabelNode]
	wellDefMisc        WellDefinedness[ast.PMisc]
	wellDefSpec        WellDefinedness[ast.PSpecification]
	wellDefImport      WellDefinedness[ast.PImport]
	wellDefMember      WellDefinedness[ast.PMember]
	wellDefProgram     WellDefinedness[*ast.PProgram]
}

// WellDefStmt etc. expose the typing traits' well-definedness values; each is created by its
// trait file (StmtTyping, ExprTyping, ...) with CreateWellDef and stored on the hub.
func (t *TypeInfoImpl) WellDefStmt() WellDefinedness[ast.PStatement] { return t.stmtWellDefinedness() }
func (t *TypeInfoImpl) WellDefExprAndType() WellDefinedness[ast.PExpressionAndType] {
	return t.exprAndTypeWellDefinedness()
}
func (t *TypeInfoImpl) WellDefExpr() WellDefinedness[ast.PExpression] { return t.exprWellDefinedness() }
func (t *TypeInfoImpl) WellDefType() WellDefinedness[ast.PType] { return t.typeWellDefinedness() }
func (t *TypeInfoImpl) WellDefID() WellDefinedness[ast.PIdnNode] { return t.idWellDefinedness() }
func (t *TypeInfoImpl) WellDefLabel() WellDefinedness[ast.PLabelNode] { return t.labelWellDefinedness() }
func (t *TypeInfoImpl) WellDefMisc() WellDefinedness[ast.PMisc] { return t.miscWellDefinedness() }
func (t *TypeInfoImpl) WellDefSpec() WellDefinedness[ast.PSpecification] {
	t.lazyMu.Lock()
	if t.baseTyping.wellDefSpec.memo == nil {
		t.baseTyping.wellDefSpec = CreateWellDef(t, "wellDefSpec", t.wellDefSpec)
	}
	wellDef := t.baseTyping.wellDefSpec
	t.lazyMu.Unlock()
	return wellDef
}
func (t *TypeInfoImpl) WellDefImport() WellDefinedness[ast.PImport] {
	t.lazyMu.Lock()
	if t.baseTyping.wellDefImport.memo == nil {
		t.baseTyping.wellDefImport = CreateWellDef(t, "wellDefImport", t.wellDefImport)
	}
	wellDef := t.baseTyping.wellDefImport
	t.lazyMu.Unlock()
	return wellDef
}
func (t *TypeInfoImpl) WellDefMember() WellDefinedness[ast.PMember] { return t.memberWellDefinedness() }
func (t *TypeInfoImpl) WellDefProgram() WellDefinedness[*ast.PProgram] {
	t.lazyMu.Lock()
	if t.baseTyping.wellDefProgram.memo == nil {
		t.baseTyping.wellDefProgram = CreateWellDef(t, "wellDefProgram", t.wellDefProgram)
	}
	wellDef := t.baseTyping.wellDefProgram
	t.lazyMu.Unlock()
	return wellDef
}

// ValidityMessages interface
type ValidityMessages interface {
	Out() []sourcebase.Message
	Valid() bool
	isValidityMessages()
}

type validityMessagesMarker struct{}

func (validityMessagesMarker) isValidityMessages() {}

// UnsafeForwardMessage mirrors `private[typing] case object UnsafeForwardMessage`:
// out = noMessages, valid = false.
type UnsafeForwardMessage struct{ validityMessagesMarker }

func (UnsafeForwardMessage) Out() []sourcebase.Message { return sourcebase.NoMessages() }
func (UnsafeForwardMessage) Valid() bool               { return false }

var unsafeForwardMessage ValidityMessages = UnsafeForwardMessage{}

// UnsafeMessage mirrors `private[typing] def unsafeMessage(cond): ValidityMessages = if (cond) UnsafeForwardMessage else LocalMessages(noMessages)`.
func UnsafeMessage(cond bool) ValidityMessages {
	if cond {
		return unsafeForwardMessage
	}
	return LocalMessages(sourcebase.NoMessages())
}

// LocalMessages mirrors `private[typing] case class LocalMessages(out) { valid = out.isEmpty }`.
type LocalMessages struct {
	validityMessagesMarker
	Messages []sourcebase.Message
}

func (l LocalMessages) Out() []sourcebase.Message { return l.Messages }
func (l LocalMessages) Valid() bool               { return len(l.Messages) == 0 }

// ValidityMessagesOf adapts a Messages slice as ValidityMessages.
func ValidityMessagesOf(msgs []sourcebase.Message) ValidityMessages { return LocalMessages{Messages: msgs} }

// WellDefinedness mirrors `trait WellDefinedness[-A] extends Error[A]`, i.e.
// Safety[A, ValidityMessages] with Memoization: apply(n) = if safe(n) compute(n) else unsafe;
// valid(n) = !invalid(apply(n)) with invalid(ret) = !ret.valid.
type WellDefinedness[A any] struct {
	safe    func(A) bool
	compute func(A) ValidityMessages
	memo    *sourcebase.CachedAttribute[A, ValidityMessages]
}

// Apply mirrors Computation.apply through Safety: unsafe when not safe.
func (w WellDefinedness[A]) Apply(n A) ValidityMessages {
	if !w.safe(n) {
		return unsafeForwardMessage
	}
	return w.memo.Apply(n)
}

// Valid mirrors `Validity.valid(n) = !invalid(apply(n))`, Error.invalid(ret) = !ret.valid.
func (w WellDefinedness[A]) Valid(n A) bool { return w.Apply(n).Valid() }

// Out is apply(n).out, the common use in the typing traits.
func (w WellDefinedness[A]) Out(n A) []sourcebase.Message { return w.Apply(n).Out() }

// Errors mirrors `Property.errors(n)(src)` usage on well-definedness: the messages located at src.
func (w WellDefinedness[A]) Errors(n A, src ast.PNode) []sourcebase.Message { return w.Out(n) }

// CreateWellDef mirrors `private[typing] def createWellDef[T](check: T => Messages)`.
func CreateWellDef[A any](t *TypeInfoImpl, name string, check func(A) []sourcebase.Message) WellDefinedness[A] {
	return WellDefinedness[A]{
		safe:    func(n A) bool { return t.ChildrenWellDefined(ast.PNodeOf(n)) },
		compute: func(n A) ValidityMessages { return LocalMessages{Messages: check(n)} },
		memo:    sourcebase.AttrWithName[A](name, func(n A) ValidityMessages { return LocalMessages{Messages: check(n)} }),
	}
}

// CreateWellDefWithValidityMessages mirrors `createWellDefWithValidityMessages[T](check: T => ValidityMessages)`.
func CreateWellDefWithValidityMessages[A any](t *TypeInfoImpl, name string, check func(A) ValidityMessages) WellDefinedness[A] {
	return WellDefinedness[A]{
		safe:    func(n A) bool { return t.ChildrenWellDefined(ast.PNodeOf(n)) },
		compute: check,
		memo:    sourcebase.AttrWithName[A](name, check),
	}
}

// CreateIndependentWellDef mirrors `createIndependentWellDef[T](check: T ==> Messages)(pre: T => Boolean)`:
// safe = pre(n); compute = LocalMessages(check(n) when defined, else noMessages).
func CreateIndependentWellDef[A any](t *TypeInfoImpl, name string, check func(A) ([]sourcebase.Message, bool), pre func(A) bool) WellDefinedness[A] {
	compute := func(n A) ValidityMessages {
		if msgs, defined := check(n); defined {
			return LocalMessages{Messages: msgs}
		}
		return LocalMessages{Messages: sourcebase.NoMessages()}
	}
	return WellDefinedness[A]{safe: pre, compute: compute, memo: sourcebase.AttrWithName[A](name, compute)}
}

// Typing mirrors `trait Typing[-A] extends Safety[A, Type] with Validity[A, Type]`:
// unsafe = UnknownType; invalid(ret) = ret == UnknownType.
type Typing[A any] struct {
	safe    func(A) bool
	compute func(A) st.Type
	memo    *sourcebase.CachedAttribute[A, st.Type]
}

func (ty Typing[A]) Apply(n A) st.Type {
	if !ty.safe(n) {
		return st.UnknownType
	}
	return ty.memo.Apply(n)
}

// Valid mirrors `valid(n) = !invalid(apply(n))` with invalid(ret) = ret == UnknownType.
func (ty Typing[A]) Valid(n A) bool { return ty.Apply(n) != st.UnknownType }

// CreateTyping mirrors `createTyping[T](inference)(wellDef)`: safe = wellDef.valid(n).
func CreateTyping[A any](name string, inference func(A) st.Type, wellDef WellDefinedness[A]) Typing[A] {
	return Typing[A]{safe: wellDef.Valid, compute: inference, memo: sourcebase.AttrWithName[A](name, inference)}
}

// CreateWellDefInference mirrors `createWellDefInference[X, Z](wellDef)(inference): X => Option[Z]`.
// WellDefInference is the returned X => Option[Z], memoized.
type WellDefInference[X any, Z any] struct {
	wellDef   func(X) bool
	memo      *sourcebase.CachedAttribute[X, func() (Z, bool)]
}

func CreateWellDefInference[X any, Z any](name string, wellDef func(X) bool, inference func(X) Z) WellDefInference[X, Z] {
	compute := func(x X) func() (Z, bool) {
		if !wellDef(x) {
			return func() (Z, bool) { var zero Z; return zero, false }
		}
		v := inference(x)
		return func() (Z, bool) { return v, true }
	}
	return WellDefInference[X, Z]{wellDef: wellDef, memo: sourcebase.AttrWithName[X](name, compute)}
}

// Apply returns Option[Z]: (value, defined).
func (w WellDefInference[X, Z]) Apply(x X) (Z, bool) { return w.memo.Apply(x)() }

// PNodeOf converts a typing input (always a frontend node) to ast.PNode for tree queries.
func PNodeOf[A any](n A) ast.PNode {
	p, ok := any(n).(ast.PNode)
	if !ok {
		panic("PNodeOf: typing input is not a frontend node: " + fmt.Sprint(n))
	}
	return p
}

// Children mirrors `private[typing] def children[T <: PNode](n: T): Vector[PNode] = tree.child(n)`.
func (t *TypeInfoImpl) Children(n ast.PNode) []ast.PNode { return t.tree.Child().Apply(n) }

// IsNotADependency mirrors the local `isNotADependency` inside childrenWellDefined (BaseTyping.scala:70-79).
func (t *TypeInfoImpl) IsNotADependency(n ast.PNode) bool {
	switch x := n.(type) {
	case *ast.PDomainAxiom:
		return true
	case *ast.PMethodSig:
		return true
	case *ast.PMPredicateSig:
		return true
	case *ast.PIdnDef:
		// skip well-definedness checks for defined identifiers. This enables the parent node, e.g. the
		// declaration statement, to perform the necessary checks as the parent is not skipped due to an
		// unsafe message from the identifier well-definedness check. See issue #185
		return true
	case *ast.PIdnUnk:
		return t.IsDef(x)
	}
	return false
}

// ChildrenWellDefined mirrors `private[typing] def childrenWellDefined(n: PNode): Boolean`.
func (t *TypeInfoImpl) ChildrenWellDefined(n ast.PNode) bool {
	for _, c := range t.Children(n) {
		if !t.selfWellDefined(c) {
			return false
		}
	}
	return true
}

func (t *TypeInfoImpl) selfWellDefined(n ast.PNode) bool {
	if t.IsNotADependency(n) {
		return true
	}
	switch x := n.(type) {
	case ast.PStatement:
		return t.WellDefStmt().Valid(x)
	case ast.PExpressionAndType:
		return t.WellDefExprAndType().Valid(x)
	case ast.PExpression:
		return t.WellDefExpr().Valid(x)
	case ast.PType:
		return t.WellDefType().Valid(x)
	case ast.PIdnNode:
		return t.WellDefID().Valid(x)
	case ast.PLabelNode:
		return t.WellDefLabel().Valid(x)
	case ast.PMisc:
		return t.WellDefMisc().Valid(x)
	case ast.PSpecification:
		return t.WellDefSpec().Valid(x)
	}
	return t.ChildrenWellDefined(n)
}

// IsWellDefined mirrors `private[typing] def isWellDefined(n: PNode): Boolean`.
func (t *TypeInfoImpl) IsWellDefined(n ast.PNode) bool {
	switch x := n.(type) {
	case ast.PStatement:
		return t.WellDefStmt().Valid(x)
	case ast.PExpressionAndType:
		return t.WellDefExprAndType().Valid(x)
	case ast.PExpression:
		return t.WellDefExpr().Valid(x)
	case ast.PType:
		return t.WellDefType().Valid(x)
	case ast.PIdnNode:
		return t.WellDefID().Valid(x)
	case ast.PLabelNode:
		return t.WellDefLabel().Valid(x)
	case ast.PMisc:
		return t.WellDefMisc().Valid(x)
	case ast.PSpecification:
		return t.WellDefSpec().Valid(x)
	}
	return t.ChildrenWellDefined(n)
}
