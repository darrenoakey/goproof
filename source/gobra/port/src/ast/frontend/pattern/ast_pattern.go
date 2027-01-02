// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/frontend/AstPattern.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// Scala places AstPattern in package ast.frontend while it imports SymbolTable, which
// itself imports ast.frontend. Go packages cannot be mutually recursive, so the pattern
// ADT lives in its own package that imports both. Case-class fields are exported with
// their Scala names; sealed traits become marker interfaces embedded by the structs
// that extend them. Trait bodies (FunctionKind.ghost = symb.ghost, per-class isPure,
// maybeSpec) are given on each struct exactly as Scala states them. Following the port's
// accessor convention (field Typ / GetType), Symbolic's `symb` is the exported field
// Symb plus the accessor GetSymb.
package pattern

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
)

// Pattern mirrors sealed trait Pattern.
type Pattern interface{ isPattern() }

type patternMarker struct{}

func (patternMarker) isPattern() {}

// Symbolic mirrors sealed trait Symbolic { def symb: Regular }.
type Symbolic interface {
	GetSymb() st.Regular
}

// Type mirrors sealed trait Type extends Pattern.
type Type interface {
	Pattern
	isPatternType()
}

type patternTypeMarker struct{ patternMarker }

func (patternTypeMarker) isPatternType() {}

// Expr mirrors sealed trait Expr extends Pattern.
type Expr interface {
	Pattern
	isPatternExpr()
}

type patternExprMarker struct{ patternMarker }

func (patternExprMarker) isPatternExpr() {}

// FunctionLikeCall mirrors sealed trait FunctionLikeCall extends Expr.
type FunctionLikeCall interface {
	Expr
	Args() []ast.PExpression
	MaybeSpec() ast.SourceAstOption[*ast.PClosureSpecInstance]
}

// ClosureSpecTarget mirrors sealed trait ClosureSpecTarget extends Expr with Symbolic:
// an entity that can be the base of a closure spec instance.
type ClosureSpecTarget interface {
	Expr
	Symbolic
	CalleeID() *ast.PIdnUse
	isPatternClosureSpecTarget()
}

type patternClosureSpecTargetMarker struct{ patternExprMarker }

func (patternClosureSpecTargetMarker) isPatternClosureSpecTarget() {}

// FunctionKind mirrors sealed trait FunctionKind extends Expr with Symbolic.
type FunctionKind interface {
	Expr
	Symbolic
	CalleeID() *ast.PIdnUse
	// Ghost is the trait body `symb.ghost`.
	Ghost() bool
	IsPure() bool
	isPatternFunctionKind()
}

type patternFunctionKindMarker struct{ patternExprMarker }

func (patternFunctionKindMarker) isPatternFunctionKind() {}

// BuiltInFunctionKind mirrors sealed trait BuiltInFunctionKind extends FunctionKind.
type BuiltInFunctionKind interface {
	FunctionKind
	isPatternBuiltInFunctionKind()
}

type patternBuiltInFunctionKindMarker struct{ patternFunctionKindMarker }

func (patternBuiltInFunctionKindMarker) isPatternBuiltInFunctionKind() {}

// BuiltInMethodKind mirrors sealed trait BuiltInMethodKind extends BuiltInFunctionKind.
type BuiltInMethodKind interface {
	BuiltInFunctionKind
	isPatternBuiltInMethodKind()
}

type patternBuiltInMethodKindMarker struct{ patternBuiltInFunctionKindMarker }

func (patternBuiltInMethodKindMarker) isPatternBuiltInMethodKind() {}

// Assertion mirrors sealed trait Assertion extends Pattern.
type Assertion interface {
	Pattern
	isPatternAssertion()
}

type patternAssertionMarker struct{ patternMarker }

func (patternAssertionMarker) isPatternAssertion() {}

// PredicateKind mirrors sealed trait PredicateKind extends Assertion.
type PredicateKind interface {
	Assertion
	isPatternPredicateKind()
}

type patternPredicateKindMarker struct{ patternAssertionMarker }

func (patternPredicateKindMarker) isPatternPredicateKind() {}

// SymbolicPredicateKind mirrors SymbolicPredicateKind extends PredicateKind with Symbolic.
type SymbolicPredicateKind interface {
	PredicateKind
	Symbolic
	isPatternSymbolicPredicateKind()
}

type patternSymbolicPredicateKindMarker struct{ patternPredicateKindMarker }

func (patternSymbolicPredicateKindMarker) isPatternSymbolicPredicateKind() {}

// BuiltInPredicateKind mirrors sealed trait BuiltInPredicateKind extends PredicateKind with Symbolic.
type BuiltInPredicateKind interface {
	PredicateKind
	Symbolic
	isPatternBuiltInPredicateKind()
}

type patternBuiltInPredicateKindMarker struct{ patternPredicateKindMarker }

func (patternBuiltInPredicateKindMarker) isPatternBuiltInPredicateKind() {}

type Import struct {
	patternTypeMarker
	Id *ast.PIdnUse
	Symb *st.Import
}

func NewImport(Id *ast.PIdnUse, Symb *st.Import) *Import {
	return &Import{Id: Id, Symb: Symb}
}

func (p *Import) GetSymb() st.Regular { return p.Symb }

type NamedType struct {
	patternTypeMarker
	Id *ast.PIdnUse
	Symb st.ActualTypeEntity
}

func NewNamedType(Id *ast.PIdnUse, Symb st.ActualTypeEntity) *NamedType {
	return &NamedType{Id: Id, Symb: Symb}
}

func (p *NamedType) GetSymb() st.Regular { return p.Symb }

type PointerType struct {
	patternTypeMarker
	Base ast.PType
}

func NewPointerType(Base ast.PType) *PointerType {
	return &PointerType{Base: Base}
}


type AdtClause struct {
	patternTypeMarker
	Id *ast.PIdnUse
	Symb *st.AdtClause
}

func NewAdtClause(Id *ast.PIdnUse, Symb *st.AdtClause) *AdtClause {
	return &AdtClause{Id: Id, Symb: Symb}
}

func (p *AdtClause) GetSymb() st.Regular { return p.Symb }

type BuiltInType struct {
	patternTypeMarker
	Id *ast.PIdnUse
	Symb *st.BuiltInType
}

func NewBuiltInType(Id *ast.PIdnUse, Symb *st.BuiltInType) *BuiltInType {
	return &BuiltInType{Id: Id, Symb: Symb}
}

func (p *BuiltInType) GetSymb() st.Regular { return p.Symb }

type Constant struct {
	patternExprMarker
	Id *ast.PIdnUse
	Symb st.Constant
}

func NewConstant(Id *ast.PIdnUse, Symb st.Constant) *Constant {
	return &Constant{Id: Id, Symb: Symb}
}

func (p *Constant) GetSymb() st.Regular { return p.Symb }

type LocalVariable struct {
	patternExprMarker
	Id *ast.PIdnUse
	Symb st.Variable
}

func NewLocalVariable(Id *ast.PIdnUse, Symb st.Variable) *LocalVariable {
	return &LocalVariable{Id: Id, Symb: Symb}
}

func (p *LocalVariable) GetSymb() st.Regular { return p.Symb }

type GlobalVariable struct {
	patternExprMarker
	Id *ast.PIdnUse
	Symb *st.GlobalVariable
}

func NewGlobalVariable(Id *ast.PIdnUse, Symb *st.GlobalVariable) *GlobalVariable {
	return &GlobalVariable{Id: Id, Symb: Symb}
}

func (p *GlobalVariable) GetSymb() st.Regular { return p.Symb }

type Deref struct {
	patternExprMarker
	Base ast.PExpression
}

func NewDeref(Base ast.PExpression) *Deref {
	return &Deref{Base: Base}
}


type FieldSelection struct {
    sourcePath sourcePatternPathWitness
	patternExprMarker
	Base ast.PExpression
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb st.StructMember
}

func NewFieldSelection(
	Base ast.PExpression,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb st.StructMember,
) *FieldSelection {
	return &FieldSelection{Base: Base, Id: Id, Path: Path, Symb: Symb}
}

func (p *FieldSelection) GetSymb() st.Regular { return p.Symb }

type AdtField struct {
	patternExprMarker
	Base ast.PExpression
	Id *ast.PIdnUse
	Symb st.AdtMember
}

func NewAdtField(
	Base ast.PExpression,
	Id *ast.PIdnUse,
	Symb st.AdtMember,
) *AdtField {
	return &AdtField{Base: Base, Id: Id, Symb: Symb}
}

func (p *AdtField) GetSymb() st.Regular { return p.Symb }

type Conversion struct {
	patternExprMarker
	Typ ast.PType
	Arg ast.PExpression
}

func NewConversion(Typ ast.PType, Arg ast.PExpression) *Conversion {
	return &Conversion{Typ: Typ, Arg: Arg}
}


type FunctionCall struct {
	patternExprMarker
	Callee FunctionKind
	args []ast.PExpression
    sourceArgs sourceCallArgsWitness
}

func NewFunctionCall(Callee FunctionKind, args []ast.PExpression) *FunctionCall {
	return &FunctionCall{Callee: Callee, args: args}
}

func (c *FunctionCall) Args() []ast.PExpression { return c.args }
// MaybeSpec mirrors `override def maybeSpec = None`.
func (c *FunctionCall) MaybeSpec() ast.SourceAstOption[*ast.PClosureSpecInstance] {
	return ast.NewSourceAstNone[*ast.PClosureSpecInstance]()
}

type ClosureCall struct {
    sourceArgs sourceCallArgsWitness
    sourceSpec *ast.PClosureSpecInstance
	patternExprMarker
	Callee ast.PExpression
	args []ast.PExpression
	Spec *ast.PClosureSpecInstance
}

func NewClosureCall(
	Callee ast.PExpression,
	Spec *ast.PClosureSpecInstance,
	args []ast.PExpression,
) *ClosureCall {
	return &ClosureCall{Callee: Callee, args: args, Spec: Spec}
}

func (c *ClosureCall) Args() []ast.PExpression { return c.args }
// MaybeSpec mirrors `override def maybeSpec = Some(spec)`.
func (c *ClosureCall) MaybeSpec() ast.SourceAstOption[*ast.PClosureSpecInstance] {
	return ast.NewSourceAstSome(c.Spec)
}

type ClosureSpec struct {
	patternClosureSpecTargetMarker
	Id *ast.PIdnUse
	Symb *st.ClosureSpec
}

func NewClosureSpec(Id *ast.PIdnUse, Symb *st.ClosureSpec) *ClosureSpec {
	return &ClosureSpec{Id: Id, Symb: Symb}
}

func (p *ClosureSpec) GetSymb() st.Regular { return p.Symb }
func (p *ClosureSpec) CalleeID() *ast.PIdnUse { return p.Id }

type IndexedExp struct {
	patternExprMarker
	Base ast.PExpression
	Index ast.PExpression
}

func NewIndexedExp(Base ast.PExpression, Index ast.PExpression) *IndexedExp {
	return &IndexedExp{Base: Base, Index: Index}
}


type BlankIdentifier struct {
	patternExprMarker
	Decl *ast.PBlankIdentifier
}

func NewBlankIdentifier(Decl *ast.PBlankIdentifier) *BlankIdentifier {
	return &BlankIdentifier{Decl: Decl}
}


type Function struct {
	patternFunctionKindMarker
	Id *ast.PIdnUse
	Symb *st.Function
}

func NewFunction(Id *ast.PIdnUse, Symb *st.Function) *Function {
	return &Function{Id: Id, Symb: Symb}
}

func (p *Function) GetSymb() st.Regular { return p.Symb }
func (p *Function) CalleeID() *ast.PIdnUse { return p.Id }
func (p *Function) Ghost() bool  { return p.Symb.Ghost() }
func (p *Function) IsPure() bool { return p.Symb.IsPure() }

type Closure struct {
	patternFunctionKindMarker
	patternClosureSpecTargetMarker
	Id *ast.PIdnUse
	Symb *st.Closure
}

func NewClosure(Id *ast.PIdnUse, Symb *st.Closure) *Closure {
	return &Closure{Id: Id, Symb: Symb}
}

// Explicit forwarders: Closure embeds patternFunctionKindMarker and patternClosureSpecTargetMarker,
// both of which embed patternExprMarker, so Go reports isPattern/isPatternExpr as ambiguous at
// the same depth. Scala's single inherited definition is restated once here.
func (*Closure) isPatternExpr() {}
func (*Closure) isPattern() {}

func (p *Closure) GetSymb() st.Regular { return p.Symb }
func (p *Closure) CalleeID() *ast.PIdnUse { return p.Id }
func (p *Closure) Ghost() bool  { return p.Symb.Ghost() }
func (p *Closure) IsPure() bool { return p.Symb.IsPure() }

type DomainFunction struct {
	patternFunctionKindMarker
	Id *ast.PIdnUse
	Symb *st.DomainFunction
}

func NewDomainFunction(Id *ast.PIdnUse, Symb *st.DomainFunction) *DomainFunction {
	return &DomainFunction{Id: Id, Symb: Symb}
}

func (p *DomainFunction) GetSymb() st.Regular { return p.Symb }
func (p *DomainFunction) CalleeID() *ast.PIdnUse { return p.Id }
func (p *DomainFunction) Ghost() bool  { return p.Symb.Ghost() }
func (p *DomainFunction) IsPure() bool { return true }

type ReceivedMethod struct {
    sourcePath sourcePatternPathWitness
	patternFunctionKindMarker
	Recv ast.PExpression
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb st.Method
}

func NewReceivedMethod(
	Recv ast.PExpression,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb st.Method,
) *ReceivedMethod {
	return &ReceivedMethod{Recv: Recv, Id: Id, Path: Path, Symb: Symb}
}

func (p *ReceivedMethod) GetSymb() st.Regular { return p.Symb }
func (p *ReceivedMethod) CalleeID() *ast.PIdnUse { return p.Id }
func (p *ReceivedMethod) Ghost() bool  { return p.Symb.Ghost() }
func (p *ReceivedMethod) IsPure() bool { return p.Symb.IsPure() }

type ImplicitlyReceivedInterfaceMethod struct {
	patternFunctionKindMarker
	Id *ast.PIdnUse
	Symb *st.MethodSpec
}

func NewImplicitlyReceivedInterfaceMethod(Id *ast.PIdnUse, Symb *st.MethodSpec) *ImplicitlyReceivedInterfaceMethod {
	return &ImplicitlyReceivedInterfaceMethod{Id: Id, Symb: Symb}
}

func (p *ImplicitlyReceivedInterfaceMethod) GetSymb() st.Regular { return p.Symb }
func (p *ImplicitlyReceivedInterfaceMethod) CalleeID() *ast.PIdnUse { return p.Id }
func (p *ImplicitlyReceivedInterfaceMethod) Ghost() bool  { return p.Symb.Ghost() }
func (p *ImplicitlyReceivedInterfaceMethod) IsPure() bool { return p.Symb.IsPure() }

type MethodExpr struct {
    sourcePath sourcePatternPathWitness
	patternFunctionKindMarker
	Typ ast.PType
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb st.Method
}

func NewMethodExpr(
	Typ ast.PType,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb st.Method,
) *MethodExpr {
	return &MethodExpr{Typ: Typ, Id: Id, Path: Path, Symb: Symb}
}

func (p *MethodExpr) GetSymb() st.Regular { return p.Symb }
func (p *MethodExpr) CalleeID() *ast.PIdnUse { return p.Id }
func (p *MethodExpr) Ghost() bool  { return p.Symb.Ghost() }
func (p *MethodExpr) IsPure() bool { return p.Symb.IsPure() }

type BuiltInFunction struct {
	patternBuiltInFunctionKindMarker
	Id *ast.PIdnUse
	Symb *st.BuiltInFunction
}

func NewBuiltInFunction(Id *ast.PIdnUse, Symb *st.BuiltInFunction) *BuiltInFunction {
	return &BuiltInFunction{Id: Id, Symb: Symb}
}

func (p *BuiltInFunction) GetSymb() st.Regular { return p.Symb }
func (p *BuiltInFunction) CalleeID() *ast.PIdnUse { return p.Id }
func (p *BuiltInFunction) Ghost() bool  { return p.Symb.Ghost() }
func (p *BuiltInFunction) IsPure() bool { return p.Symb.IsPure() }

type BuiltInReceivedMethod struct {
    sourcePath sourcePatternPathWitness
	patternBuiltInMethodKindMarker
	Recv ast.PExpression
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb *st.BuiltInMethod
}

func NewBuiltInReceivedMethod(
	Recv ast.PExpression,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb *st.BuiltInMethod,
) *BuiltInReceivedMethod {
	return &BuiltInReceivedMethod{Recv: Recv, Id: Id, Path: Path, Symb: Symb}
}

func (p *BuiltInReceivedMethod) GetSymb() st.Regular { return p.Symb }
func (p *BuiltInReceivedMethod) CalleeID() *ast.PIdnUse { return p.Id }
func (p *BuiltInReceivedMethod) Ghost() bool  { return p.Symb.Ghost() }
func (p *BuiltInReceivedMethod) IsPure() bool { return p.Symb.IsPure() }

type BuiltInMethodExpr struct {
    sourcePath sourcePatternPathWitness
	patternBuiltInMethodKindMarker
	Typ ast.PType
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb *st.BuiltInMethod
}

func NewBuiltInMethodExpr(
	Typ ast.PType,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb *st.BuiltInMethod,
) *BuiltInMethodExpr {
	return &BuiltInMethodExpr{Typ: Typ, Id: Id, Path: Path, Symb: Symb}
}

func (p *BuiltInMethodExpr) GetSymb() st.Regular { return p.Symb }
func (p *BuiltInMethodExpr) CalleeID() *ast.PIdnUse { return p.Id }
func (p *BuiltInMethodExpr) Ghost() bool  { return p.Symb.Ghost() }
func (p *BuiltInMethodExpr) IsPure() bool { return p.Symb.IsPure() }

type PredicateCall struct {
	patternAssertionMarker
	Predicate PredicateKind
	Args []ast.PExpression
    sourceArgs sourceCallArgsWitness
}

func NewPredicateCall(Predicate PredicateKind, Args []ast.PExpression) *PredicateCall {
	return &PredicateCall{Predicate: Predicate, Args: Args}
}


type Predicate struct {
	patternSymbolicPredicateKindMarker
	Id *ast.PIdnUse
	Symb *st.FPredicate
}

func NewPredicate(Id *ast.PIdnUse, Symb *st.FPredicate) *Predicate {
	return &Predicate{Id: Id, Symb: Symb}
}

func (p *Predicate) GetSymb() st.Regular { return p.Symb }

type ReceivedPredicate struct {
    sourcePath sourcePatternPathWitness
	patternSymbolicPredicateKindMarker
	Recv ast.PExpression
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb st.MPredicate
}

func NewReceivedPredicate(
	Recv ast.PExpression,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb st.MPredicate,
) *ReceivedPredicate {
	return &ReceivedPredicate{Recv: Recv, Id: Id, Path: Path, Symb: Symb}
}

func (p *ReceivedPredicate) GetSymb() st.Regular { return p.Symb }

type ImplicitlyReceivedInterfacePredicate struct {
	patternSymbolicPredicateKindMarker
	Id *ast.PIdnUse
	Symb *st.MPredicateSpec
}

func NewImplicitlyReceivedInterfacePredicate(Id *ast.PIdnUse, Symb *st.MPredicateSpec) *ImplicitlyReceivedInterfacePredicate {
	return &ImplicitlyReceivedInterfacePredicate{Id: Id, Symb: Symb}
}

func (p *ImplicitlyReceivedInterfacePredicate) GetSymb() st.Regular { return p.Symb }

type PredicateExpr struct {
    sourcePath sourcePatternPathWitness
	patternSymbolicPredicateKindMarker
	Typ ast.PType
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb st.MPredicate
}

func NewPredicateExpr(
	Typ ast.PType,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb st.MPredicate,
) *PredicateExpr {
	return &PredicateExpr{Typ: Typ, Id: Id, Path: Path, Symb: Symb}
}

func (p *PredicateExpr) GetSymb() st.Regular { return p.Symb }

type PredExprInstance struct {
    sourceArgs sourceCallArgsWitness
    sourceType *st.PredT
	patternPredicateKindMarker
	Base ast.PExpression
	Args []ast.PExpression
	Typ *st.PredT
}

func NewPredExprInstance(
	Base ast.PExpression,
	Args []ast.PExpression,
	Typ *st.PredT,
) *PredExprInstance {
	return &PredExprInstance{Base: Base, Args: Args, Typ: Typ}
}


type BuiltInPredicate struct {
	patternBuiltInPredicateKindMarker
	Id *ast.PIdnUse
	Symb *st.BuiltInFPredicate
}

func NewBuiltInPredicate(Id *ast.PIdnUse, Symb *st.BuiltInFPredicate) *BuiltInPredicate {
	return &BuiltInPredicate{Id: Id, Symb: Symb}
}

func (p *BuiltInPredicate) GetSymb() st.Regular { return p.Symb }

type BuiltInReceivedPredicate struct {
    sourcePath sourcePatternPathWitness
	patternBuiltInPredicateKindMarker
	Recv ast.PExpression
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb *st.BuiltInMPredicate
}

func NewBuiltInReceivedPredicate(
	Recv ast.PExpression,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb *st.BuiltInMPredicate,
) *BuiltInReceivedPredicate {
	return &BuiltInReceivedPredicate{Recv: Recv, Id: Id, Path: Path, Symb: Symb}
}

func (p *BuiltInReceivedPredicate) GetSymb() st.Regular { return p.Symb }

type BuiltInPredicateExpr struct {
    sourcePath sourcePatternPathWitness
	patternBuiltInPredicateKindMarker
	Typ ast.PType
	Id *ast.PIdnUse
	Path []resolution.MemberPath
	Symb *st.BuiltInMPredicate
}

func NewBuiltInPredicateExpr(
	Typ ast.PType,
	Id *ast.PIdnUse,
	Path []resolution.MemberPath,
	Symb *st.BuiltInMPredicate,
) *BuiltInPredicateExpr {
	return &BuiltInPredicateExpr{Typ: Typ, Id: Id, Path: Path, Symb: Symb}
}

func (p *BuiltInPredicateExpr) GetSymb() st.Regular { return p.Symb }
