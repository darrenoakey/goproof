// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/Expression.scala

package silver

import (
	"fmt"
	"math/big"
	"regexp"
	"strings"

	"gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
)

// Exp is the common ancestor of all expressions.
type Exp interface {
	Hashable
	Typed
	Positioned
	Infoed
	TransformableErrors
	PrettyExpression
	Is_Exp()
	// Simplified: var simplified: Option[Exp].
	Simplified() rt.Option[Exp]
	SetSimplified(v rt.Option[Exp])
	// IsPure: lazy val isPure = Expressions.isPure(this).
	IsPure() bool
	IsHeapDependent(p *Program) bool
	IsTopLevelHeapDependent(p *Program) bool
	WhenInhaling() Exp
	WhenExhaling() Exp
	SubExps() []Exp
	TopLevelConjuncts() []Exp
	GetMetadata() []any
}

// expBase holds the state and shared behaviour of the Exp trait.
type expBase struct {
    sourceDerivedCollection *sourceDerivedCollectionOwner
	PosInfoBase
	simplified    rt.Option[Exp]
    sourceSimplifiedOwner Exp
    sourceSimplified sourceoption.Option[Exp]
	isPure        rt.Lazy[bool]
    sourceQuantifiedPureKnown bool // under the same isPure lazy lock
	whenInhaling  rt.Lazy[Exp]
	whenExhaling  rt.Lazy[Exp]
    sourcePermissionWhenInhalingKnown bool // same actual Lazy lock
    sourcePermissionWhenExhalingKnown bool
	subExps       rt.Lazy[[]Exp]
    sourceParsedSubExps sourcewriterlist.List[Exp]
	topLevelConjs rt.Lazy[[]Exp]
 sourceTopLevelConjs sourcewriterlist.List[Exp]
	toString      rt.Lazy[string]
 sourceTerminationStringKnown bool
 sourceTerminationString string
}

func (*expBase) Is_Exp()              {}
func (*expBase) Is_PrettyExpression() {}

// Simplified is var simplified: Option[Exp] = None.
func (b *expBase) Simplified() rt.Option[Exp]     { return b.simplified }
func (b *expBase) SetSimplified(v rt.Option[Exp]) { b.simplified = v; b.sourceSimplified=sourceoption.Option[Exp]{} }

// IsPure is lazy val isPure = Expressions.isPure(this).
func (b *expBase) IsPure() bool {
    if q,ok:=b.Self().(QuantifiedExp);ok&&ScopedSourceLibraryQuantifierMarked(q){
        result,known:=b.scopedSourceQuantifiedPure();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source quantifier purity"})};return result
    }
	return b.isPure.Get(func() bool { return Expressions.IsPure(b.Self().(Exp)) })
}

// IsHeapDependent is def isHeapDependent(p: Program) = Expressions.isHeapDependent(this, p).
func (b *expBase) IsHeapDependent(p *Program) bool {
	return Expressions.IsHeapDependent(b.Self().(Exp), p)
}

// IsTopLevelHeapDependent is def isTopLevelHeapDependent(p: Program) = Expressions.isTopLevelHeapDependent(this, p).
func (b *expBase) IsTopLevelHeapDependent(p *Program) bool {
	return Expressions.IsTopLevelHeapDependent(b.Self().(Exp), p)
}

// WhenInhaling returns a representation of this expression as it looks when it is used as a proof obligation, i.e. all
// InhaleExhaleExp are replaced by the inhale part.
func (b *expBase) WhenInhaling() Exp {
	return b.whenInhaling.Get(func() Exp { return Expressions.WhenInhaling(b.Self().(Exp)) })
}

// WhenExhaling returns a representation of this expression as it looks when it is used as a proof obligation, i.e. all
// InhaleExhaleExp are replaced by the exhale part.
func (b *expBase) WhenExhaling() Exp {
	return b.whenExhaling.Get(func() Exp { return Expressions.WhenExhaling(b.Self().(Exp)) })
}

// SubExps returns the subexpressions of this expression.
func (b *expBase) SubExps() []Exp {
	return b.subExps.Get(func() []Exp { return Expressions.SubExps(b.Self().(Exp)) })
}

// GetMetadata: override def getMetadata: Seq[Any] = Seq(pos, info, errT).
func (b *expBase) GetMetadata() []any {
	self := b.Self().(Exp)
	return []any{self.Pos(), self.Info(), self.ErrT()}
}

// TopLevelConjuncts: lazy val topLevelConjuncts = Expressions.topLevelConjuncts(this).
func (b *expBase) TopLevelConjuncts() []Exp {
 if b.sourceTopLevelConjs.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"source top-level conjuncts native projection held"})}
	return b.topLevelConjs.Get(func() []Exp { return Expressions.TopLevelConjuncts(b.Self().(Exp)) })
}

// expLineBreaks is the Java pattern "\n\\s*".
var expLineBreaks = regexp.MustCompile("\n[ \t\n\\x0B\f\r]*")

// String: override lazy val toString.
func (b *expBase) String() string {
	return b.toString.Get(func() string {
		// Carbon relies on expression pretty-printing resulting in a string without line breaks,
		// so for the special case of directly converting an expression to a string, we remove all line breaks
		// the pretty printer might have inserted.
		return expLineBreaks.ReplaceAllString(b.HashableBase.String(), " ")
	})
}

// Typed is provided to make Exp a Typed; the concrete expressions shadow it with their own Typ.
func (b *expBase) Typ() Type {
	panic(rt.NewRuntimeException("expBase.Typ called on a type without its own Typ"))
}
func (b *expBase) IsSubtype(other Type) bool   { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *expBase) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(b.Self().(Typed), other) }

// Lhs is the trait of expressions which can appear on the left hand side of an assignment.
type Lhs interface {
	Exp
	Is_Lhs()
}

// lhsBase provides the shared behaviour of Lhs.
type lhsBase struct{}

func (*lhsBase) Is_Lhs() {}

// Literal is the common super trait for all kinds of literals.
type Literal interface {
	Exp
	Is_Literal()
}

type literalBase struct {
	expBase
}

func (*literalBase) Is_Literal() {}

// PossibleTrigger labels expression nodes as potentially valid trigger terms for quantifiers.
type PossibleTrigger interface {
	Exp
	Is_PossibleTrigger()
	GetArgs() []Exp
	WithArgs(args []Exp) PossibleTrigger
}

// ForbiddenInTrigger labels expressions that may not be used in triggers.
type ForbiddenInTrigger interface {
	Exp
	Is_ForbiddenInTrigger()
}

type forbiddenInTriggerBase struct{}

func (*forbiddenInTriggerBase) Is_ForbiddenInTrigger() {}

// FuncLikeApp is the common ancestor of Domain Function applications and Function applications.
type FuncLikeApp interface {
	Exp
	Is_FuncLikeApp()
	Func() func(*Program) FuncLike
	Callee() string
	Args() []Exp
	Funcname() string
}

// AbstractDomainFuncApp is the common superclass for domain functions with arbitrary parameters and
// return type, binary and unary operations are a special case.
type AbstractDomainFuncApp interface {
	FuncLikeApp
	Is_AbstractDomainFuncApp()
}

// DomainOpExp is Expressions with a unary or binary operator.
type DomainOpExp interface {
	AbstractDomainFuncApp
	Is_DomainOpExp()
}

// EqualityCmp is a common class for equality and inequality comparisons.
type EqualityCmp interface {
	BinExp
	PrettyBinaryExpression
	Is_EqualityCmp()
	Op() string
	Priority() int
	Fixity() Fixity
	Typ() Type
	IsSubtype(other Type) bool
	IsSubtype2(other Typed) bool
}

// BinExp is binary expressions of any kind (whether or not they belong to a domain).
type BinExp interface {
	Exp
	PrettyBinaryExpression
	Is_BinExp()
	Args() []Exp
	Args2() []Exp
	Left() Exp
	Right() Exp
}

// UnExp is unary expressions of any kind (whether or not they belong to a domain).
type UnExp interface {
	Exp
	Is_UnExp()
	Args() []Exp
	Args2() []Exp
	Exp() Exp
}

// DomainBinExp is the common superclass for binary expressions that belong to a domain.
type DomainBinExp interface {
	BinExp
	DomainOpExp
	Is_DomainBinExp()
	Funct() BinOp
	Funcname() string
	FormalArgs() []AnyLocalVarDecl
	Op() string
	Fixity() Fixity
	Priority() int
	Typ() Type
}

// DomainUnExp is the common superclass for unary expressions that belong to a domain.
type DomainUnExp interface {
	PrettyUnaryExpression
	DomainOpExp
	UnExp
	ForbiddenInTrigger
	Is_DomainUnExp()
	Funct() UnOp
	Funcname() string
	Typ() Type
	FormalArgs() []AnyLocalVarDecl
	Op() string
	Fixity() Fixity
	Priority() int
}

// ExtensionExp is generic expression trait for extending the AST.
type ExtensionExp interface {
	Exp
	Is_ExtensionExp()
	ExtensionIsPure() bool
	ExtensionSubnodes() []Node
	Typ() Type
	VerifyExtExp() VerificationResult
	PrettyPrint() Cont
	ExtensionIsValidTrigger() bool
	ExtensionIsForbiddenInTrigger() bool
}

// ---- BinExp / UnExp / DomainBinExp / DomainUnExp bases

// binExpBase holds the shared behaviour of BinExp.
type binExpBase struct {
	expBase
	priorityVal rt.Lazy[int]
	fixityVal   rt.Lazy[Fixity]
}

func (*binExpBase) Is_BinExp()                   {}
func (*binExpBase) Is_PrettyOperatorExpression() {}
func (*binExpBase) Is_PrettyBinaryExpression()   {}

func (b *binExpBase) Args2() []Exp {
	s := b.Self().(BinExp)
	return []Exp{s.Left(), s.Right()}
}

// Args: lazy val args = List(left, right)
func (b *binExpBase) Args() []Exp { return b.Self().(BinExp).Args2() }

// unExpBase holds the shared behaviour of UnExp.
type unExpBase struct {
	expBase
 argsOriginal rt.Lazy[any]
 sourceUnaryArgs sourcewriterlist.List[Exp]
}

func (*unExpBase) Is_UnExp()                    {}

func (b *unExpBase) Args2() []Exp {
	return []Exp{b.Self().(UnExp).Exp()}
}

// Args: lazy val args = List(exp)
func (b *unExpBase) Args() []Exp {
 x:=b.Self().(UnExp)
 if sourceUnaryArgumentAdmitted(x){v,k:=b.sourceUnaryArguments();if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source unary args"})};return v.Values()}
 return b.argsOriginal.Get(func()any{return x.Args2()}).([]Exp)
}

// equalityCmpBase is the shared base of EqualityCmp.
type equalityCmpBase struct {
	binExpBase
	op          string
	left        Exp
	right       Exp
	priorityVal rt.Lazy[int]
	fixityVal   rt.Lazy[Fixity]
	typ         rt.Lazy[Type]
}

func (b *equalityCmpBase) Left() Exp       { return b.left }
func (b *equalityCmpBase) Right() Exp      { return b.right }
func (b *equalityCmpBase) Args2() []Exp    { return []Exp{b.left, b.right} }
func (b *equalityCmpBase) Is_EqualityCmp() {}
func (b *equalityCmpBase) Op() string      { return b.op }
func (b *equalityCmpBase) Priority() int {
	return b.priorityVal.Get(func() int { return 6 })
}
func (b *equalityCmpBase) Fixity() Fixity {
	return b.fixityVal.Get(func() Fixity { return NewInfix(NonAssociative) })
}
func (b *equalityCmpBase) Typ() Type {
	return b.typ.Get(func() Type { return Bool })
}
func (b *equalityCmpBase) IsSubtype(other Type) bool { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *equalityCmpBase) IsSubtype2(other Typed) bool {
	return Typed_IsSubtype2(b.Self().(Typed), other)
}

// Typed base for expressions whose type is fixed by their operator.
func (b *binExpBase) IsSubtype(other Type) bool   { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *binExpBase) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(b.Self().(Typed), other) }
func (b *unExpBase) IsSubtype(other Type) bool    { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *unExpBase) IsSubtype2(other Typed) bool  { return Typed_IsSubtype2(b.Self().(Typed), other) }

// domainBinExpBase is the shared base of DomainBinExp.
type domainBinExpBase struct {
	binExpBase
	funct    BinOp
	funcname string
}

func (b *domainBinExpBase) Is_DomainBinExp()          {}
func (b *domainBinExpBase) Is_DomainOpExp()           {}
func (b *domainBinExpBase) Is_AbstractDomainFuncApp() {}
func (b *domainBinExpBase) Is_FuncLikeApp()           {}
func (b *domainBinExpBase) Funct() BinOp              { return b.funct }
func (b *domainBinExpBase) Func() func(*Program) FuncLike {
	return func(*Program) FuncLike { return b.funct }
}
func (b *domainBinExpBase) Funcname() string              { return b.funct.Name() }
func (b *domainBinExpBase) FormalArgs() []AnyLocalVarDecl { return b.funct.FormalArgs() }
func (b *domainBinExpBase) Op() string                    { return b.funct.Op() }
func (b *domainBinExpBase) Fixity() Fixity                { return b.funct.Fixity() }
func (b *domainBinExpBase) Priority() int                 { return b.funct.Priority() }
func (b *domainBinExpBase) Typ() Type                     { return b.funct.Typ() }
func (b *domainBinExpBase) Callee() string                { return b.funct.Name() }

// domainUnExpBase is the shared base of DomainUnExp.
type domainUnExpBase struct {
	unExpBase
	forbiddenInTriggerBase
	funct    UnOp
	funcname string
}

func (b *domainUnExpBase) Is_DomainUnExp()           {}
func (*domainUnExpBase) Is_PrettyOperatorExpression() {}
func (*domainUnExpBase) Is_PrettyUnaryExpression()    {}
func (b *domainUnExpBase) Is_DomainOpExp()           {}
func (b *domainUnExpBase) Is_AbstractDomainFuncApp() {}
func (b *domainUnExpBase) Is_FuncLikeApp()           {}
func (b *domainUnExpBase) Funct() UnOp               { return b.funct }
func (b *domainUnExpBase) Func() func(*Program) FuncLike {
	return func(*Program) FuncLike { return b.funct }
}
func (b *domainUnExpBase) Funcname() string              { return b.funct.Name() }
func (b *domainUnExpBase) Typ() Type                     { return b.funct.Typ() }
func (b *domainUnExpBase) FormalArgs() []AnyLocalVarDecl { return b.funct.FormalArgs() }
func (b *domainUnExpBase) Op() string                    { return b.funct.Op() }
func (b *domainUnExpBase) Fixity() Fixity                { return b.funct.Fixity() }
func (b *domainUnExpBase) Priority() int                 { return b.funct.Priority() }
func (b *domainUnExpBase) Callee() string                { return b.funct.Name() }

// litBinBase is the shared body of the DomainBinExp case classes: a binary expression of a
// fixed operator plus its two operands.
type litBinBase struct {
	domainBinExpBase
	left  Exp
	right Exp
}

func (b *litBinBase) Left() Exp                { return b.left }
func (b *litBinBase) Right() Exp               { return b.right }
func (b *litBinBase) Args2() []Exp             { return []Exp{b.left, b.right} }

// --- Arithmetic expressions

// Add is the case class Add(left, right) extends DomainBinExp(AddOp) with ForbiddenInTrigger.
type Add struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewAdd(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *Add {
	x := &Add{}
	x.left, x.right = left, right
	x.funct = AddOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Add) ProductPrefix() string  { return "Add" }
func (x *Add) ProductElements() []any { return []any{x.left, x.right} }
func (x *Add) ConstructFrom(args []any) any {
	return NewAdd(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Sub is the case class Sub(left, right) extends DomainBinExp(SubOp) with ForbiddenInTrigger.
type Sub struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewSub(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *Sub {
	x := &Sub{}
	x.left, x.right = left, right
	x.funct = SubOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*Sub) ProductPrefix() string    { return "Sub" }
func (x *Sub) ProductElements() []any { return []any{x.left, x.right} }
func (*Sub) ConstructFrom(args []any) any {
	return NewSub(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Mul is the case class Mul(left, right) extends DomainBinExp(MulOp) with ForbiddenInTrigger.
type Mul struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewMul(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *Mul {
	x := &Mul{}
	x.left, x.right = left, right
	x.funct = MulOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*Mul) ProductPrefix() string    { return "Mul" }
func (x *Mul) ProductElements() []any { return []any{x.left, x.right} }
func (*Mul) ConstructFrom(args []any) any {
	return NewMul(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Div is the case class Div(left, right) extends DomainBinExp(DivOp) with ForbiddenInTrigger.
type Div struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewDiv(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *Div {
	x := &Div{}
	x.left, x.right = left, right
	x.funct = DivOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*Div) ProductPrefix() string    { return "Div" }
func (x *Div) ProductElements() []any { return []any{x.left, x.right} }
func (*Div) ConstructFrom(args []any) any {
	return NewDiv(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Mod is the case class Mod(left, right) extends DomainBinExp(ModOp) with ForbiddenInTrigger.
type Mod struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewMod(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *Mod {
	x := &Mod{}
	x.left, x.right = left, right
	x.funct = ModOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*Mod) ProductPrefix() string    { return "Mod" }
func (x *Mod) ProductElements() []any { return []any{x.left, x.right} }
func (*Mod) ConstructFrom(args []any) any {
	return NewMod(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// LtCmp is the case class LtCmp(left, right) extends DomainBinExp(LtOp) with ForbiddenInTrigger.
type LtCmp struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewLtCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *LtCmp {
	x := &LtCmp{}
	x.left, x.right = left, right
	x.funct = LtOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*LtCmp) ProductPrefix() string    { return "LtCmp" }
func (x *LtCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*LtCmp) ConstructFrom(args []any) any {
	return NewLtCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// LeCmp is the case class LeCmp(left, right) extends DomainBinExp(LeOp) with ForbiddenInTrigger.
type LeCmp struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewLeCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *LeCmp {
	x := &LeCmp{}
	x.left, x.right = left, right
	x.funct = LeOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*LeCmp) ProductPrefix() string    { return "LeCmp" }
func (x *LeCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*LeCmp) ConstructFrom(args []any) any {
	return NewLeCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// GtCmp is the case class GtCmp(left, right) extends DomainBinExp(GtOp) with ForbiddenInTrigger.
type GtCmp struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewGtCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *GtCmp {
	x := &GtCmp{}
	x.left, x.right = left, right
	x.funct = GtOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*GtCmp) ProductPrefix() string    { return "GtCmp" }
func (x *GtCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*GtCmp) ConstructFrom(args []any) any {
	return NewGtCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// GeCmp is the case class GeCmp(left, right) extends DomainBinExp(GeOp) with ForbiddenInTrigger.
type GeCmp struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewGeCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *GeCmp {
	x := &GeCmp{}
	x.left, x.right = left, right
	x.funct = GeOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*GeCmp) ProductPrefix() string    { return "GeCmp" }
func (x *GeCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*GeCmp) ConstructFrom(args []any) any {
	return NewGeCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Equality and non-equality (defined for all types)

// EqCmp is the case class EqCmp(left, right) extends EqualityCmp("==") with ForbiddenInTrigger.
type EqCmp struct {
	equalityCmpBase
	forbiddenInTriggerBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewEqCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *EqCmp {
	x := &EqCmp{}
	x.left, x.right = left, right
	x.op = "=="
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *EqCmp) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			Consistency.CheckPure(x.left),
			Consistency.CheckPure(x.right),
			statement_errIfMsg(!rt.Equal(x.left.Typ(), x.right.Typ()), func() string { return fmt.Sprintf("expected the same type, but got %s and %s", rt.Str(x.left.Typ()), rt.Str(x.right.Typ())) }, x.left.Pos()),
		)
	})
}
func (*EqCmp) ProductPrefix() string    { return "EqCmp" }
func (x *EqCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*EqCmp) ConstructFrom(args []any) any {
	return NewEqCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// NeCmp is the case class NeCmp(left, right) extends EqualityCmp("!=") with ForbiddenInTrigger.
type NeCmp struct {
	equalityCmpBase
	forbiddenInTriggerBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewNeCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *NeCmp {
	x := &NeCmp{}
	x.left, x.right = left, right
	x.op = "!="
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *NeCmp) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			Consistency.CheckPure(x.left),
			Consistency.CheckPure(x.right),
			statement_errIfMsg(!rt.Equal(x.left.Typ(), x.right.Typ()), func() string { return fmt.Sprintf("expected the same type, but got %s and %s", rt.Str(x.left.Typ()), rt.Str(x.right.Typ())) }, x.left.Pos()),
		)
	})
}
func (*NeCmp) ProductPrefix() string    { return "NeCmp" }
func (x *NeCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*NeCmp) ConstructFrom(args []any) any {
	return NewNeCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Literals

// IntLit is the case class IntLit(i: BigInt) extends Literal.
type IntLit struct {
	literalBase
	i   *big.Int
	typ rt.Lazy[Type]
}

func NewIntLit(i *big.Int, pos Position, info Info, errT ErrorTrafo) *IntLit {
	x := &IntLit{i: i}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *IntLit) I() *big.Int { return x.i }
func (x *IntLit) Typ() Type {
	return x.typ.Get(func() Type { return Int })
}
func (x *IntLit) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *IntLit) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*IntLit) ProductPrefix() string         { return "IntLit" }
func (x *IntLit) ProductElements() []any      { return []any{x.i} }
func (*IntLit) ConstructFrom(args []any) any {
	return NewIntLit(rt.As[*big.Int](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// --- Unary domain operators

// Minus is the case class Minus(exp: Exp) extends DomainUnExp(NegOp).
type Minus struct {
	domainUnExpBase
	exp Exp
}

func NewMinus(exp Exp, pos Position, info Info, errT ErrorTrafo) *Minus {
	x := &Minus{exp: exp}
	x.funct = NegOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Minus) Exp() Exp               { return x.exp }
func (x *Minus) Exp2() PrettyExpression { return x.exp.(PrettyExpression) }
func (*Minus) ProductPrefix() string    { return "Minus" }
func (x *Minus) ProductElements() []any { return []any{x.exp} }
func (*Minus) ConstructFrom(args []any) any {
	return NewMinus(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// --- Boolean expressions

// Or is the case class Or(left, right) extends DomainBinExp(OrOp) with ForbiddenInTrigger.
type Or struct {
	litBinBase
	forbiddenInTriggerBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewOr(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *Or {
	x := &Or{}
	x.left, x.right = left, right
	x.funct = OrOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Or) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(Consistency.CheckPure(x.left), Consistency.CheckPure(x.right))
	})
}
func (*Or) ProductPrefix() string    { return "Or" }
func (x *Or) ProductElements() []any { return []any{x.left, x.right} }
func (*Or) ConstructFrom(args []any) any {
	return NewOr(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// And is the case class And(left, right) extends DomainBinExp(AndOp) with ForbiddenInTrigger.
type And struct {
	litBinBase
	forbiddenInTriggerBase
}

func NewAnd(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *And {
	x := &And{}
	x.left, x.right = left, right
	x.funct = AndOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*And) ProductPrefix() string    { return "And" }
func (x *And) ProductElements() []any { return []any{x.left, x.right} }
func (*And) ConstructFrom(args []any) any {
	return NewAnd(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Implies is the case class Implies(left, right) extends DomainBinExp(ImpliesOp) with ForbiddenInTrigger.
type Implies struct {
	litBinBase
	forbiddenInTriggerBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewImplies(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *Implies {
	x := &Implies{}
	x.left, x.right = left, right
	x.funct = ImpliesOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Implies) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return Consistency.CheckPure(x.left)
	})
}
func (*Implies) ProductPrefix() string    { return "Implies" }
func (x *Implies) ProductElements() []any { return []any{x.left, x.right} }
func (*Implies) ConstructFrom(args []any) any {
	return NewImplies(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// MagicWandStructure is the object MagicWandStructure: type MagicWandStructure = MagicWand.
type MagicWandStructureT struct{ _ byte }

var MagicWandStructure = &MagicWandStructureT{}

// MagicWand is the case class MagicWand(left, right) extends DomainBinExp(MagicWandOp) with
// Resource with ResourceAccess with AccessPredicate.
//
// [2018-10-08 Malte] Magic wands are currently not wrapped in acc(...); to account for that,
// a `MagicWand` is currently both a `ResourceAccess` and an `AccessPredicate`.
// It is also a `Resource` because we do not declare wands separately from wand instances, in
// contrast to e.g. fields and predicates.
type MagicWand struct {
	domainBinExpBase
	left  Exp
	right Exp
	perm  Exp
	typ   rt.Lazy[Type]
}

func NewMagicWand(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *MagicWand {
	x := &MagicWand{left: left, right: right}
	x.funct = MagicWandOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	// val perm: Exp = FullPerm()(pos, NoInfo, NoTrafos)
	x.perm = NewFullPerm(pos, NoInfo, NoTrafos)
	return x
}

func (x *MagicWand) Left() Exp                { return x.left }
func (x *MagicWand) Right() Exp               { return x.right }
func (x *MagicWand) Args2() []Exp             { return []Exp{x.left, x.right} }

func (x *MagicWand) Is_Resource()        {}
func (x *MagicWand) Is_ResourceAccess()  {}
func (x *MagicWand) Is_AccessPredicate() {}

// Res: override def res(p: Program): Resource = this
func (x *MagicWand) Res(p *Program) Resource { return x }

// Loc: def loc: ResourceAccess = this
func (x *MagicWand) Loc() ResourceAccess { return x }

func (x *MagicWand) Perm() Exp { return x.perm }

// Typ: override val typ: Wand.type = Wand
func (x *MagicWand) Typ() Type {
	return x.typ.Get(func() Type { return Wand })
}

// ArgsP: override def args(p: Program) = subexpressionsToEvaluate(p)
func (x *MagicWand) ArgsP(p *Program) []Exp { return x.SubexpressionsToEvaluate(p) }

// SubexpressionsToEvaluate collects expressions that can/are to be evaluated in a fixed state.
func (x *MagicWand) SubexpressionsToEvaluate(p *Program) []Exp {
	/* The code collects expressions that can/are to be evaluated in a fixed state, i.e.
	 * a state that is known when this method is called.
	 * Among other things, such expressions may not be heap-dependent (unless they are nested
	 * under old-expressions) and they may not contain bound (e.g. quantified) variables.
	 *
	 * I [Malte] tried using our new AST transformation framework, in particular a Visitor and a
	 * Query, but the former doesn't return anything (it could be executed for its side-effect,
	 * though) and the latter doesn't take a context. We should change that.
	 */

	var collected []Exp

	var goFunc func(root Exp, boundVariables rt.Set[*LocalVar])
	goFunc = func(root Exp, boundVariables rt.Set[*LocalVar]) {
		Node_VisitWithContextManually(root, boundVariables, func(boundVariables rt.Set[*LocalVar]) rt.PF[Node, struct{}] {
			return func(n Node) (struct{}, bool) {
				switch v := n.(type) {
				case *Let:
					goFunc(v.Exp(), boundVariables)
					goFunc(v.Body(), boundVariables.Plus(v.Variable().LocalVar()))
					//go(body.replace(v.localVar, e), boundVariables) //AS: I don't think this would do the right think w.r.t. let around old
					return struct{}{}, true
				case QuantifiedExp:
					newContext := boundVariables.PlusAll(rt.Map1(v.Variables(), func(d *LocalVarDecl) *LocalVar { return d.LocalVar() }))
					for _, ch := range v.Children() {
						if e, ok := ch.(Exp); ok {
							goFunc(e, newContext)
						}
					}
					return struct{}{}, true
				}
				if e, ok := n.(Exp); ok {
					if !Expressions.DependsOnCurrentHeap(e, p, true) && !rt.Exists(boundVariables.ToSeq(), func(v *LocalVar) bool { return e.Contains(v) }) {
						collected = append(collected, e)
						return struct{}{}, true
					}
				}
				return struct{}{}, false
			}
		})
	}

	goFunc(x, rt.SetOf[*LocalVar]())
	return collected
}

// Structure transforms the wand into a canonical form suitable for comparison.
//
// Upstream default: uniqueNames = false.
func (x *MagicWand) Structure(p *Program, uniqueNames bool) *MagicWand {
	/* High-level idea: take the input wand (`this`) and perform a sequence of
	 * substitutions that transform the wand into a canonical form suitable for
	 * checking whether or not a given state provides a particular wand.
	 *
	 * The substitutions are:
	 *   - Replace holes in the wand (subexpressions to evaluate) by local variables
	 *     whose names are the type of the hole. E.g. "n + 1" is replaced by an
	 *     artificial variable with name "int" and similarly, "n < m" by "bool".
	 *   - Bound variables are given canonical names based on their depth/level
	 *     of nesting in the overall wand. E.g. the subexpression
	 *     "(forall x, y :: b1(x, y) ==> forall z :: b2(x, y, z)) && (let v == (0) in v == 0)"
	 *     is transformed into
	 *     "(forall q1, q2 :: b1(q1, q2) ==> forall q3 :: b2(q1, q2, q3)) && (let q1 == (0) in q1 == 0)".
	 *
	 * Wands transformed in this way can be compared for equality as follows: an initial
	 * syntactic comparison can be used to check if the wands match structurally, a subsequent
	 * semantic comparison of their arguments (the values that go into the wands' holes) then
	 * ensures that the wands are actually (i.e. semantically) equivalent.
	 */
	subexpressionsToEvaluate := x.SubexpressionsToEvaluate(p)

	type Bindings = rt.Map[string, int]

	name := func(typ Type, index int) string { return fmt.Sprintf("%s_%d", rt.Str(typ), index) }

	extendBindings := func(bindings Bindings, extension []*LocalVarDecl) Bindings {
		count := bindings.Len()
		var extras []rt.Tuple2[string, int]
		for _, decl := range extension {
			count += 1
			extras = append(extras, rt.T2(decl.Name(), count))
		}
		return bindings.PlusPlus(rt.MapOf(extras...))
	}

	renameDecls := func(decls []*LocalVarDecl, bindings Bindings) []*LocalVarDecl {
		return rt.Map1(decls, func(decl *LocalVarDecl) *LocalVarDecl {
			return NewLocalVarDecl(name(decl.Typ(), bindings.Apply(decl.Name())), decl.Typ(), decl.Pos(), decl.Info(), decl.ErrT())
		})
	}

	uniqueNameIndex := -1
	tr := StrategyBuilder.Context[Node, Bindings](func(t rt.Tuple2[Node, *ContextC[Node, Bindings]]) (rt.Tuple2[Node, *ContextC[Node, Bindings]], bool) {
		n, c := t.F1, t.F2
		switch v := n.(type) {
		case Exp:
			if rt.Exists(subexpressionsToEvaluate, func(e Exp) bool { return rt.Equal(e, v) }) {
				var suffix string
				if uniqueNames {
					uniqueNameIndex += 1
					suffix = fmt.Sprintf("%d", uniqueNameIndex)
				}
				varName := rt.Str(v.Typ()) + suffix
				return rt.T2[Node, *ContextC[Node, Bindings]](NewLocalVar(varName, v.Typ(), NoPosition, NoInfo, NoTrafos), c), true
			}
		}
		switch v := n.(type) {
		case QuantifiedExp:
			/* NOTE: This case, i.e. the transformation case, is reached before the
			 *       corresponding case in the context update function (defined below)
			 *       is reached. This unfortunately means that we have to duplicate work,
			 *       i.e. we have to compute the new bindings twice.
			 */
			ctx := c.C()
			bindings := extendBindings(ctx, v.Variables())
			variables := renameDecls(v.Variables(), bindings)
			return rt.T2[Node, *ContextC[Node, Bindings]](v.WithVariables(variables), c.UpdateContext(extendBindings(ctx, v.Variables()))), true
		case *Let:
			ctx := c.C()
			oldVars := []*LocalVarDecl{v.Variable()}
			bindings := extendBindings(ctx, oldVars)
			variables := renameDecls(oldVars, bindings)
			return rt.T2[Node, *ContextC[Node, Bindings]](NewLet(variables[0], v.Exp(), v.Body(), v.Pos(), v.Info(), v.ErrT()), c.UpdateContext(extendBindings(ctx, oldVars))), true
		case *LocalVar:
			ctx := c.C()
			if index, ok := ctx.Lookup(v.Name()); ok {
				return rt.T2[Node, *ContextC[Node, Bindings]](NewLocalVar(name(v.Typ(), index), v.Typ(), v.Pos(), v.Info(), v.ErrT()), c), true
			}
			return rt.T2[Node, *ContextC[Node, Bindings]](v, c), true
		}
		return rt.T2[Node, *ContextC[Node, Bindings]](n, c), false
	}, rt.EmptyMap[string, int](), Traverse.TopDown())

	return rt.As[*MagicWand](tr.Execute(x))
}

// IsValid: override def isValid: Boolean.
func (x *MagicWand) IsValid() bool {
	if Node_Contains2[*ForPerm](x.left) || Node_Contains2[*ForPerm](x.right) {
		return false
	}
	if len(Node_DeepCollect(x.left, func(n Node) (*Forall, bool) {
		q, ok := n.(*Forall)
		return q, ok && !q.IsPure()
	})) > 0 {
		return false
	}
	if len(Node_DeepCollect(x.right, func(n Node) (*Forall, bool) {
		q, ok := n.(*Forall)
		return q, ok && !q.IsPure()
	})) > 0 {
		return false
	}
	return true
}

func (*MagicWand) ProductPrefix() string    { return "MagicWand" }
func (x *MagicWand) ProductElements() []any { return []any{x.left, x.right} }
func (*MagicWand) ConstructFrom(args []any) any {
	return NewMagicWand(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Not is the case class Not(exp: Exp) extends DomainUnExp(NotOp).
type Not struct {
	domainUnExpBase
	exp   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewNot(exp Exp, pos Position, info Info, errT ErrorTrafo) *Not {
	x := &Not{exp: exp}
	x.funct = NotOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Not) Exp() Exp               { return x.exp }
func (x *Not) Exp2() PrettyExpression { return x.exp.(PrettyExpression) }
func (x *Not) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError { return Consistency.CheckPure(x.exp) })
}
func (*Not) ProductPrefix() string    { return "Not" }
func (x *Not) ProductElements() []any { return []any{x.exp} }
func (*Not) ConstructFrom(args []any) any {
	return NewNot(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// BoolLit is the abstract class BoolLit(val value: Boolean) extends Literal.
type BoolLit interface {
	Literal
	Is_BoolLit()
	Value() bool
	Typ() Type
	IsSubtype(other Type) bool
	IsSubtype2(other Typed) bool
}

type boolLitBase struct {
	literalBase
	value bool
	typ   rt.Lazy[Type]
}

func (b *boolLitBase) Is_BoolLit()                 {}
func (b *boolLitBase) Value() bool                 { return b.value }
func (b *boolLitBase) Typ() Type                   { return b.typ.Get(func() Type { return Bool }) }
func (b *boolLitBase) IsSubtype(other Type) bool   { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *boolLitBase) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(b.Self().(Typed), other) }

// BoolLitObjT is the companion object BoolLit.
type BoolLitObjT struct{ _ byte }

var BoolLitObj = &BoolLitObjT{}

// Unapply: def unapply(b: BoolLit) = Some(b.value)
func (*BoolLitObjT) Unapply(b BoolLit) rt.Option[bool] {
	return rt.Some(b.Value())
}

// Apply: def apply(b: Boolean)(pos, info, errT) = if (b) TrueLit()(...) else FalseLit()(...)
func (*BoolLitObjT) Apply(b bool, pos Position, info Info, errT ErrorTrafo) BoolLit {
	if b {
		return NewTrueLit(pos, info, errT)
	}
	return NewFalseLit(pos, info, errT)
}

// TrueLit is the case class TrueLit() extends BoolLit(true).
type TrueLit struct {
 sourcePropertyLiteral *sourcePropertyLiteralOwner
	boolLitBase
}

func NewTrueLit(pos Position, info Info, errT ErrorTrafo) *TrueLit {
	x := &TrueLit{}
	x.value = true
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*TrueLit) ProductPrefix() string  { return "TrueLit" }
func (*TrueLit) ProductElements() []any { return nil }
func (*TrueLit) ConstructFrom(args []any) any {
	return NewTrueLit(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}

// FalseLit is the case class FalseLit() extends BoolLit(false).
type FalseLit struct {
 sourcePropertyLiteral *sourcePropertyLiteralOwner
	boolLitBase
}

func NewFalseLit(pos Position, info Info, errT ErrorTrafo) *FalseLit {
	x := &FalseLit{}
	x.value = false
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*FalseLit) ProductPrefix() string  { return "FalseLit" }
func (*FalseLit) ProductElements() []any { return nil }
func (*FalseLit) ConstructFrom(args []any) any {
	return NewFalseLit(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}

// NullLit is the case class NullLit() extends Literal.
type NullLit struct {
 sourcePropertyLiteral *sourcePropertyLiteralOwner
	literalBase
	typ rt.Lazy[Type]
}

func NewNullLit(pos Position, info Info, errT ErrorTrafo) *NullLit {
	x := &NullLit{}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *NullLit) Typ() Type {
	return x.typ.Get(func() Type { return Ref })
}
func (x *NullLit) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *NullLit) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*NullLit) ProductPrefix() string         { return "NullLit" }
func (*NullLit) ProductElements() []any        { return nil }
func (*NullLit) ConstructFrom(args []any) any {
	return NewNullLit(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}

// RefLit is a reference literal denoting a concrete reference value. `name` is the backend-internal
// identifier of the reference (e.g. "$Ref!val!1"). This node exists only for representing
// counterexamples; it is not part of parseable Viper and must not appear in a program AST.
type RefLit struct {
	literalBase
	name string
	typ  rt.Lazy[Type]
}

func NewRefLit(name string, pos Position, info Info, errT ErrorTrafo) *RefLit {
	x := &RefLit{name: name}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *RefLit) Name() string { return x.name }
func (x *RefLit) Typ() Type {
	return x.typ.Get(func() Type { return Ref })
}
func (x *RefLit) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *RefLit) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*RefLit) ProductPrefix() string         { return "RefLit" }
func (x *RefLit) ProductElements() []any      { return []any{x.name} }
func (*RefLit) ConstructFrom(args []any) any {
	return NewRefLit(rt.As[string](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// BackendValueLit is a literal for a value that has no representable Viper literal (e.g. an uninterpreted domain
// element or an otherwise opaque backend value). `value` is the backend-internal string
// representation. Like RefLit, this node exists only for representing counterexamples.
type BackendValueLit struct {
	literalBase
	value string
	typ   Type
}

func NewBackendValueLit(value string, typ Type, pos Position, info Info, errT ErrorTrafo) *BackendValueLit {
	x := &BackendValueLit{value: value, typ: typ}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *BackendValueLit) Value() string               { return x.value }
func (x *BackendValueLit) Typ() Type                   { return x.typ }
func (x *BackendValueLit) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *BackendValueLit) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*BackendValueLit) ProductPrefix() string         { return "BackendValueLit" }
func (x *BackendValueLit) ProductElements() []any      { return []any{x.value, x.typ} }
func (*BackendValueLit) ConstructFrom(args []any) any {
	return NewBackendValueLit(rt.As[string](args[0]), rt.As[Type](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Accessibility predicates

// AccessPredicate is a common trait for accessibility predicates.
type AccessPredicate interface {
	Exp
	Is_AccessPredicate()
	Res(p *Program) Resource
	Loc() ResourceAccess
	Perm() Exp
}

// AccessPredicateObjT is the companion object AccessPredicate.
type AccessPredicateObjT struct{ _ byte }

var AccessPredicateObj = &AccessPredicateObjT{}

func (*AccessPredicateObjT) Unapply(a AccessPredicate) rt.Option[rt.Tuple2[ResourceAccess, Exp]] {
	return rt.Some(rt.T2(a.Loc(), a.Perm()))
}

// FieldAccessPredicate is an accessibility predicate for a field location.
type FieldAccessPredicate struct {
	expBase
    sourcePermissionOption *scopedSourceAccessPermissionOption
	loc     *FieldAccess
	permExp rt.Option[Exp]
	perm    Exp
	typ     Type
	check   rt.Lazy[[]*ConsistencyError]
}

func NewFieldAccessPredicate(loc *FieldAccess, permExp rt.Option[Exp], pos Position, info Info, errT ErrorTrafo) *FieldAccessPredicate {
	x := &FieldAccessPredicate{loc: loc, permExp: permExp}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	x.perm = permExp.GetOrElse(func() Exp { return NewFullPerm(pos, NoInfo, NoTrafos) })
	x.typ = Bool
	return x
}

func (x *FieldAccessPredicate) Is_AccessPredicate()         {}
func (x *FieldAccessPredicate) Loc() ResourceAccess         { return x.loc }
func (x *FieldAccessPredicate) PermExp() rt.Option[Exp]     { return x.permExp }
func (x *FieldAccessPredicate) Perm() Exp                   { return x.perm }
func (x *FieldAccessPredicate) Typ() Type                   { return x.typ }
func (x *FieldAccessPredicate) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *FieldAccessPredicate) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }

// Res: def res(p: Program): Resource = loc.res(p)
func (x *FieldAccessPredicate) Res(p *Program) Resource { return x.loc.Res(p) }

func (x *FieldAccessPredicate) Check() []*ConsistencyError {
    if ScopedSourceAccessPermissionMarked(x){return sourceAccessOptionCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		if !x.perm.IsSubtype(Perm) {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Permission amount parameter of access predicate must be of Perm type, but found %s", rt.Str(x.perm.Typ())), x.perm.Pos())}
		}
		return nil
	})
}
func (*FieldAccessPredicate) ProductPrefix() string    { return "FieldAccessPredicate" }
func (x *FieldAccessPredicate) ProductElements() []any { return []any{x.loc, x.permExp} }
func (*FieldAccessPredicate) ConstructFrom(args []any) any {
	return NewFieldAccessPredicate(rt.As[*FieldAccess](args[0]), rt.CastOption[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PredicateAccessPredicate is an accessibility predicate for a predicate location.
type PredicateAccessPredicate struct {
	expBase
    sourcePermissionOption *scopedSourceAccessPermissionOption
	loc     *PredicateAccess
	permExp rt.Option[Exp]
	perm    Exp
	typ     Type
	check   rt.Lazy[[]*ConsistencyError]
}

func NewPredicateAccessPredicate(loc *PredicateAccess, permExp rt.Option[Exp], pos Position, info Info, errT ErrorTrafo) *PredicateAccessPredicate {
	x := &PredicateAccessPredicate{loc: loc, permExp: permExp}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	x.perm = permExp.GetOrElse(func() Exp { return NewFullPerm(pos, NoInfo, NoTrafos) })
	x.typ = Bool
	return x
}

func (x *PredicateAccessPredicate) Is_AccessPredicate()         {}
func (x *PredicateAccessPredicate) Loc() ResourceAccess         { return x.loc }
func (x *PredicateAccessPredicate) PermExp() rt.Option[Exp]     { return x.permExp }
func (x *PredicateAccessPredicate) Perm() Exp                   { return x.perm }
func (x *PredicateAccessPredicate) Typ() Type                   { return x.typ }
func (x *PredicateAccessPredicate) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PredicateAccessPredicate) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *PredicateAccessPredicate) Res(p *Program) Resource     { return x.loc.Res(p) }
func (x *PredicateAccessPredicate) Check() []*ConsistencyError {
    if ScopedSourceAccessPermissionMarked(x){return sourceAccessOptionCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		if !x.perm.IsSubtype(Perm) {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Permission amount parameter of access predicate must be of Perm type, but found %s", rt.Str(x.perm.Typ())), x.perm.Pos())}
		}
		return nil
	})
}
func (*PredicateAccessPredicate) ProductPrefix() string    { return "PredicateAccessPredicate" }
func (x *PredicateAccessPredicate) ProductElements() []any { return []any{x.loc, x.permExp} }
func (*PredicateAccessPredicate) ConstructFrom(args []any) any {
	return NewPredicateAccessPredicate(rt.As[*PredicateAccess](args[0]), rt.CastOption[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Inhale exhale expressions

// InhaleExhaleExp is treated as `in` if it appears as an assumption and as `ex` if it appears as a
// proof obligation.
type InhaleExhaleExp struct {
	expBase
	in    Exp
	ex    Exp
	typ   Type
	check rt.Lazy[[]*ConsistencyError]
}

func NewInhaleExhaleExp(in Exp, ex Exp, pos Position, info Info, errT ErrorTrafo) *InhaleExhaleExp {
	x := &InhaleExhaleExp{in: in, ex: ex}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	x.typ = Bool
	return x
}

func (x *InhaleExhaleExp) In() Exp                     { return x.in }
func (x *InhaleExhaleExp) Ex() Exp                     { return x.ex }
func (x *InhaleExhaleExp) Typ() Type                   { return x.typ }
func (x *InhaleExhaleExp) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *InhaleExhaleExp) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *InhaleExhaleExp) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIfMsg(!x.in.Typ().IsSubtype(Bool), func() string { return fmt.Sprintf("First parameter to inhale-exhale assertion must be of Bool type, but found %s", rt.Str(x.in.Typ())) }, x.in.Pos()),
			statement_errIfMsg(!x.ex.Typ().IsSubtype(Bool), func() string { return fmt.Sprintf("Second parameter to inhale-exhale assertion must be of Bool type, but found %s", rt.Str(x.ex.Typ())) }, x.ex.Pos()),
		)
	})
}
func (*InhaleExhaleExp) ProductPrefix() string    { return "InhaleExhaleExp" }
func (x *InhaleExhaleExp) ProductElements() []any { return []any{x.in, x.ex} }
func (*InhaleExhaleExp) ConstructFrom(args []any) any {
	return NewInhaleExhaleExp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Permissions

// PermExp is a common trait for expressions of type permission.
type PermExp interface {
	Exp
	Is_PermExp()
	Typ() Type
	IsSubtype(other Type) bool
	IsSubtype2(other Typed) bool
}

type permExpBase struct {
	expBase
	typ rt.Lazy[Type]
}

func (*permExpBase) Is_PermExp()                   {}
func (b *permExpBase) Typ() Type                   { return b.typ.Get(func() Type { return Perm }) }
func (b *permExpBase) IsSubtype(other Type) bool   { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *permExpBase) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(b.Self().(Typed), other) }

// WildcardPerm is case class WildcardPerm() extends PermExp.
type WildcardPerm struct {
	permExpBase
}

func NewWildcardPerm(pos Position, info Info, errT ErrorTrafo) *WildcardPerm {
	x := &WildcardPerm{}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*WildcardPerm) ProductPrefix() string  { return "WildcardPerm" }
func (*WildcardPerm) ProductElements() []any { return nil }
func (*WildcardPerm) ConstructFrom(args []any) any {
	return NewWildcardPerm(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}

// AbstractConcretePerm is the abstract superclass for concrete permissions.
type AbstractConcretePerm interface {
	PermExp
	Is_AbstractConcretePerm()
	Numerator() *big.Int
	Denominator() *big.Int
}

type abstractConcretePermBase struct {
 sourcePropertyPerm *sourcePropertyPermOwner
	permExpBase
	numerator   *big.Int
	denominator *big.Int
}

func (*abstractConcretePermBase) Is_AbstractConcretePerm() {}
func (b *abstractConcretePermBase) Numerator() *big.Int    { if b.sourcePropertyPerm!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PropertyInterpreter permission raw BigInt held"})};return b.numerator }
func (b *abstractConcretePermBase) Denominator() *big.Int  { if b.sourcePropertyPerm!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PropertyInterpreter permission raw BigInt held"})};return b.denominator }

// FullPerm is case class FullPerm() extends AbstractConcretePerm(1, 1).
type FullPerm struct {
	abstractConcretePermBase
}

func NewFullPerm(pos Position, info Info, errT ErrorTrafo) *FullPerm {
	x := &FullPerm{}
	x.numerator = big.NewInt(1)
	x.denominator = big.NewInt(1)
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*FullPerm) ProductPrefix() string  { return "FullPerm" }
func (*FullPerm) ProductElements() []any { return nil }
func (*FullPerm) ConstructFrom(args []any) any {
	return NewFullPerm(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}

// NoPerm is case class NoPerm() extends AbstractConcretePerm(0, 1).
type NoPerm struct {
	abstractConcretePermBase
}

func NewNoPerm(pos Position, info Info, errT ErrorTrafo) *NoPerm {
	x := &NoPerm{}
	x.numerator = big.NewInt(0)
	x.denominator = big.NewInt(1)
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*NoPerm) ProductPrefix() string  { return "NoPerm" }
func (*NoPerm) ProductElements() []any { return nil }
func (*NoPerm) ConstructFrom(args []any) any {
	return NewNoPerm(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}

// EpsilonPerm is case class EpsilonPerm() extends PermExp.
type EpsilonPerm struct {
	permExpBase
}

func NewEpsilonPerm(pos Position, info Info, errT ErrorTrafo) *EpsilonPerm {
	x := &EpsilonPerm{}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*EpsilonPerm) ProductPrefix() string  { return "EpsilonPerm" }
func (*EpsilonPerm) ProductElements() []any { return nil }
func (*EpsilonPerm) ConstructFrom(args []any) any {
	return NewEpsilonPerm(rt.As[Position](args[0]), rt.As[Info](args[1]), rt.As[ErrorTrafo](args[2]))
}

// FractionalPerm is case class FractionalPerm(left, right) extends DomainBinExp(FracOp) with PermExp with ForbiddenInTrigger.
type FractionalPerm struct {
	litBinBase
	forbiddenInTriggerBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewFractionalPerm(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *FractionalPerm {
	x := &FractionalPerm{}
	x.left, x.right = left, right
	x.funct = FracOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*FractionalPerm) Is_PermExp() {}

func (x *FractionalPerm) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIfMsg(!rt.Equal(x.left.Typ(), Int), func() string { return fmt.Sprintf("Numerator type of fractional permission must be Int, but found %s", rt.Str(x.left.Typ())) }, x.left.Pos()),
			statement_errIfMsg(!rt.Equal(x.right.Typ(), Int), func() string { return fmt.Sprintf("Denominator type of fractional permission must be Int, but found %s", rt.Str(x.right.Typ())) }, x.right.Pos()),
		)
	})
}
func (*FractionalPerm) ProductPrefix() string    { return "FractionalPerm" }
func (x *FractionalPerm) ProductElements() []any { return []any{x.left, x.right} }
func (*FractionalPerm) ConstructFrom(args []any) any {
	return NewFractionalPerm(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PermDiv is case class PermDiv(left, right) extends DomainBinExp(PermDivOp) with PermExp with ForbiddenInTrigger.
type PermDiv struct {
	litBinBase
	forbiddenInTriggerBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewPermDiv(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermDiv {
	x := &PermDiv{}
	x.left, x.right = left, right
	x.funct = PermDivOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermDiv) Is_PermExp() {}
func (x *PermDiv) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIfMsg(!rt.Equal(x.left.Typ(), Perm), func() string { return fmt.Sprintf("First parameter of permission division expression must be Perm, but found %s", rt.Str(x.left.Typ())) }, x.left.Pos()),
			statement_errIfMsg(!rt.Equal(x.right.Typ(), Int), func() string { return fmt.Sprintf("Second parameter of permission division expression must be Int, but found %s", rt.Str(x.right.Typ())) }, x.right.Pos()),
		)
	})
}
func (*PermDiv) ProductPrefix() string    { return "PermDiv" }
func (x *PermDiv) ProductElements() []any { return []any{x.left, x.right} }
func (*PermDiv) ConstructFrom(args []any) any {
	return NewPermDiv(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PermPermDiv is case class PermPermDiv(left, right) extends DomainBinExp(PermDivOp) with PermExp with ForbiddenInTrigger.
type PermPermDiv struct {
	litBinBase
	forbiddenInTriggerBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewPermPermDiv(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermPermDiv {
	x := &PermPermDiv{}
	x.left, x.right = left, right
	x.funct = PermDivOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermPermDiv) Is_PermExp() {}
func (x *PermPermDiv) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIfMsg(!rt.Equal(x.left.Typ(), Perm), func() string { return fmt.Sprintf("First parameter of permission division expression must be Perm, but found %s", rt.Str(x.left.Typ())) }, x.left.Pos()),
			statement_errIfMsg(!rt.Equal(x.right.Typ(), Perm), func() string { return fmt.Sprintf("Second parameter of permission-permission division expression must be Perm, but found %s", rt.Str(x.right.Typ())) }, x.right.Pos()),
		)
	})
}
func (*PermPermDiv) ProductPrefix() string    { return "PermPermDiv" }
func (x *PermPermDiv) ProductElements() []any { return []any{x.left, x.right} }
func (*PermPermDiv) ConstructFrom(args []any) any {
	return NewPermPermDiv(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// CurrentPerm is case class CurrentPerm(res: ResourceAccess) extends PermExp.
type CurrentPerm struct {
	permExpBase
	res ResourceAccess
}

func NewCurrentPerm(res ResourceAccess, pos Position, info Info, errT ErrorTrafo) *CurrentPerm {
	x := &CurrentPerm{res: res}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *CurrentPerm) Res() ResourceAccess    { return x.res }
func (*CurrentPerm) ProductPrefix() string    { return "CurrentPerm" }
func (x *CurrentPerm) ProductElements() []any { return []any{x.res} }
func (*CurrentPerm) ConstructFrom(args []any) any {
	return NewCurrentPerm(rt.As[ResourceAccess](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// PermMinus is case class PermMinus(exp: Exp) extends DomainUnExp(PermNegOp) with PermExp.
type PermMinus struct {
	domainUnExpBase
	exp Exp
}

func NewPermMinus(exp Exp, pos Position, info Info, errT ErrorTrafo) *PermMinus {
	x := &PermMinus{exp: exp}
	x.funct = PermNegOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermMinus) Is_PermExp()              {}
func (x *PermMinus) Exp() Exp               { return x.exp }
func (x *PermMinus) Exp2() PrettyExpression { return x.exp.(PrettyExpression) }
func (*PermMinus) ProductPrefix() string    { return "PermMinus" }
func (x *PermMinus) ProductElements() []any { return []any{x.exp} }
func (*PermMinus) ConstructFrom(args []any) any {
	return NewPermMinus(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// permBinBase describes a PermExp binary DomainBinExp case class without extra behaviour.
type permBinBase struct {
	litBinBase
	forbiddenInTriggerBase
}

func (*permBinBase) Is_PermExp() {}

// PermAdd is case class PermAdd(left, right) extends DomainBinExp(PermAddOp) with PermExp with ForbiddenInTrigger.
type PermAdd struct{ permBinBase }

func NewPermAdd(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermAdd {
	x := &PermAdd{}
	x.left, x.right = left, right
	x.funct = PermAddOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermAdd) ProductPrefix() string    { return "PermAdd" }
func (x *PermAdd) ProductElements() []any { return []any{x.left, x.right} }
func (*PermAdd) ConstructFrom(args []any) any {
	return NewPermAdd(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PermSub is case class PermSub(left, right) extends DomainBinExp(PermSubOp) with PermExp with ForbiddenInTrigger.
type PermSub struct{ permBinBase }

func NewPermSub(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermSub {
	x := &PermSub{}
	x.left, x.right = left, right
	x.funct = PermSubOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermSub) ProductPrefix() string    { return "PermSub" }
func (x *PermSub) ProductElements() []any { return []any{x.left, x.right} }
func (*PermSub) ConstructFrom(args []any) any {
	return NewPermSub(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PermMul is case class PermMul(left, right) extends DomainBinExp(PermMulOp) with PermExp with ForbiddenInTrigger.
type PermMul struct{ permBinBase }

func NewPermMul(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermMul {
	x := &PermMul{}
	x.left, x.right = left, right
	x.funct = PermMulOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermMul) ProductPrefix() string    { return "PermMul" }
func (x *PermMul) ProductElements() []any { return []any{x.left, x.right} }
func (*PermMul) ConstructFrom(args []any) any {
	return NewPermMul(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// IntPermMul is case class IntPermMul(left, right) extends DomainBinExp(IntPermMulOp) with PermExp with ForbiddenInTrigger.
type IntPermMul struct{ permBinBase }

func NewIntPermMul(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *IntPermMul {
	x := &IntPermMul{}
	x.left, x.right = left, right
	x.funct = IntPermMulOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*IntPermMul) ProductPrefix() string    { return "IntPermMul" }
func (x *IntPermMul) ProductElements() []any { return []any{x.left, x.right} }
func (*IntPermMul) ConstructFrom(args []any) any {
	return NewIntPermMul(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// DebugPermMin is the case class DebugPermMin used in the Silicon debugger.
type DebugPermMin struct{ permBinBase }

func NewDebugPermMin(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *DebugPermMin {
	x := &DebugPermMin{}
	x.left, x.right = left, right
	x.funct = DebugPermMinOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*DebugPermMin) ProductPrefix() string    { return "DebugPermMin" }
func (x *DebugPermMin) ProductElements() []any { return []any{x.left, x.right} }
func (*DebugPermMin) ConstructFrom(args []any) any {
	return NewDebugPermMin(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// permCmpBase is the shared base of the permission comparison expressions.
type permCmpBase struct {
	litBinBase
	forbiddenInTriggerBase
}

// PermLtCmp is case class PermLtCmp(left, right) extends DomainBinExp(PermLtOp) with ForbiddenInTrigger.
type PermLtCmp struct{ permCmpBase }

func NewPermLtCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermLtCmp {
	x := &PermLtCmp{}
	x.left, x.right = left, right
	x.funct = PermLtOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermLtCmp) ProductPrefix() string    { return "PermLtCmp" }
func (x *PermLtCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*PermLtCmp) ConstructFrom(args []any) any {
	return NewPermLtCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PermLeCmp is case class PermLeCmp(left, right) extends DomainBinExp(PermLeOp) with ForbiddenInTrigger.
type PermLeCmp struct{ permCmpBase }

func NewPermLeCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermLeCmp {
	x := &PermLeCmp{}
	x.left, x.right = left, right
	x.funct = PermLeOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermLeCmp) ProductPrefix() string    { return "PermLeCmp" }
func (x *PermLeCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*PermLeCmp) ConstructFrom(args []any) any {
	return NewPermLeCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PermGtCmp is case class PermGtCmp(left, right) extends DomainBinExp(PermGtOp) with ForbiddenInTrigger.
type PermGtCmp struct{ permCmpBase }

func NewPermGtCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermGtCmp {
	x := &PermGtCmp{}
	x.left, x.right = left, right
	x.funct = PermGtOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermGtCmp) ProductPrefix() string    { return "PermGtCmp" }
func (x *PermGtCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*PermGtCmp) ConstructFrom(args []any) any {
	return NewPermGtCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PermGeCmp is case class PermGeCmp(left, right) extends DomainBinExp(PermGeOp) with ForbiddenInTrigger.
type PermGeCmp struct{ permCmpBase }

func NewPermGeCmp(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *PermGeCmp {
	x := &PermGeCmp{}
	x.left, x.right = left, right
	x.funct = PermGeOp
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (*PermGeCmp) ProductPrefix() string    { return "PermGeCmp" }
func (x *PermGeCmp) ProductElements() []any { return []any{x.left, x.right} }
func (*PermGeCmp) ConstructFrom(args []any) any {
	return NewPermGeCmp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Function application (domain and normal)

// FuncApp is case class FuncApp(funcname, args) extends FuncLikeApp with PossibleTrigger.
type FuncApp struct {
	expBase
	funcname string
	args     []Exp
	typ      Type
	check    rt.Lazy[[]*ConsistencyError]
    // Only an actual selected source sequence producer binds this.
    // Ordinary constructor []Exp does not establish a source owner.
    sourceCallArgs ScopedSourceFuncAppVector
    sourceListArgs *scopedSourceFuncAppListOwner
    sourceCallCheck sourceFunctionErrors
}

func NewFuncApp(funcname string, args []Exp, pos Position, info Info, typ Type, errT ErrorTrafo) *FuncApp {
	x := &FuncApp{funcname: funcname, args: args, typ: typ}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *FuncApp) Is_FuncLikeApp()             {}
func (x *FuncApp) Is_PossibleTrigger()         {}
func (x *FuncApp) Funcname() string            { return x.funcname }
func (x *FuncApp) Args() []Exp                 { return x.args }
func (x *FuncApp) Callee() string              { return x.funcname }
func (x *FuncApp) Typ() Type                   { return x.typ }
func (x *FuncApp) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *FuncApp) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }

// Func: def func: (Program => Function) = (p) => p.findFunction(funcname)
func (x *FuncApp) Func() func(*Program) FuncLike {
	return func(p *Program) FuncLike { return p.FindFunction(x.funcname) }
}

func (x *FuncApp) GetArgs() []Exp { return x.args }
func (x *FuncApp) WithArgs(newArgs []Exp) PossibleTrigger {
    if ScopedSourceFuncAppListMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List FuncApp generic withArgs"})}
	return NewFuncApp(x.funcname, newArgs, x.pos, x.info, x.typ, x.errT)
}
func (x *FuncApp) AsManifestation() Exp { return x }

func (x *FuncApp) Check() []*ConsistencyError {
    if ScopedSourceFuncAppListMarked(x){return sourceFuncAppListCheck(x)}
    if ScopedSourceFuncAppVectorMarked(x){
        args,known:=ScopedSourceFuncAppArgs(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source FuncApp.check owner"})}
        if args.lowerMarked{return scopedSourceFuncAppCheck(x,args)}
    }
	return x.check.Get(func() []*ConsistencyError {
		return rt.FlatMap(x.args, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) })
	})
}
func (*FuncApp) ProductPrefix() string    { return "FuncApp" }
func (x *FuncApp) ProductElements() []any { return []any{x.funcname, x.args} }
func (*FuncApp) ConstructFrom(args []any) any {
	return NewFuncApp(rt.As[string](args[0]), rt.CastSeq[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[Type](args[4]), rt.As[ErrorTrafo](args[5]))
}

// FuncAppObjT is the companion object FuncApp.
type FuncAppObjT struct{ _ byte }

var FuncAppObj = &FuncAppObjT{}

// Apply builds a FuncApp from a Function: FuncApp(func.name, args)(pos, info, func.typ, errT).
func (*FuncAppObjT) Apply(fn *Function, args []Exp, pos Position, info Info, errT ErrorTrafo) *FuncApp {
	return NewFuncApp(fn.Name(), args, pos, info, fn.Typ(), errT)
}

// DomainFuncApp is the case class DomainFuncApp(funcname, args, typVarMap) extends
// AbstractDomainFuncApp with PossibleTrigger.
type DomainFuncApp struct {
	expBase
    sourceDomainApp *scopedSourceDomainAppOwner
    sourceDomainAppList1 *scopedSourceDomainAppList1Owner
    sourceDomainAppVec1 *scopedSourceDomainAppVec1Owner
    sourceDomainAppMapN *scopedSourceDomainAppMapNOwner
    sourceTerminationListMapApp *sourceTerminationListMapAppOwner
	funcname   string
	args       []Exp
	typVarMap  rt.Map[*TypeVar, Type]
	typ        Type
	domainName string
	check      rt.Lazy[[]*ConsistencyError]
}

func NewDomainFuncApp(funcname string, args []Exp, typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, typ Type, domainName string, errT ErrorTrafo) *DomainFuncApp {
	x := &DomainFuncApp{funcname: funcname, args: args, typVarMap: typVarMap, typ: typ, domainName: domainName}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *DomainFuncApp) Is_AbstractDomainFuncApp()         {}
func (x *DomainFuncApp) Is_FuncLikeApp()                   {}
func (x *DomainFuncApp) Is_PossibleTrigger()               {}
func (x *DomainFuncApp) Funcname() string                  { return x.funcname }
func (x *DomainFuncApp) Args() []Exp                       { return x.args }
func (x *DomainFuncApp) Callee() string                    { return x.funcname }
func (x *DomainFuncApp) TypVarMap() rt.Map[*TypeVar, Type] { return x.typVarMap }
func (x *DomainFuncApp) DomainName() string                { return x.domainName }
func (x *DomainFuncApp) Typ() Type                         { return x.typ }
func (x *DomainFuncApp) IsSubtype(other Type) bool         { return Typed_IsSubtype(x, other) }
func (x *DomainFuncApp) IsSubtype2(other Typed) bool       { return Typed_IsSubtype2(x, other) }

// Func: def func = (p: Program) => p.findDomainFunction(funcname)
func (x *DomainFuncApp) Func() func(*Program) FuncLike {
	return func(p *Program) FuncLike { return p.FindDomainFunction(x.funcname) }
}

func (x *DomainFuncApp) GetArgs() []Exp { return x.args }
func (x *DomainFuncApp) WithArgs(newArgs []Exp) PossibleTrigger {
    if ScopedSourceDomainAppMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFuncApp.withArgs native projection"})}
	return NewDomainFuncApp(x.funcname, newArgs, x.typVarMap, x.pos, x.info, x.typ, x.domainName, x.errT)
}
func (x *DomainFuncApp) AsManifestation() Exp { return x }

// Copy: DomainFuncApp(funcname, args, typVarMap) with defaults from the receiver; returns a
// function taking (pos, info, typ, domainName, errT) and producing the copy.
func (x *DomainFuncApp) Copy(funcname string, args []Exp, typVarMap rt.Map[*TypeVar, Type]) func(Position, Info, Type, string, ErrorTrafo) *DomainFuncApp {
	return func(pos Position, info Info, typ Type, domainName string, errT ErrorTrafo) *DomainFuncApp {
        if ScopedSourceDomainAppMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFuncApp.copy native projection"})}
		return NewDomainFuncApp(funcname, args, typVarMap, pos, info, typ, domainName, errT)
	}
}

func (x *DomainFuncApp) Check() []*ConsistencyError {
    if ScopedSourceDomainAppMarked(x){return scopedSourceDomainFuncAppCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		return rt.FlatMap(x.args, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) })
	})
}
func (*DomainFuncApp) ProductPrefix() string    { return "DomainFuncApp" }
func (x *DomainFuncApp) ProductElements() []any { return []any{x.funcname, x.args, x.typVarMap} }
func (x *DomainFuncApp) ConstructFrom(args []any) any {
 if sourceTerminationListMapAppMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source bounded DomainFuncApp native copy"})}
	return NewDomainFuncApp(rt.As[string](args[0]), rt.CastSeq[Exp](args[1]), rt.As[rt.Map[*TypeVar, Type]](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[Type](args[5]), rt.As[string](args[6]), rt.As[ErrorTrafo](args[7]))
}

// DomainFuncAppObjT is the companion object DomainFuncApp.
type DomainFuncAppObjT struct{ _ byte }

var DomainFuncAppObj = &DomainFuncAppObjT{}

func (*DomainFuncAppObjT) Apply(fn *DomainFunc, args []Exp, typVarMap rt.Map[*TypeVar, Type], pos Position, info Info, errT ErrorTrafo) *DomainFuncApp {
	return NewDomainFuncApp(fn.Name(), args, typVarMap, pos, info, fn.Typ().Substitute(typVarMap), fn.DomainName(), errT)
}

// BackendFuncApp is the case class BackendFuncApp(backendFuncName, args) extends AbstractDomainFuncApp.
type BackendFuncApp struct {
	expBase
    sourceBackendApp *sourceBackendAppOwner
	backendFuncName string
	args            []Exp
	typ             Type
	interpretation  string
	check           rt.Lazy[[]*ConsistencyError]
}

func NewBackendFuncApp(backendFuncName string, args []Exp, pos Position, info Info, typ Type, interpretation string, errT ErrorTrafo) *BackendFuncApp {
	x := &BackendFuncApp{backendFuncName: backendFuncName, args: args, typ: typ, interpretation: interpretation}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *BackendFuncApp) Is_AbstractDomainFuncApp()   {}
func (x *BackendFuncApp) Is_FuncLikeApp()             {}
func (x *BackendFuncApp) BackendFuncName() string     { return x.backendFuncName }
func (x *BackendFuncApp) Args() []Exp                 { return x.args }
func (x *BackendFuncApp) Interpretation() string      { return x.interpretation }
func (x *BackendFuncApp) Typ() Type                   { return x.typ }
func (x *BackendFuncApp) Funcname() string            { return x.backendFuncName }
func (x *BackendFuncApp) Callee() string              { return x.backendFuncName }
func (x *BackendFuncApp) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *BackendFuncApp) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }

// Func: override def func = (p: Program) => p.findDomainFunction(backendFuncName)
func (x *BackendFuncApp) Func() func(*Program) FuncLike {
	return func(p *Program) FuncLike { return p.FindDomainFunction(x.backendFuncName) }
}

func (x *BackendFuncApp) Check() []*ConsistencyError {
    if sourceBackendAppMarked(x){return sourceBackendAppCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		return rt.FlatMap(x.args, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) })
	})
}
func (*BackendFuncApp) ProductPrefix() string    { return "BackendFuncApp" }
func (x *BackendFuncApp) ProductElements() []any { return []any{x.backendFuncName, x.args} }
func (*BackendFuncApp) ConstructFrom(args []any) any {
	return NewBackendFuncApp(rt.As[string](args[0]), rt.CastSeq[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[Type](args[4]), rt.As[string](args[5]), rt.As[ErrorTrafo](args[6]))
}

// BackendFuncAppObjT is the companion object BackendFuncApp.
type BackendFuncAppObjT struct{ _ byte }

var BackendFuncAppObj = &BackendFuncAppObjT{}

func (*BackendFuncAppObjT) Apply(backendFunc *DomainFunc, args []Exp, pos Position, info Info, errT ErrorTrafo) *BackendFuncApp {
	return NewBackendFuncApp(backendFunc.Name(), args, pos, info, backendFunc.Typ(), backendFunc.Interpretation().Get(), errT)
}

// --- Field and predicate accesses

// LocationAccess is a common trait for expressions accessing a location.
type LocationAccess interface {
	ResourceAccess
	Is_LocationAccess()
	Loc2(p *Program) Location
	Res(p *Program) Resource
}

// ResourceAccess is the trait of expressions that access a resource.
type ResourceAccess interface {
	Exp
	Is_ResourceAccess()
	Res(p *Program) Resource
	ArgsP(p *Program) []Exp
}

// locationAccessBase provides the shared behaviour of LocationAccess.
type locationAccessBase struct{}

func (*locationAccessBase) Is_LocationAccess() {}

// LocationAccessObjT is the companion object LocationAccess.
type LocationAccessObjT struct{ _ byte }

var LocationAccessObj = &LocationAccessObjT{}

func (*LocationAccessObjT) Unapply(la LocationAccess) rt.Option[func(*Program) Location] {
	return rt.Some(func(p *Program) Location { return la.Loc2(p) })
}

// FieldAccess is the case class FieldAccess(rcv: Exp, field: Field) extends LocationAccess with Lhs.
type FieldAccess struct {
	expBase
	locationAccessBase
	lhsBase
	rcv   Exp
	field *Field
	typ   rt.Lazy[Type]
}

func NewFieldAccess(rcv Exp, field *Field, pos Position, info Info, errT ErrorTrafo) *FieldAccess {
	x := &FieldAccess{rcv: rcv, field: field}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *FieldAccess) Is_ResourceAccess()       {}
func (x *FieldAccess) Is_LocationAccess()       {}
func (x *FieldAccess) Is_Lhs()                  {}
func (x *FieldAccess) Rcv() Exp                 { return x.rcv }
func (x *FieldAccess) Field() *Field            { return x.field }
func (x *FieldAccess) Loc(p *Program) Location  { return x.field }
func (x *FieldAccess) Loc2(p *Program) Location { return x.field }
func (x *FieldAccess) Res(p *Program) Resource  { return x.Loc2(p) }
func (x *FieldAccess) Typ() Type {
	return x.typ.Get(func() Type { return x.field.Typ() })
}
func (x *FieldAccess) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *FieldAccess) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }

// Args(p: Program): override def args(p: Program): Seq[Exp] = Seq(rcv)
func (x *FieldAccess) ArgsP(p *Program) []Exp { return []Exp{x.rcv} }
func (x *FieldAccess) Args() []Exp            { return []Exp{x.rcv} }
func (x *FieldAccess) GetArgs() []Exp         { return []Exp{x.rcv} }
func (x *FieldAccess) WithArgs(args []Exp) *FieldAccess {
	return NewFieldAccess(rt.Head(args), x.field, x.pos, x.info, x.errT)
}
func (*FieldAccess) ProductPrefix() string    { return "FieldAccess" }
func (x *FieldAccess) ProductElements() []any { return []any{x.rcv, x.field} }
func (*FieldAccess) ConstructFrom(args []any) any {
	return NewFieldAccess(rt.As[Exp](args[0]), rt.As[*Field](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PredicateAccess is the case class PredicateAccess(args: Seq[Exp], predicateName: String) extends LocationAccess.
type PredicateAccess struct {
	expBase
	locationAccessBase
    sourcePredicateArgs ScopedSourceFuncAppVector
    sourcePredicateList *sourcePredicateAccessListOwner
    sourcePredicateCheck sourceFunctionErrors
	args2         []Exp
	predicateName string
	typ           rt.Lazy[Type]
	check         rt.Lazy[[]*ConsistencyError]
}

func NewPredicateAccess(args []Exp, predicateName string, pos Position, info Info, errT ErrorTrafo) *PredicateAccess {
	x := &PredicateAccess{args2: args, predicateName: predicateName}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *PredicateAccess) Is_ResourceAccess()       {}
func (x *PredicateAccess) Is_LocationAccess()       {}
func (x *PredicateAccess) Args2() []Exp             { return x.args2 }
func (x *PredicateAccess) PredicateName() string    { return x.predicateName }
func (x *PredicateAccess) Loc(p *Program) Location  { return p.FindPredicate(x.predicateName) }
func (x *PredicateAccess) Loc2(p *Program) Location { return p.FindPredicate(x.predicateName) }
func (x *PredicateAccess) Res(p *Program) Resource  { return x.Loc2(p) }
func (x *PredicateAccess) Typ() Type {
	return x.typ.Get(func() Type { return Bool })
}
func (x *PredicateAccess) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PredicateAccess) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *PredicateAccess) ArgsP(p *Program) []Exp      { return x.args2 }
func (x *PredicateAccess) Args() []Exp                 { return x.args2 }

// PredicateBody: the body of the predicate with the arguments instantiated correctly.
func (x *PredicateAccess) PredicateBody(program *Program, scope rt.Set[string]) rt.Option[Exp] {
	predicate := program.FindPredicate(x.predicateName)
	if b, ok := predicate.Body().Unpack(); ok {
		return rt.Some[Exp](Expressions.InstantiateVariables2(b, rt.CastSeq[*LocalVarDecl](predicate.FormalArgs()), x.args2, scope))
	}
	return rt.None[Exp]()
}

func (x *PredicateAccess) Check() []*ConsistencyError {
    if sourcePredicateAccessListMarked(x){return sourcePredicateAccessListCheck(x)}
    if ScopedSourcePredicateAccessVectorMarked(x){
        args,known:=ScopedSourcePredicateAccessArgs(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PredicateAccess.check owner"})}
        if args.lowerMarked{return scopedSourcePredicateAccessCheck(x,args)}
    }
	return x.check.Get(func() []*ConsistencyError {
		return rt.FlatMap(x.args2, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) })
	})
}
func (*PredicateAccess) ProductPrefix() string    { return "PredicateAccess" }
func (x *PredicateAccess) ProductElements() []any { return []any{x.args2, x.predicateName} }
func (*PredicateAccess) ConstructFrom(args []any) any {
	return NewPredicateAccess(rt.CastSeq[Exp](args[0]), rt.As[string](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PredicateAccessObjT is the companion object PredicateAccess.
type PredicateAccessObjT struct{ _ byte }

var PredicateAccessObj = &PredicateAccessObjT{}

// Apply builds a PredicateAccess from a Predicate directly: PredicateAccess(args, predicate.name).
func (*PredicateAccessObjT) Apply(args []Exp, predicate *Predicate, pos Position, info Info, errT ErrorTrafo) *PredicateAccess {
	return NewPredicateAccess(args, predicate.Name(), pos, info, errT)
}

// --- Conditional expression

// CondExp is the case class CondExp(cond, thn, els) extends Exp with ForbiddenInTrigger.
type CondExp struct {
	expBase
	forbiddenInTriggerBase
	cond  Exp
	thn   Exp
	els   Exp
	typ   rt.Lazy[Type]
	check rt.Lazy[[]*ConsistencyError]
}

func NewCondExp(cond Exp, thn Exp, els Exp, pos Position, info Info, errT ErrorTrafo) *CondExp {
	x := &CondExp{cond: cond, thn: thn, els: els}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *CondExp) Cond() Exp { return x.cond }
func (x *CondExp) Thn() Exp  { return x.thn }
func (x *CondExp) Els() Exp  { return x.els }
func (x *CondExp) Typ() Type {
	return x.typ.Get(func() Type { return x.thn.Typ() })
}
func (x *CondExp) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *CondExp) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *CondExp) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIfMsg(!x.cond.Typ().IsSubtype(Bool), func() string { return fmt.Sprintf("Condition must be of Bool type, but found %s", rt.Str(x.cond.Typ())) }, x.cond.Pos()),
			Consistency.CheckPure(x.cond),
			statement_errIfMsg(!rt.Equal(x.thn.Typ(), x.els.Typ()), func() string { return fmt.Sprintf("Second and third parameter types of conditional expression must match, but found %s and %s", rt.Str(x.thn.Typ()), rt.Str(x.els.Typ())) }, x.thn.Pos()),
		)
	})
}
func (*CondExp) ProductPrefix() string    { return "CondExp" }
func (x *CondExp) ProductElements() []any { return []any{x.cond, x.thn, x.els} }
func (*CondExp) ConstructFrom(args []any) any {
	return NewCondExp(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Exp](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// --- Prover hint expressions

// Unfolding is the case class Unfolding(acc: PredicateAccessPredicate, body: Exp).
type Unfolding struct {
	expBase
	acc   *PredicateAccessPredicate
	body  Exp
	typ   rt.Lazy[Type]
	check rt.Lazy[[]*ConsistencyError]
}

func NewUnfolding(acc *PredicateAccessPredicate, body Exp, pos Position, info Info, errT ErrorTrafo) *Unfolding {
	x := &Unfolding{acc: acc, body: body}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Unfolding) Acc() *PredicateAccessPredicate { return x.acc }
func (x *Unfolding) Body() Exp                      { return x.body }
func (x *Unfolding) Typ() Type {
	return x.typ.Get(func() Type { return x.body.Typ() })
}
func (x *Unfolding) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *Unfolding) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *Unfolding) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError { return Consistency.CheckPure(x.body) })
}
func (*Unfolding) ProductPrefix() string    { return "Unfolding" }
func (x *Unfolding) ProductElements() []any { return []any{x.acc, x.body} }
func (*Unfolding) ConstructFrom(args []any) any {
	return NewUnfolding(rt.As[*PredicateAccessPredicate](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Applying is the case class Applying(wand: MagicWand, body: Exp).
type Applying struct {
	expBase
	wand  *MagicWand
	body  Exp
	typ   rt.Lazy[Type]
	check rt.Lazy[[]*ConsistencyError]
}

func NewApplying(wand *MagicWand, body Exp, pos Position, info Info, errT ErrorTrafo) *Applying {
	x := &Applying{wand: wand, body: body}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Applying) Wand() *MagicWand            { return x.wand }
func (x *Applying) Body() Exp                   { return x.body }
func (x *Applying) Typ() Type {
	return x.typ.Get(func() Type { return x.body.Typ() })
}
func (x *Applying) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *Applying) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *Applying) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		var s []*ConsistencyError
		if !x.wand.IsSubtype(Wand) {
			s = []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected wand but found %s (%s)", rt.Str(x.wand.Typ()), rt.Str(x.wand)), x.wand.Pos())}
		}
		return rt.Concat(s, Consistency.CheckPure(x.body))
	})
}
func (*Applying) ProductPrefix() string    { return "Applying" }
func (x *Applying) ProductElements() []any { return []any{x.wand, x.body} }
func (*Applying) ConstructFrom(args []any) any {
	return NewApplying(rt.As[*MagicWand](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Asserting is the case class Asserting(a: Exp, body: Exp).
type Asserting struct {
	expBase
	a     Exp
	body  Exp
	typ   rt.Lazy[Type]
	check rt.Lazy[[]*ConsistencyError]
}

func NewAsserting(a Exp, body Exp, pos Position, info Info, errT ErrorTrafo) *Asserting {
	x := &Asserting{a: a, body: body}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Asserting) A() Exp                      { return x.a }
func (x *Asserting) Body() Exp                   { return x.body }
func (x *Asserting) Typ() Type {
	return x.typ.Get(func() Type { return x.body.Typ() })
}
func (x *Asserting) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *Asserting) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *Asserting) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError { return Consistency.CheckPure(x.body) })
}
func (*Asserting) ProductPrefix() string    { return "Asserting" }
func (x *Asserting) ProductElements() []any { return []any{x.a, x.body} }
func (*Asserting) ConstructFrom(args []any) any {
	return NewAsserting(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Old expressions

// OldExp is the trait of old expressions; its type is the type of the inner expression.
type OldExp interface {
	UnExp
	Is_OldExp()
	Typ() Type
	IsSubtype(other Type) bool
	IsSubtype2(other Typed) bool
}

type oldExpBase struct {
	unExpBase
	typ rt.Lazy[Type]
}

func (*oldExpBase) Is_OldExp() {}
func (b *oldExpBase) Typ() Type {
	return b.typ.Get(func() Type { return b.Self().(UnExp).Exp().Typ() })
}
func (b *oldExpBase) IsSubtype(other Type) bool   { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *oldExpBase) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(b.Self().(Typed), other) }

// Old is the case class Old(exp: Exp) extends OldExp.
type Old struct {
	oldExpBase
	exp   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewOld(exp Exp, pos Position, info Info, errT ErrorTrafo) *Old {
	x := &Old{exp: exp}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Old) Exp() Exp { return x.exp }
func (x *Old) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError { return Consistency.CheckPure(x.exp) })
}
func (*Old) ProductPrefix() string    { return "Old" }
func (x *Old) ProductElements() []any { return []any{x.exp} }
func (*Old) ConstructFrom(args []any) any {
	return NewOld(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// LabelledOld is the case class LabelledOld(exp: Exp, oldLabel: String) extends OldExp.
type LabelledOld struct {
	oldExpBase
	exp      Exp
	oldLabel string
	check    rt.Lazy[[]*ConsistencyError]
}

func NewLabelledOld(exp Exp, oldLabel string, pos Position, info Info, errT ErrorTrafo) *LabelledOld {
	x := &LabelledOld{exp: exp, oldLabel: oldLabel}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *LabelledOld) Exp() Exp         { return x.exp }
func (x *LabelledOld) OldLabel() string { return x.oldLabel }
func (x *LabelledOld) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError { return Consistency.CheckPure(x.exp) })
}
func (*LabelledOld) ProductPrefix() string    { return "LabelledOld" }
func (x *LabelledOld) ProductElements() []any { return []any{x.exp, x.oldLabel} }
func (*LabelledOld) ConstructFrom(args []any) any {
	return NewLabelledOld(rt.As[Exp](args[0]), rt.As[string](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// DebugLabelledOld is the case class DebugLabelledOld(exp: Exp, oldLabel: String) extends OldExp.
type DebugLabelledOld struct {
	oldExpBase
	exp      Exp
	oldLabel string
	check    rt.Lazy[[]*ConsistencyError]
}

func NewDebugLabelledOld(exp Exp, oldLabel string, pos Position, info Info, errT ErrorTrafo) *DebugLabelledOld {
	x := &DebugLabelledOld{exp: exp, oldLabel: oldLabel}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *DebugLabelledOld) Exp() Exp         { return x.exp }
func (x *DebugLabelledOld) OldLabel() string { return x.oldLabel }
func (x *DebugLabelledOld) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError { return Consistency.CheckPure(x.exp) })
}
func (*DebugLabelledOld) ProductPrefix() string    { return "DebugLabelledOld" }
func (x *DebugLabelledOld) ProductElements() []any { return []any{x.exp, x.oldLabel} }
func (*DebugLabelledOld) ConstructFrom(args []any) any {
	return NewDebugLabelledOld(rt.As[Exp](args[0]), rt.As[string](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// LabelledOldObjT is the companion case object LabelledOld.
type LabelledOldObjT struct{ _ byte }

var LabelledOldObj = &LabelledOldObjT{}

func (*LabelledOldObjT) LhsOldLabel() string { return "lhs" }

// --- Other expressions

// Let is the case class Let(variable: LocalVarDecl, exp: Exp, body: Exp) extends Exp with Scope.
type Let struct {
    sourceLet *sourceSilverLetOwner
	expBase
	scopeMixin  ScopeMixin
	variable    *LocalVarDecl
	exp         Exp
	body        Exp
	typ         Type
	scopedDecls []Declaration
	check       rt.Lazy[[]*ConsistencyError]
}

func NewLet(variable *LocalVarDecl, exp Exp, body Exp, pos Position, info Info, errT ErrorTrafo) *Let {
	x := &Let{variable: variable, exp: exp, body: body}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	x.typ = x.body.Typ()
	x.scopedDecls = []Declaration{x.variable}
	return x
}

func (x *Let) Is_Scope()                  {}
func (x *Let) Variable() *LocalVarDecl    { return x.variable }
func (x *Let) Exp() Exp                   { return x.exp }
func (x *Let) Body() Exp                  { return x.body }
func (x *Let) Typ() Type                  { return x.typ }
func (x *Let) ScopedDecls() []Declaration {if x.sourceLet!=nil{if _,k:=sourceSilverLetFields(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Let scopedDecls"})}};return x.scopedDecls}
func (x *Let) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.scopeMixin)
}
func (x *Let) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *Let) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *Let) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		var errors []*ConsistencyError
		if !x.exp.Typ().IsSubtype(x.variable.Typ()) {
			errors = append(errors, NewConsistencyError(fmt.Sprintf("Let-bound variable %s is of type %s, but bound expression is of type %s", x.variable.Name(), rt.Str(x.variable.Typ()), rt.Str(x.exp.Typ())), x.exp.Pos()))
		}
		if !x.exp.IsPure() {
			errors = append(errors, NewConsistencyError(fmt.Sprintf("Let expression '%s' is not pure", rt.Str(x.exp)), x.exp.Pos()))
		}
		return errors
	})
}
func (*Let) ProductPrefix() string    { return "Let" }
func (x *Let) ProductElements() []any { return []any{x.variable, x.exp, x.body} }
func (x *Let) ConstructFrom(args []any) any {
    if x!=nil&&x.sourceLet!=nil{
        if _,k:=sourceSilverLetFields(x);!k||len(args)!=6{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Let mirror owner"})}
        v,k:=sourceNewSilverLet(rt.As[*LocalVarDecl](args[0]),rt.As[Exp](args[1]),rt.As[Exp](args[2]),rt.As[Position](args[3]),rt.As[Info](args[4]),rt.As[ErrorTrafo](args[5]))
        if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Let mirror constructor"})};return v
    }
	return NewLet(rt.As[*LocalVarDecl](args[0]), rt.As[Exp](args[1]), rt.As[Exp](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// --- Quantifications

// QuantifiedExp is a common trait for quantified expressions.
type QuantifiedExp interface {
	Exp
	Scope
	Is_QuantifiedExp()
	Variables() []*LocalVarDecl
	Exp() Exp
	Typ() Type
	ScopedDecls() []Declaration
	TransitiveScopedDecls() []Declaration
	IsValid() bool
	WithVariables(variables []*LocalVarDecl) QuantifiedExp
}

// quantifiedExpBase provides the shared behaviour of QuantifiedExp.
type quantifiedExpBase struct {
	expBase
	scopeMixin  ScopeMixin
	typ         rt.Lazy[Type]
	scopedDecls []Declaration
    sourceFullQuantifierCheck *scopedSourceTriggerList[*ConsistencyError]
    sourceFullQuantifierCheckKnown bool // actual concrete check Lazy lock
    sourceQuantifierSubExps sourcewritervec.SourceWriterEffectVector[Exp] // original expBase.subExps lock
}

func (*quantifiedExpBase) Is_QuantifiedExp() {}
func (b *quantifiedExpBase) Is_Scope()       {}
func (b *quantifiedExpBase) Typ() Type {
	return b.typ.Get(func() Type { return Bool })
}
func (b *quantifiedExpBase) ScopedDecls() []Declaration {
    if p,ok:=b.Self().(*ForPerm);ok&&sourceForPermMarked(p){
        if _,known:=sourceForPermFields(p);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ForPerm scope"})}
    }
    if q,ok:=b.Self().(QuantifiedExp);ok&&ScopedSourceLibraryQuantifierMarked(q){
        if _,known:=sourceLibraryQuantifierFields(q);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source quantifier scope"})}
    }
    return b.scopedDecls
}
func (b *quantifiedExpBase) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(b.Self().(Scope), &b.scopeMixin)
}

// IsValid: override def isValid: Boolean.
func (b *quantifiedExpBase) IsValid() bool {
	self := b.Self().(QuantifiedExp)
	if Node_Contains2[*MagicWand](self) {
		return false
	}
	if Node_Contains2[*ForPerm](self) {
		return false
	}
	if self.IsPure() && Node_Contains2[AccessPredicate](self) {
		return false
	}
	if !self.IsPure() && Node_Contains2[*PredicateAccess](self) {
		return false
	}
	return true
}

// QuantifiedExpObjT is the companion object QuantifiedExp.
type QuantifiedExpObjT struct{ _ byte }

var QuantifiedExpObj = &QuantifiedExpObjT{}

func (*QuantifiedExpObjT) Unapply(q QuantifiedExp) rt.Option[rt.Tuple2[[]*LocalVarDecl, Exp]] {
	return rt.Some(rt.T2(q.Variables(), q.Exp()))
}

// Forall is the case class Forall(variables, triggers, exp) extends QuantifiedExp.
type Forall struct {
	quantifiedExpBase
    sourceQuantifierVectors *scopedSourceQuantifierVectors
    sourceAutoGenerated *scopedSourceAutoGeneratedQuantifier
    sourceRewrittenList *scopedSourceRewrittenQuantifierList
    sourceLibraryQuantifier *scopedSourceLibraryQuantifierOwner
	variables                              []*LocalVarDecl
	triggers                               []*Trigger
	exp                                    Exp
	check                                  rt.Lazy[[]*ConsistencyError]
	checkNoNestedQuantsForQuantPermissions rt.Lazy[[]*ConsistencyError]
    sourceNestedQuantifierCheck *scopedSourceTriggerList[*ConsistencyError]
    sourceNestedQuantifierCheckKnown bool // same original lazy lock
	checkQuantifiedPermission              rt.Lazy[[]*ConsistencyError]
    sourcePermissionShapeCheck *scopedSourceTriggerList[*ConsistencyError]
    sourcePermissionShapeCheckKnown bool // same original lazy lock
	autoTrigger                            rt.Lazy[*Forall]
}

func NewForall(variables []*LocalVarDecl, triggers []*Trigger, exp Exp, pos Position, info Info, errT ErrorTrafo) *Forall {
	x := &Forall{variables: variables, triggers: triggers, exp: exp}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	x.scopedDecls = rt.Up[Declaration](variables)
	return x
}

func (x *Forall) Variables() []*LocalVarDecl  { return x.variables }
func (x *Forall) Triggers() []*Trigger        { return x.triggers }
func (x *Forall) Exp() Exp                    { return x.exp }
func (x *Forall) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *Forall) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }

func (x *Forall) Check() []*ConsistencyError {
    if ScopedSourceLibraryQuantifierMarked(x){
        result,known:=sourceFullQuantifierCheck(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source quantifier Check"})};return sourceTriggerListValues(result)
    }
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIfMsg(!x.exp.Typ().IsSubtype(Bool), func() string { return fmt.Sprintf("Body of universal quantifier must be of Bool type, but found %s", rt.Str(x.exp.Typ())) }, x.exp.Pos()),
			statement_errIf(len(x.variables) == 0, "Quantifier must have at least one quantified variable.", x.pos),
			Consistency.CheckAllVarsMentionedInTriggers(x.variables, x.triggers),
			x.CheckNoNestedQuantsForQuantPermissions(),
			x.CheckQuantifiedPermission(),
		)
	})
}

// CheckNoNestedQuantsForQuantPermissions checks against nested quantification for quantified permissions.
func (x *Forall) CheckNoNestedQuantsForQuantPermissions() []*ConsistencyError {
    if ScopedSourceLibraryQuantifierMarked(x){
        result,known:=sourceNestedQuantifierCheck(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source CheckNoNestedQuantsForQuantPermissions"})};return sourceTriggerListValues(result)
    }
	return x.checkNoNestedQuantsForQuantPermissions.Get(func() []*ConsistencyError {
		if m, ok := QuantifiedPermissionAssertion.Unapply(x).Unpack(); ok {
			e := m.F2
			if Node_ExistsDefined(e, func(n Node) (struct{}, bool) { _, ok := n.(*Forall); return struct{}{}, ok }) && !e.IsPure() {
				return []*ConsistencyError{NewConsistencyError("Nested quantifiers are not allowed for quantified permissions.", e.Pos())}
			}
		}
		return nil
	})
}

// CheckQuantifiedPermission checks the shape of quantified permission assertions.
func (x *Forall) CheckQuantifiedPermission() []*ConsistencyError {
    if ScopedSourceLibraryQuantifierMarked(x){
        result,known:=sourcePermissionShapeCheck(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source CheckQuantifiedPermission"})};return sourceTriggerListValues(result)
    }
	return x.checkQuantifiedPermission.Get(func() []*ConsistencyError {
		type InUnfolding struct{ inside bool }
		accessPredicateInside := false

		StrategyBuilder.ContextVisitor[Node, InUnfolding](func(n Node, c *ContextC[Node, InUnfolding]) *ContextC[Node, InUnfolding] {
			switch n.(type) {
			case AccessPredicate:
				if !c.C().inside {
					accessPredicateInside = true
				}
				return c
			case *Unfolding:
				return c.UpdateContext(InUnfolding{true})
			}
			return c
		}, InUnfolding{false}).Execute(x.exp)

		if accessPredicateInside {
			switch x.exp.(type) {
			case *Implies:
				return nil
			case *FieldAccessPredicate, *PredicateAccessPredicate, *MagicWand:
				return nil
			}
			return []*ConsistencyError{NewConsistencyError("Quantified permissions must have an implication as expression, with the access predicate in its right-hand side.", x.exp.Pos())}
		}
		return nil
	})
}

// AutoTrigger returns an identical forall quantification with automatically generated triggers if
// necessary and possible.
func (x *Forall) AutoTrigger() *Forall {
    if ScopedSourceLibraryQuantifierMarked(x){
        fields,known:=sourceLibraryQuantifierFields(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source AutoTrigger owner"})}
        // Original nonempty explicit List branch self through same
        // original lazy cell. Empty generator List route still held.
        result,known:=x.autoTrigger.GetQualified(func()(*Forall,bool){
            if fields.triggers.IsEmpty(){return nil,false};return x,true
        },func(v *Forall)bool{return v==x&&!fields.triggers.IsEmpty()})
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source AutoTrigger"})};return result
    }
	return x.autoTrigger.Get(func() *Forall {
		if len(x.triggers) == 0 {
			if m, ok := Expressions.GenerateTriggerSet(x, DefaultTriggerGeneration).Unpack(); ok {
				vars, triggerSets := m.F1, m.F2
				triggers := rt.Map1(triggerSets, func(set *TriggerSet[Exp]) *Trigger {
					return NewTrigger(set.Exps(), NoPosition, NoInfo, NoTrafos)
				})
				return NewForall(vars, triggers, x.exp, x.pos, MakeInfoPair.Apply(AutoTriggered, x.info), NoTrafos)
			}
			/* Couldn't generate triggers */
			return x
		}
		// triggers already present
		return x
	})
}

func (x *Forall) WithVariables(variables []*LocalVarDecl) QuantifiedExp {
    if ScopedSourceLibraryQuantifierMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual library source WithVariables native projection"})}
	return NewForall(variables, x.triggers, x.exp, x.pos, x.info, x.errT)
}
func (*Forall) ProductPrefix() string    { return "Forall" }
func (x *Forall) ProductElements() []any { return []any{x.variables, x.triggers, x.exp} }
func (*Forall) ConstructFrom(args []any) any {
	return NewForall(rt.CastSeq[*LocalVarDecl](args[0]), rt.CastSeq[*Trigger](args[1]), rt.As[Exp](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// Exists is the case class Exists(variables, triggers, exp) extends QuantifiedExp.
type Exists struct {
	quantifiedExpBase
    sourceQuantifierVectors *scopedSourceQuantifierVectors
    sourceAutoGenerated *scopedSourceAutoGeneratedQuantifier
    sourceRewrittenList *scopedSourceRewrittenQuantifierList
    sourceLibraryQuantifier *scopedSourceLibraryQuantifierOwner
	variables   []*LocalVarDecl
	triggers    []*Trigger
	exp         Exp
	check       rt.Lazy[[]*ConsistencyError]
	autoTrigger rt.Lazy[*Exists]
}

func NewExists(variables []*LocalVarDecl, triggers []*Trigger, exp Exp, pos Position, info Info, errT ErrorTrafo) *Exists {
	x := &Exists{variables: variables, triggers: triggers, exp: exp}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	x.scopedDecls = rt.Up[Declaration](variables)
	return x
}

func (x *Exists) Variables() []*LocalVarDecl  { return x.variables }
func (x *Exists) Triggers() []*Trigger        { return x.triggers }
func (x *Exists) Exp() Exp                    { return x.exp }
func (x *Exists) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *Exists) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }

func (x *Exists) Check() []*ConsistencyError {
    if ScopedSourceLibraryQuantifierMarked(x){
        result,known:=sourceFullQuantifierCheck(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source quantifier Check"})};return sourceTriggerListValues(result)
    }
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			Consistency.CheckPure(x.exp),
			statement_errIfMsg(!x.exp.Typ().IsSubtype(Bool), func() string { return fmt.Sprintf("Body of existential quantifier must be of Bool type, but found %s", rt.Str(x.exp.Typ())) }, x.exp.Pos()),
			statement_errIf(len(x.variables) == 0, "Quantifier must have at least one quantified variable.", x.pos),
			Consistency.CheckAllVarsMentionedInTriggers(x.variables, x.triggers),
		)
	})
}

// AutoTrigger returns an identical forall quantification that has some automatically generated triggers
// if necessary and possible.
func (x *Exists) AutoTrigger() *Exists {
    if ScopedSourceLibraryQuantifierMarked(x){
        fields,known:=sourceLibraryQuantifierFields(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source AutoTrigger owner"})}
        // Original nonempty explicit List branch self through same
        // original lazy cell. Empty generator List route still held.
        result,known:=x.autoTrigger.GetQualified(func()(*Exists,bool){
            if fields.triggers.IsEmpty(){return nil,false};return x,true
        },func(v *Exists)bool{return v==x&&!fields.triggers.IsEmpty()})
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual library source AutoTrigger"})};return result
    }
	return x.autoTrigger.Get(func() *Exists {
		if len(x.triggers) == 0 {
			if m, ok := Expressions.GenerateTriggerSet(x, DefaultTriggerGeneration).Unpack(); ok {
				vars, triggerSets := m.F1, m.F2
				triggers := rt.Map1(triggerSets, func(set *TriggerSet[Exp]) *Trigger {
					return NewTrigger(set.Exps(), NoPosition, NoInfo, NoTrafos)
				})
				return NewExists(vars, triggers, x.exp, x.pos, MakeInfoPair.Apply(AutoTriggered, x.info), NoTrafos)
			}
			/* Couldn't generate triggers */
			return x
		}
		// triggers already present
		return x
	})
}

func (x *Exists) WithVariables(variables []*LocalVarDecl) QuantifiedExp {
    if ScopedSourceLibraryQuantifierMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual library source WithVariables native projection"})}
	return NewExists(variables, x.triggers, x.exp, x.pos, x.info, x.errT)
}
func (*Exists) ProductPrefix() string    { return "Exists" }
func (x *Exists) ProductElements() []any { return []any{x.variables, x.triggers, x.exp} }
func (*Exists) ConstructFrom(args []any) any {
	return NewExists(rt.CastSeq[*LocalVarDecl](args[0]), rt.CastSeq[*Trigger](args[1]), rt.As[Exp](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// ForPerm is quantification over heap chunks with positive permission in any of the listed fields.
type ForPerm struct {
 sourceForPerm *sourceForPermOwner
	quantifiedExpBase
	variables []*LocalVarDecl
	resource  ResourceAccess
	body      Exp
	check     rt.Lazy[[]*ConsistencyError]
}

func NewForPerm(variables []*LocalVarDecl, resource ResourceAccess, body Exp, pos Position, info Info, errT ErrorTrafo) *ForPerm {
	x := &ForPerm{variables: variables, resource: resource, body: body}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	x.scopedDecls = rt.Up[Declaration](variables)
	return x
}

func (x *ForPerm) Variables() []*LocalVarDecl  { return x.variables }
func (x *ForPerm) Resource() ResourceAccess    { return x.resource }
func (x *ForPerm) Body() Exp                   { return x.body }
func (x *ForPerm) Exp() Exp                    { return x.body }
func (x *ForPerm) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *ForPerm) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }

func (x *ForPerm) Check() []*ConsistencyError {
    if sourceForPermMarked(x){return sourceForPermCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIfMsg(!x.body.Typ().IsSubtype(Bool), func() string { return fmt.Sprintf("Body of forperm quantifier must be of Bool type, but found %s.", rt.Str(x.body.Typ())) }, x.body.Pos()),
			Consistency.CheckPure(x.body),
			statement_errIf(!Consistency.NoPerm(x.body), "Body of forperm quantifier is not allowed to contain perm expressions.", x.body.Pos()),
			statement_errIf(!Consistency.NoForPerm(x.body), "Body of forperm quantifier is not allowed to contain nested forperm expressions.", x.body.Pos()),
		)
	})
}

// IsValid: override def isValid: Boolean = !body.contains[PermExp]
func (x *ForPerm) IsValid() bool {
    if sourceForPermMarked(x){v,k:=sourceForPermValid(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ForPerm validity"})};return v}
	return !Node_ExistsDefined(x.body, func(n Node) (struct{}, bool) { _, ok := n.(PermExp); return struct{}{}, ok })
}

func (x *ForPerm) WithVariables(variables []*LocalVarDecl) QuantifiedExp {
    if sourceForPermMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source ForPerm unqualified replacement variables"})}
	return NewForPerm(variables, x.resource, x.body, x.pos, x.info, x.errT)
}
func (*ForPerm) ProductPrefix() string    { return "ForPerm" }
func (x *ForPerm) ProductElements() []any { return []any{x.variables, x.resource, x.body} }
func (*ForPerm) ConstructFrom(args []any) any {
	return NewForPerm(rt.CastSeq[*LocalVarDecl](args[0]), rt.As[ResourceAccess](args[1]), rt.As[Exp](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// Trigger is a trigger for a universally quantified formula.
type Trigger struct {
	NodeBase
    sourceGeneratedTerms *scopedSourceGeneratedTriggerTerms
    sourceExplicitTerms *scopedSourceExplicitTriggerTerms
    sourceLibraryTerms *scopedSourceLibraryTriggerTerms
	exps []Exp
	pos  Position
	info Info
	errT ErrorTrafo
}

func NewTrigger(exps []Exp, pos Position, info Info, errT ErrorTrafo) *Trigger {
	x := &Trigger{exps: exps, pos: pos, info: info, errT: errT}
	x.InitSelf(x)
	return x
}

func (x *Trigger) Exps() []Exp             { return x.exps }
func (x *Trigger) Pos() Position           { return x.pos }
func (x *Trigger) Info() Info              { return x.info }
func (x *Trigger) ErrT() ErrorTrafo        { return x.errT }
func (x *Trigger) GetMetadata() []any      { return []any{x.pos, x.info, x.errT} }
func (*Trigger) ProductPrefix() string    { return "Trigger" }
func (x *Trigger) ProductElements() []any { return []any{x.exps} }
func (*Trigger) ConstructFrom(args []any) any {
	return NewTrigger(rt.CastSeq[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// --- Variables, this, result

// AbstractLocalVar is a local variable, special or not (used both for declarations and usages).
type AbstractLocalVar interface {
	Exp
	Is_AbstractLocalVar()
	Name() string
	Mutable() bool
	Typ() Type
	IsSubtype(other Type) bool
	IsSubtype2(other Typed) bool
}

type abstractLocalVarBase struct {
	expBase
	typ Type
}

func (b *abstractLocalVarBase) Is_AbstractLocalVar() {}
func (b *abstractLocalVarBase) Mutable() bool        { return true }
func (b *abstractLocalVarBase) Typ() Type            { return b.typ }
func (b *abstractLocalVarBase) IsSubtype(other Type) bool {
	return Typed_IsSubtype(b.Self().(Typed), other)
}
func (b *abstractLocalVarBase) IsSubtype2(other Typed) bool {
	return Typed_IsSubtype2(b.Self().(Typed), other)
}

// AbstractLocalVarObjT is the companion object AbstractLocalVar.
type AbstractLocalVarObjT struct{ _ byte }

var AbstractLocalVarObj = &AbstractLocalVarObjT{}

func (*AbstractLocalVarObjT) Unapply(l AbstractLocalVar) rt.Option[string] {
	return rt.Some(l.Name())
}

// LocalVar is the case class LocalVar(name: String, typ: Type) extends AbstractLocalVar with Lhs.
type LocalVar struct {
	abstractLocalVarBase
	lhsBase
	name  string
	check rt.Lazy[[]*ConsistencyError]
}

func NewLocalVar(name string, typ Type, pos Position, info Info, errT ErrorTrafo) *LocalVar {
	x := &LocalVar{}
	x.name = name
	x.typ = typ
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *LocalVar) Is_Lhs()      {}
func (x *LocalVar) Name() string { return x.name }
func (x *LocalVar) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if !Consistency.ValidUserDefinedIdentifier(x.name) {
			return []*ConsistencyError{NewConsistencyError("Local var name must be valid identifier.", x.pos)}
		}
		return nil
	})
}
func (*LocalVar) ProductPrefix() string    { return "LocalVar" }
func (x *LocalVar) ProductElements() []any { return []any{x.name, x.typ} }
func (*LocalVar) ConstructFrom(args []any) any {
	return NewLocalVar(rt.As[string](args[0]), rt.As[Type](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Result is a special local variable for the result of a function.
type Result struct {
 sourceResult *sourceFunctionResultOwner
	abstractLocalVarBase
	name rt.Lazy[string]
}

func NewResult(typ Type, pos Position, info Info, errT ErrorTrafo) *Result {
	x := &Result{}
	x.typ = typ
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Result) Name() string {
 if x.sourceResult!=nil{if !ScopedSourceFunctionResultKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"source Result owner"})};v,k:=x.name.GetQualified(func()(string,bool){x.sourceResult.nameKnown=true;return "result",true},func(string)bool{return x.sourceResult.nameKnown});if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source Result name Lazy"})};return v}
	return x.name.Get(func() string { return "result" })
}
func (*Result) ProductPrefix() string    { return "Result" }
func (x *Result) ProductElements() []any { if x.sourceResult!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Result native product held"})};return []any{x.typ} }
func (x *Result) ConstructFrom(args []any) any {
 if x.sourceResult!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Result native construct held"})}
	return NewResult(rt.As[Type](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// LocalVarWithVersion is a special local variable with a version for Silicon debugging.
type LocalVarWithVersion struct {
	abstractLocalVarBase
	lhsBase
	name  string
	check rt.Lazy[[]*ConsistencyError]
}

func NewLocalVarWithVersion(name string, typ Type, pos Position, info Info, errT ErrorTrafo) *LocalVarWithVersion {
	x := &LocalVarWithVersion{}
	x.name = name
	x.typ = typ
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *LocalVarWithVersion) Is_Lhs()      {}
func (x *LocalVarWithVersion) Name() string { return x.name }
func (x *LocalVarWithVersion) NameWithoutVersion() string {
	return x.name[:strings.LastIndex(x.name, "@")]
}
func (x *LocalVarWithVersion) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if !Consistency.ValidUserDefinedIdentifier(x.name) {
			return []*ConsistencyError{NewConsistencyError("Local var name must be valid identifier.", x.pos)}
		}
		return nil
	})
}
func (*LocalVarWithVersion) ProductPrefix() string    { return "LocalVarWithVersion" }
func (x *LocalVarWithVersion) ProductElements() []any { return []any{x.name, x.typ} }
func (*LocalVarWithVersion) ConstructFrom(args []any) any {
	return NewLocalVarWithVersion(rt.As[string](args[0]), rt.As[Type](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Mathematical sequences

// SeqExp is the marker trait for all sequence-related expressions.
type SeqExp interface {
	Exp
	PossibleTrigger
	Is_SeqExp()
	Typ() Type
	IsSubtype(other Type) bool
	IsSubtype2(other Typed) bool
}

type seqExpBase struct {
	expBase
	typ rt.Lazy[Type]
}

func (*seqExpBase) Is_SeqExp()                    {}
func (*seqExpBase) Is_PossibleTrigger()           {}
func (b *seqExpBase) IsSubtype(other Type) bool   { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *seqExpBase) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(b.Self().(Typed), other) }

// EmptySeq is the case class EmptySeq(elemTyp: Type) extends SeqExp.
type EmptySeq struct {
	seqExpBase
	elemTyp Type
}

func NewEmptySeq(elemTyp Type, pos Position, info Info, errT ErrorTrafo) *EmptySeq {
	x := &EmptySeq{elemTyp: elemTyp}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *EmptySeq) ElemTyp() Type { return x.elemTyp }
func (x *EmptySeq) Typ() Type {
    if sourceDerivedCollectionMarked(x){return sourceDerivedCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewSeqType(x.elemTyp) })
}
func (x *EmptySeq) GetArgs() []Exp                         { return nil }
func (x *EmptySeq) WithArgs(newArgs []Exp) PossibleTrigger { return x }
func (*EmptySeq) ProductPrefix() string                    { return "EmptySeq" }
func (x *EmptySeq) ProductElements() []any                 { return []any{x.elemTyp} }
func (x *EmptySeq) ConstructFrom(args []any) any {
    if sourceDerivedCollectionMarked(x){if _,k:=sourceDerivedCollectionKnown(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection mirror owner"})};return sourceMarkDerivedCollection(NewEmptySeq(rt.As[Type](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3])))}
	return NewEmptySeq(rt.As[Type](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// ExplicitSeq is the case class ExplicitSeq(elems: Seq[Exp]) extends SeqExp.
type ExplicitSeq struct {
    sourceExplicitCollection *sourceExplicitCollectionOwner
	seqExpBase
	elems     []Exp
	check     rt.Lazy[[]*ConsistencyError]
	desugared rt.Lazy[SeqExp]
}

func NewExplicitSeq(elems []Exp, pos Position, info Info, errT ErrorTrafo) *ExplicitSeq {
	x := &ExplicitSeq{elems: elems}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *ExplicitSeq) Elems() []Exp { return x.elems }
func (x *ExplicitSeq) Typ() Type {
    if x.sourceExplicitCollection!=nil{return sourceExplicitCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewSeqType(rt.Head(x.elems).Typ()) })
}
func (x *ExplicitSeq) Check() []*ConsistencyError {
    if x.sourceExplicitCollection!=nil{return sourceExplicitCollectionCheck(x,&x.check)}
	return x.check.Get(func() []*ConsistencyError {
		s := rt.Concat(
			statement_errIf(len(x.elems) == 0, "Explicit sequence must be non-empty.", x.pos),
		)
		allSame := rt.Forall(rt.Tail(x.elems), func(e Exp) bool { return rt.Equal(e.Typ(), x.elems[0].Typ()) })
		s = rt.Concat(s, statement_errIf(!allSame, "All elements of sequence must have same type.", x.elems[0].Pos()))
		return rt.Concat(s, rt.FlatMap(x.elems, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) }))
	})
}

// Desugared: desugar into singleton sequences and appends.
func (x *ExplicitSeq) Desugared() SeqExp {
	return x.desugared.Get(func() SeqExp {
		switch len(x.elems) {
		case 0:
			panic(rt.NewRuntimeException("did not expect empty sequence"))
		case 1:
			return x
		default:
			a, as := x.elems[0], x.elems[1:]
			var bs SeqExp = NewExplicitSeq([]Exp{a}, x.pos, x.info, x.errT)
			for _, b := range as {
				bs = NewSeqAppend(bs, NewExplicitSeq([]Exp{b}, x.pos, x.info, x.errT), x.pos, x.info, x.errT)
			}
			return bs
		}
	})
}
func (x *ExplicitSeq) GetArgs() []Exp { return x.elems }
func (x *ExplicitSeq) WithArgs(newArgs []Exp) PossibleTrigger {
    if x.sourceExplicitCollection!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit collection native WithArgs"})}
	return NewExplicitSeq(newArgs, x.pos, x.info, x.errT)
}
func (*ExplicitSeq) ProductPrefix() string    { return "ExplicitSeq" }
func (x *ExplicitSeq) ProductElements() []any { return []any{x.elems} }
func (*ExplicitSeq) ConstructFrom(args []any) any {
	return NewExplicitSeq(rt.CastSeq[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// RangeSeq is the case class RangeSeq(low, high) extends SeqExp.
type RangeSeq struct {
	seqExpBase
	low   Exp
	high  Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewRangeSeq(low Exp, high Exp, pos Position, info Info, errT ErrorTrafo) *RangeSeq {
	x := &RangeSeq{low: low, high: high}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *RangeSeq) Low() Exp  { return x.low }
func (x *RangeSeq) High() Exp { return x.high }
func (x *RangeSeq) Typ() Type {
    if sourceDerivedCollectionMarked(x){return sourceDerivedCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewSeqType(Int) })
}
func (x *RangeSeq) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIfMsg(!x.low.Typ().IsSubtype(Int), func() string { return fmt.Sprintf("First parameter of range-sequence expression must be Int, but found %s", rt.Str(x.low.Typ())) }, x.low.Pos()),
			statement_errIfMsg(!x.high.Typ().IsSubtype(Int), func() string { return fmt.Sprintf("Second parameter of range-sequence expression must be Int, but found %s", rt.Str(x.high.Typ())) }, x.high.Pos()),
		)
	})
}
func (x *RangeSeq) GetArgs() []Exp { return []Exp{x.low, x.high} }
func (x *RangeSeq) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewRangeSeq(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*RangeSeq) ProductPrefix() string    { return "RangeSeq" }
func (x *RangeSeq) ProductElements() []any { return []any{x.low, x.high} }
func (x *RangeSeq) ConstructFrom(args []any) any {
    if sourceDerivedCollectionMarked(x){if _,k:=sourceDerivedCollectionKnown(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection mirror owner"})};return sourceMarkDerivedCollection(NewRangeSeq(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4])))}
	return NewRangeSeq(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// SeqAppend is case class SeqAppend(left, right) extends SeqExp with PrettyBinaryExpression.
type SeqAppend struct {
 // Original per-expression lazy operator fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
	seqExpBase
	left  Exp
	right Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewSeqAppend(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *SeqAppend {
	x := &SeqAppend{left: left, right: right}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *SeqAppend) Is_PrettyBinaryExpression() {}
func (x *SeqAppend) Is_PrettyOperatorExpression() {}
func (x *SeqAppend) Left() Exp                  { return x.left }
func (x *SeqAppend) Right() Exp                 { return x.right }
func (x *SeqAppend) Op() string { return x.prettyOp.Get(func()string{return "++"}) }
func (x *SeqAppend) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *SeqAppend) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (x *SeqAppend) Typ() Type {
	return x.typ.Get(func() Type { return x.left.Typ() })
}
func (x *SeqAppend) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if !rt.Equal(x.right.Typ(), x.left.Typ()) {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Left and right sequence types of sequence-append expression must match, but found %s and %s.", rt.Str(x.left.Typ()), rt.Str(x.right.Typ())), x.left.Pos())}
		}
		return nil
	})
}
func (x *SeqAppend) GetArgs() []Exp { return []Exp{x.left, x.right} }
func (x *SeqAppend) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewSeqAppend(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*SeqAppend) ProductPrefix() string    { return "SeqAppend" }
func (x *SeqAppend) ProductElements() []any { return []any{x.left, x.right} }
func (*SeqAppend) ConstructFrom(args []any) any {
	return NewSeqAppend(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// SeqIndex is case class SeqIndex(s, idx) extends SeqExp with PrettyOperatorExpression.
type SeqIndex struct {
	seqExpBase
	s     Exp
	idx   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewSeqIndex(s Exp, idx Exp, pos Position, info Info, errT ErrorTrafo) *SeqIndex {
	x := &SeqIndex{s: s, idx: idx}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *SeqIndex) Is_PrettyOperatorExpression() {}
func (x *SeqIndex) S() Exp                       { return x.s }
func (x *SeqIndex) Idx() Exp                     { return x.idx }
func (x *SeqIndex) Priority() int                { return 10 }
func (x *SeqIndex) Fixity() Fixity               { return NewInfix(LeftAssociative) }
func (x *SeqIndex) Typ() Type {
	return x.typ.Get(func() Type { return rt.As[*SeqType](x.s.Typ()).ElementType() })
}
func (x *SeqIndex) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		_, isSeq := x.s.Typ().(*SeqType)
		return rt.Concat(
			statement_errIfMsg(!isSeq, func() string { return fmt.Sprintf("Expected sequence type but found %s", rt.Str(x.s.Typ())) }, x.s.Pos()),
			statement_errIfMsg(!x.idx.Typ().IsSubtype(Int), func() string { return fmt.Sprintf("Second parameter of sequence-access expression must be Int, but found %s", rt.Str(x.idx.Typ())) }, x.idx.Pos()),
		)
	})
}
func (x *SeqIndex) GetArgs() []Exp { return []Exp{x.s, x.idx} }
func (x *SeqIndex) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewSeqIndex(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*SeqIndex) ProductPrefix() string    { return "SeqIndex" }
func (x *SeqIndex) ProductElements() []any { return []any{x.s, x.idx} }
func (*SeqIndex) ConstructFrom(args []any) any {
	return NewSeqIndex(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// SeqTake is case class SeqTake(s, n) extends SeqExp with PrettyOperatorExpression.
type SeqTake struct {
	seqExpBase
	s     Exp
	n     Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewSeqTake(s Exp, n Exp, pos Position, info Info, errT ErrorTrafo) *SeqTake {
	x := &SeqTake{s: s, n: n}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *SeqTake) Is_PrettyOperatorExpression() {}
func (x *SeqTake) S() Exp                       { return x.s }
func (x *SeqTake) N() Exp                       { return x.n }
func (x *SeqTake) Priority() int                { return 10 }
func (x *SeqTake) Fixity() Fixity               { return NewInfix(LeftAssociative) }
func (x *SeqTake) Typ() Type {
	return x.typ.Get(func() Type { return x.s.Typ() })
}
func (x *SeqTake) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		_, isSeq := x.s.Typ().(*SeqType)
		return rt.Concat(
			statement_errIfMsg(!isSeq, func() string { return fmt.Sprintf("Expected sequence type but found %s", rt.Str(x.s.Typ())) }, x.s.Pos()),
			statement_errIfMsg(!x.n.Typ().IsSubtype(Int), func() string { return fmt.Sprintf("Second parameter of sequence-take expression must be Int, but found %s", rt.Str(x.n.Typ())) }, x.n.Pos()),
		)
	})
}
func (x *SeqTake) GetArgs() []Exp { return []Exp{x.s, x.n} }
func (x *SeqTake) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewSeqTake(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*SeqTake) ProductPrefix() string    { return "SeqTake" }
func (x *SeqTake) ProductElements() []any { return []any{x.s, x.n} }
func (*SeqTake) ConstructFrom(args []any) any {
	return NewSeqTake(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// SeqDrop is case class SeqDrop(s, n) extends SeqExp with PrettyOperatorExpression.
type SeqDrop struct {
	seqExpBase
	s     Exp
	n     Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewSeqDrop(s Exp, n Exp, pos Position, info Info, errT ErrorTrafo) *SeqDrop {
	x := &SeqDrop{s: s, n: n}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *SeqDrop) Is_PrettyOperatorExpression() {}
func (x *SeqDrop) S() Exp                       { return x.s }
func (x *SeqDrop) N() Exp                       { return x.n }
func (x *SeqDrop) Priority() int                { return 10 }
func (x *SeqDrop) Fixity() Fixity               { return NewInfix(LeftAssociative) }
func (x *SeqDrop) Typ() Type {
	return x.typ.Get(func() Type { return x.s.Typ() })
}
func (x *SeqDrop) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		_, isSeq := x.s.Typ().(*SeqType)
		return rt.Concat(
			statement_errIfMsg(!isSeq, func() string { return fmt.Sprintf("Expected sequence type but found %s", rt.Str(x.s.Typ())) }, x.s.Pos()),
			statement_errIfMsg(!x.n.Typ().IsSubtype(Int), func() string { return fmt.Sprintf("Second parameter of sequence-drop expression must be Int, but found %s", rt.Str(x.n.Typ())) }, x.n.Pos()),
		)
	})
}
func (x *SeqDrop) GetArgs() []Exp { return []Exp{x.s, x.n} }
func (x *SeqDrop) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewSeqDrop(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*SeqDrop) ProductPrefix() string    { return "SeqDrop" }
func (x *SeqDrop) ProductElements() []any { return []any{x.s, x.n} }
func (*SeqDrop) ConstructFrom(args []any) any {
	return NewSeqDrop(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// SeqContains is case class SeqContains(elem, s) extends SeqExp with PrettyBinaryExpression.
type SeqContains struct {
 // Original per-expression lazy operator fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
	seqExpBase
	elem  Exp
	s     Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewSeqContains(elem Exp, s Exp, pos Position, info Info, errT ErrorTrafo) *SeqContains {
	x := &SeqContains{elem: elem, s: s}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *SeqContains) Is_PrettyBinaryExpression() {}
func (x *SeqContains) Is_PrettyOperatorExpression() {}
func (x *SeqContains) Left() Exp                  { return x.elem }
func (x *SeqContains) Right() Exp                 { return x.s }
func (x *SeqContains) Op() string { return x.prettyOp.Get(func()string{return "in"}) }
func (x *SeqContains) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *SeqContains) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (x *SeqContains) Typ() Type {
	return x.typ.Get(func() Type { return Bool })
}
func (x *SeqContains) Elem() Exp { return x.elem }
func (x *SeqContains) S() Exp    { return x.s }
func (x *SeqContains) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		s := rt.Concat(
			statement_errIfMsg(!isSeqType(x.s.Typ()), func() string { return fmt.Sprintf("Expected sequence type but found %s", rt.Str(x.s.Typ())) }, x.s.Pos()),
		)
		et := rt.As[*SeqType](x.s.Typ()).ElementType()
		if !x.elem.Typ().IsSubtype(et) {
			s = append(s, NewConsistencyError(fmt.Sprintf("Expected type %s but found %s", rt.Str(et), rt.Str(x.elem.Typ())), x.elem.Pos()))
		}
		return s
	})
}
func isSeqType(t Type) bool           { _, ok := t.(*SeqType); return ok }
func (x *SeqContains) GetArgs() []Exp { return []Exp{x.elem, x.s} }
func (x *SeqContains) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewSeqContains(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*SeqContains) ProductPrefix() string    { return "SeqContains" }
func (x *SeqContains) ProductElements() []any { return []any{x.elem, x.s} }
func (*SeqContains) ConstructFrom(args []any) any {
	return NewSeqContains(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// SeqUpdate is case class SeqUpdate(s, idx, elem) extends SeqExp.
type SeqUpdate struct {
	seqExpBase
	s         Exp
	idx       Exp
	elem      Exp
	check     rt.Lazy[[]*ConsistencyError]
	desugared rt.Lazy[SeqExp]
}

func NewSeqUpdate(s Exp, idx Exp, elem Exp, pos Position, info Info, errT ErrorTrafo) *SeqUpdate {
	x := &SeqUpdate{s: s, idx: idx, elem: elem}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *SeqUpdate) S() Exp    { return x.s }
func (x *SeqUpdate) Idx() Exp  { return x.idx }
func (x *SeqUpdate) Elem() Exp { return x.elem }
func (x *SeqUpdate) Typ() Type {
	return x.typ.Get(func() Type { return x.s.Typ() })
}
func (x *SeqUpdate) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		s := rt.Concat(
			statement_errIfMsg(!isSeqType(x.s.Typ()), func() string { return fmt.Sprintf("Expected sequence type but found %s", rt.Str(x.s.Typ())) }, x.s.Pos()),
			statement_errIfMsg(!x.idx.Typ().IsSubtype(Int), func() string { return fmt.Sprintf("Second parameter of sequence-update expression must be of Int type, but found %s", rt.Str(x.idx.Typ())) }, x.idx.Pos()),
		)
		et := rt.As[*SeqType](x.s.Typ()).ElementType()
		if !x.elem.Typ().IsSubtype(et) {
			s = append(s, NewConsistencyError(fmt.Sprintf("Expected type %s but found %s", rt.Str(et), rt.Str(x.elem.Typ())), x.elem.Pos()))
		}
		return rt.Concat(s, Consistency.CheckPure(x.elem))
	})
}

// DesugaredAssumingIndexInRange builds the sequence as take + singleton + drop.
func (x *SeqUpdate) DesugaredAssumingIndexInRange() SeqExp {
	return x.desugared.Get(func() SeqExp {
		one := NewIntLit(big.NewInt(1), x.pos, x.info, x.errT)
		return NewSeqAppend(
			NewSeqTake(x.s, x.idx, x.pos, x.info, x.errT),
			NewSeqAppend(
				NewExplicitSeq([]Exp{x.elem}, x.pos, x.info, x.errT),
				NewSeqDrop(x.s, NewAdd(x.idx, one, x.pos, x.info, x.errT), x.pos, x.info, x.errT),
				x.pos, x.info, x.errT),
			x.pos, x.info, x.errT)
	})
}
func (x *SeqUpdate) GetArgs() []Exp { return []Exp{x.s, x.idx, x.elem} }
func (x *SeqUpdate) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewSeqUpdate(rt.Head(newArgs), newArgs[1], newArgs[2], x.pos, x.info, x.errT)
}
func (*SeqUpdate) ProductPrefix() string    { return "SeqUpdate" }
func (x *SeqUpdate) ProductElements() []any { return []any{x.s, x.idx, x.elem} }
func (*SeqUpdate) ConstructFrom(args []any) any {
	return NewSeqUpdate(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Exp](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// SeqLength is case class SeqLength(s: Exp) extends SeqExp.
type SeqLength struct {
	seqExpBase
	s     Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewSeqLength(s Exp, pos Position, info Info, errT ErrorTrafo) *SeqLength {
	x := &SeqLength{s: s}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *SeqLength) S() Exp { return x.s }
func (x *SeqLength) Typ() Type {
	return x.typ.Get(func() Type { return Int })
}
func (x *SeqLength) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if !isSeqType(x.s.Typ()) {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected sequence type but found %s", rt.Str(x.s.Typ())), x.s.Pos())}
		}
		return nil
	})
}
func (x *SeqLength) GetArgs() []Exp { return []Exp{x.s} }
func (x *SeqLength) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewSeqLength(rt.Head(newArgs), x.pos, x.info, x.errT)
}
func (*SeqLength) ProductPrefix() string    { return "SeqLength" }
func (x *SeqLength) ProductElements() []any { return []any{x.s} }
func (*SeqLength) ConstructFrom(args []any) any {
	return NewSeqLength(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// --- Mathematical sets and multisets

// SetExp is the marker trait for all set-related expressions.
type SetExp interface {
	Exp
	PossibleTrigger
	Is_SetExp()
}

// MultisetExp is the marker trait for all multiset-related expressions.
type MultisetExp interface {
	Exp
	PossibleTrigger
	Is_MultisetExp()
}

// AnySetExp is the marker trait for expressions that correspond to operations on sets or multisets.
type AnySetExp interface {
	SetExp
	MultisetExp
	Is_AnySetExp()
}

// AnySetUnExp is an AnySetExp that is also a unary expression.
type AnySetUnExp interface {
	AnySetExp
	UnExp
	Is_AnySetUnExp()
}

// AnySetBinExp is an AnySetExp that is also a binary operator expression.
type AnySetBinExp interface {
	AnySetExp
	PrettyBinaryExpression
	BinExp
	Is_AnySetBinExp()
}

// setExpBase provides the shared behaviour of SetExp.
type setExpBase struct {
	expBase
	typ rt.Lazy[Type]
}

func (*setExpBase) Is_SetExp()                    {}
func (*setExpBase) Is_PossibleTrigger()           {}
func (b *setExpBase) IsSubtype(other Type) bool   { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *setExpBase) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(b.Self().(Typed), other) }

// EmptySet is the case class EmptySet(elemTyp: Type) extends SetExp.
type EmptySet struct {
	setExpBase
	elemTyp Type
}

func NewEmptySet(elemTyp Type, pos Position, info Info, errT ErrorTrafo) *EmptySet {
	x := &EmptySet{elemTyp: elemTyp}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *EmptySet) ElemTyp() Type { return x.elemTyp }
func (x *EmptySet) Typ() Type {
    if sourceDerivedCollectionMarked(x){return sourceDerivedCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewSetType(x.elemTyp) })
}
func (x *EmptySet) GetArgs() []Exp                         { return nil }
func (x *EmptySet) WithArgs(newArgs []Exp) PossibleTrigger { return x }
func (*EmptySet) ProductPrefix() string                    { return "EmptySet" }
func (x *EmptySet) ProductElements() []any                 { return []any{x.elemTyp} }
func (x *EmptySet) ConstructFrom(args []any) any {
    if sourceDerivedCollectionMarked(x){if _,k:=sourceDerivedCollectionKnown(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection mirror owner"})};return sourceMarkDerivedCollection(NewEmptySet(rt.As[Type](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3])))}
	return NewEmptySet(rt.As[Type](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// ExplicitSet is case class ExplicitSet(elems: Seq[Exp]) extends SetExp.
type ExplicitSet struct {
    sourceExplicitCollection *sourceExplicitCollectionOwner
	setExpBase
	elems []Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewExplicitSet(elems []Exp, pos Position, info Info, errT ErrorTrafo) *ExplicitSet {
	x := &ExplicitSet{elems: elems}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *ExplicitSet) Elems() []Exp { return x.elems }
func (x *ExplicitSet) Typ() Type {
    if x.sourceExplicitCollection!=nil{return sourceExplicitCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewSetType(rt.Head(x.elems).Typ()) })
}
func (x *ExplicitSet) Check() []*ConsistencyError {
    if x.sourceExplicitCollection!=nil{return sourceExplicitCollectionCheck(x,&x.check)}
	return x.check.Get(func() []*ConsistencyError {
		s := statement_errIf(len(x.elems) == 0, "Explicit set must be non-empty.", x.pos)
		allSame := rt.Forall(rt.Tail(x.elems), func(e Exp) bool { return rt.Equal(e.Typ(), x.elems[0].Typ()) })
		s = rt.Concat(s, statement_errIf(!allSame, "All elements of set must have same type.", x.elems[0].Pos()))
		return rt.Concat(s, rt.FlatMap(x.elems, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) }))
	})
}
func (x *ExplicitSet) GetArgs() []Exp { return x.elems }
func (x *ExplicitSet) WithArgs(newArgs []Exp) PossibleTrigger {
    if x.sourceExplicitCollection!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit collection native WithArgs"})}
	return NewExplicitSet(newArgs, x.pos, x.info, x.errT)
}
func (*ExplicitSet) ProductPrefix() string    { return "ExplicitSet" }
func (x *ExplicitSet) ProductElements() []any { return []any{x.elems} }
func (*ExplicitSet) ConstructFrom(args []any) any {
	return NewExplicitSet(rt.CastSeq[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// multisetExpBase provides the shared behaviour of MultisetExp.
type multisetExpBase struct {
	expBase
	typ rt.Lazy[Type]
}

func (*multisetExpBase) Is_MultisetExp()             {}
func (*multisetExpBase) Is_PossibleTrigger()         {}
func (b *multisetExpBase) IsSubtype(other Type) bool { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *multisetExpBase) IsSubtype2(other Typed) bool {
	return Typed_IsSubtype2(b.Self().(Typed), other)
}

// EmptyMultiset is case class EmptyMultiset(elemTyp: Type) extends MultisetExp.
type EmptyMultiset struct {
	multisetExpBase
	elemTyp Type
}

func NewEmptyMultiset(elemTyp Type, pos Position, info Info, errT ErrorTrafo) *EmptyMultiset {
	x := &EmptyMultiset{elemTyp: elemTyp}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *EmptyMultiset) ElemTyp() Type { return x.elemTyp }
func (x *EmptyMultiset) Typ() Type {
    if sourceDerivedCollectionMarked(x){return sourceDerivedCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewMultisetType(x.elemTyp) })
}
func (x *EmptyMultiset) GetArgs() []Exp                         { return nil }
func (x *EmptyMultiset) WithArgs(newArgs []Exp) PossibleTrigger { return x }
func (*EmptyMultiset) ProductPrefix() string                    { return "EmptyMultiset" }
func (x *EmptyMultiset) ProductElements() []any                 { return []any{x.elemTyp} }
func (x *EmptyMultiset) ConstructFrom(args []any) any {
    if sourceDerivedCollectionMarked(x){if _,k:=sourceDerivedCollectionKnown(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection mirror owner"})};return sourceMarkDerivedCollection(NewEmptyMultiset(rt.As[Type](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3])))}
	return NewEmptyMultiset(rt.As[Type](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// ExplicitMultiset is case class ExplicitMultiset(elems: Seq[Exp]) extends MultisetExp.
type ExplicitMultiset struct {
    sourceExplicitCollection *sourceExplicitCollectionOwner
	multisetExpBase
	elems []Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewExplicitMultiset(elems []Exp, pos Position, info Info, errT ErrorTrafo) *ExplicitMultiset {
	x := &ExplicitMultiset{elems: elems}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *ExplicitMultiset) Elems() []Exp { return x.elems }
func (x *ExplicitMultiset) Typ() Type {
    if x.sourceExplicitCollection!=nil{return sourceExplicitCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewMultisetType(rt.Head(x.elems).Typ()) })
}
func (x *ExplicitMultiset) Check() []*ConsistencyError {
    if x.sourceExplicitCollection!=nil{return sourceExplicitCollectionCheck(x,&x.check)}
	return x.check.Get(func() []*ConsistencyError {
		s := statement_errIf(len(x.elems) == 0, "Explicit multiset must be non-empty.", x.pos)
		allSame := rt.Forall(rt.Tail(x.elems), func(e Exp) bool { return rt.Equal(e.Typ(), x.elems[0].Typ()) })
		s = rt.Concat(s, statement_errIf(!allSame, "All elements of multiset must have same type.", x.elems[0].Pos()))
		return rt.Concat(s, rt.FlatMap(x.elems, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) }))
	})
}
func (x *ExplicitMultiset) GetArgs() []Exp { return x.elems }
func (x *ExplicitMultiset) WithArgs(newArgs []Exp) PossibleTrigger {
    if x.sourceExplicitCollection!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit collection native WithArgs"})}
	return NewExplicitMultiset(newArgs, x.pos, x.info, x.errT)
}
func (*ExplicitMultiset) ProductPrefix() string    { return "ExplicitMultiset" }
func (x *ExplicitMultiset) ProductElements() []any { return []any{x.elems} }
func (*ExplicitMultiset) ConstructFrom(args []any) any {
	return NewExplicitMultiset(rt.CastSeq[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// anySetExpBase provides the shared behaviour of AnySetExp.
type anySetExpBase struct {
	expBase
	typ rt.Lazy[Type]
}

func (*anySetExpBase) Is_AnySetExp()               {}
func (*anySetExpBase) Is_SetExp()                  {}
func (*anySetExpBase) Is_MultisetExp()             {}
func (*anySetExpBase) Is_PossibleTrigger()         {}
func (b *anySetExpBase) IsSubtype(other Type) bool { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *anySetExpBase) IsSubtype2(other Typed) bool {
	return Typed_IsSubtype2(b.Self().(Typed), other)
}

// anySetBinBase is the shared base of the AnySetBinExp classes.
type anySetBinBase struct {
	anySetExpBase
	left  Exp
	right Exp
}

func (b *anySetBinBase) Is_AnySetBinExp() {}
func (b *anySetBinBase) Is_BinExp()       {}
func (b *anySetBinBase) Left() Exp        { return b.left }
func (b *anySetBinBase) Right() Exp       { return b.right }
func (b *anySetBinBase) Args2() []Exp     { return []Exp{b.left, b.right} }
func (b *anySetBinBase) Args() []Exp      { return b.Args2() }


// isSetOrMultiset checks left.typ is InstanceOf[SetType] || InstanceOf[MultisetType].
func isSetOrMultiset(t Type) bool {
	if _, ok := t.(*SetType); ok {
		return true
	}
	_, ok := t.(*MultisetType)
	return ok
}

// AnySetUnion is case class AnySetUnion(left, right) extends AnySetBinExp.
type AnySetUnion struct {
 // Original per-expression lazy operator fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
	anySetBinBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewAnySetUnion(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *AnySetUnion {
	x := &AnySetUnion{}
	x.left, x.right = left, right
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *AnySetUnion) Is_PrettyBinaryExpression() {}
func (x *AnySetUnion) Is_PrettyOperatorExpression() {}
func (x *AnySetUnion) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *AnySetUnion) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (x *AnySetUnion) Op() string { return x.prettyOp.Get(func()string{return "union"}) }
func (x *AnySetUnion) Typ() Type {
	return x.typ.Get(func() Type { return x.left.Typ() })
}
func (x *AnySetUnion) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!rt.Equal(x.left.Typ(), x.right.Typ()), "Left and right operand types must match", x.left.Pos()),
			statement_errIfMsg(!isSetOrMultiset(x.left.Typ()), func() string { return fmt.Sprintf("Expected SetType or MultisetType, but found %s", rt.Str(x.left.Typ())) }, x.left.Pos()),
		)
	})
}
func (x *AnySetUnion) GetArgs() []Exp { return []Exp{x.left, x.right} }
func (x *AnySetUnion) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewAnySetUnion(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*AnySetUnion) ProductPrefix() string    { return "AnySetUnion" }
func (x *AnySetUnion) ProductElements() []any { return []any{x.left, x.right} }
func (*AnySetUnion) ConstructFrom(args []any) any {
	return NewAnySetUnion(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// AnySetIntersection is case class AnySetIntersection(left, right) extends AnySetBinExp.
type AnySetIntersection struct {
 // Original per-expression lazy operator fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
	anySetBinBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewAnySetIntersection(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *AnySetIntersection {
	x := &AnySetIntersection{}
	x.left, x.right = left, right
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *AnySetIntersection) Is_PrettyBinaryExpression() {}
func (x *AnySetIntersection) Is_PrettyOperatorExpression() {}
func (x *AnySetIntersection) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *AnySetIntersection) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (x *AnySetIntersection) Op() string { return x.prettyOp.Get(func()string{return "intersection"}) }
func (x *AnySetIntersection) Typ() Type {
	return x.typ.Get(func() Type { return x.left.Typ() })
}
func (x *AnySetIntersection) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!rt.Equal(x.left.Typ(), x.right.Typ()), "Left and right operand types must match", x.left.Pos()),
			statement_errIfMsg(!isSetOrMultiset(x.left.Typ()), func() string { return fmt.Sprintf("Expected SetType or MultisetType, but found %s", rt.Str(x.left.Typ())) }, x.left.Pos()),
		)
	})
}
func (x *AnySetIntersection) GetArgs() []Exp { return []Exp{x.left, x.right} }
func (x *AnySetIntersection) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewAnySetIntersection(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*AnySetIntersection) ProductPrefix() string    { return "AnySetIntersection" }
func (x *AnySetIntersection) ProductElements() []any { return []any{x.left, x.right} }
func (*AnySetIntersection) ConstructFrom(args []any) any {
	return NewAnySetIntersection(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// AnySetSubset is case class AnySetSubset(left, right) extends AnySetBinExp.
type AnySetSubset struct {
 // Original per-expression lazy operator fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
	anySetBinBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewAnySetSubset(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *AnySetSubset {
	x := &AnySetSubset{}
	x.left, x.right = left, right
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *AnySetSubset) Is_PrettyBinaryExpression() {}
func (x *AnySetSubset) Is_PrettyOperatorExpression() {}
func (x *AnySetSubset) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *AnySetSubset) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (x *AnySetSubset) Op() string { return x.prettyOp.Get(func()string{return "subset"}) }
func (x *AnySetSubset) Typ() Type {
	return x.typ.Get(func() Type { return Bool })
}
func (x *AnySetSubset) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!rt.Equal(x.left.Typ(), x.right.Typ()), "Left and right operand types must match", x.left.Pos()),
			statement_errIfMsg(!isSetOrMultiset(x.left.Typ()), func() string { return fmt.Sprintf("Expected SetType or MultisetType, but found %s", rt.Str(x.left.Typ())) }, x.left.Pos()),
		)
	})
}
func (x *AnySetSubset) GetArgs() []Exp { return []Exp{x.left, x.right} }
func (x *AnySetSubset) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewAnySetSubset(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*AnySetSubset) ProductPrefix() string    { return "AnySetSubset" }
func (x *AnySetSubset) ProductElements() []any { return []any{x.left, x.right} }
func (*AnySetSubset) ConstructFrom(args []any) any {
	return NewAnySetSubset(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// AnySetMinus is case class AnySetMinus(left, right) extends AnySetBinExp.
type AnySetMinus struct {
 // Original per-expression lazy operator fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
	anySetBinBase
	check rt.Lazy[[]*ConsistencyError]
}

func NewAnySetMinus(left Exp, right Exp, pos Position, info Info, errT ErrorTrafo) *AnySetMinus {
	x := &AnySetMinus{}
	x.left, x.right = left, right
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *AnySetMinus) Is_PrettyBinaryExpression() {}
func (x *AnySetMinus) Is_PrettyOperatorExpression() {}
func (x *AnySetMinus) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *AnySetMinus) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (x *AnySetMinus) Op() string { return x.prettyOp.Get(func()string{return "setminus"}) }
func (x *AnySetMinus) Typ() Type {
	return x.typ.Get(func() Type { return x.left.Typ() })
}
func (x *AnySetMinus) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!rt.Equal(x.left.Typ(), x.right.Typ()), "Left and right operand types must match", x.left.Pos()),
			statement_errIfMsg(!isSetOrMultiset(x.left.Typ()), func() string { return fmt.Sprintf("Expected SetType or MultisetType, but found %s", rt.Str(x.left.Typ())) }, x.left.Pos()),
		)
	})
}
func (x *AnySetMinus) GetArgs() []Exp { return []Exp{x.left, x.right} }
func (x *AnySetMinus) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewAnySetMinus(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*AnySetMinus) ProductPrefix() string    { return "AnySetMinus" }
func (x *AnySetMinus) ProductElements() []any { return []any{x.left, x.right} }
func (*AnySetMinus) ConstructFrom(args []any) any {
	return NewAnySetMinus(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// AnySetContains is case class AnySetContains(elem, s) extends AnySetBinExp.
type AnySetContains struct {
 // Original per-expression lazy operator fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
	anySetExpBase
	elem  Exp
	s     Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewAnySetContains(elem Exp, s Exp, pos Position, info Info, errT ErrorTrafo) *AnySetContains {
	x := &AnySetContains{elem: elem, s: s}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *AnySetContains) Is_AnySetBinExp()           {}
func (x *AnySetContains) Is_BinExp()                 {}
func (x *AnySetContains) Is_PrettyBinaryExpression() {}
func (x *AnySetContains) Is_PrettyOperatorExpression() {}
func (x *AnySetContains) Elem() Exp                  { return x.elem }
func (x *AnySetContains) S() Exp                     { return x.s }
func (x *AnySetContains) Left() Exp                  { return x.elem }
func (x *AnySetContains) Right() Exp                 { return x.s }
func (x *AnySetContains) Args2() []Exp               { return []Exp{x.elem, x.s} }
func (x *AnySetContains) Args() []Exp    { return x.Args2() }
func (x *AnySetContains) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *AnySetContains) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (x *AnySetContains) Op() string { return x.prettyOp.Get(func()string{return "in"}) }
func (x *AnySetContains) Typ() Type {
	return x.typ.Get(func() Type {
		if isSetType(x.s.Typ()) {
			return Bool
		}
		return Int
	})
}
func isSetType(t Type) bool { _, ok := t.(*SetType); return ok }
func (x *AnySetContains) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		ok := false
		if st, isSet := x.s.Typ().(*SetType); isSet && x.elem.Typ().IsSubtype(st.ElementType()) {
			ok = true
		}
		if mt, isMS := x.s.Typ().(*MultisetType); isMS && x.elem.Typ().IsSubtype(mt.ElementType()) {
			ok = true
		}
		if !ok {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Set type %s and element type %s must be compatible.", rt.Str(x.s.Typ()), rt.Str(x.elem.Typ())), x.elem.Pos())}
		}
		return nil
	})
}
func (x *AnySetContains) GetArgs() []Exp { return []Exp{x.elem, x.s} }
func (x *AnySetContains) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewAnySetContains(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*AnySetContains) ProductPrefix() string    { return "AnySetContains" }
func (x *AnySetContains) ProductElements() []any { return []any{x.elem, x.s} }
func (*AnySetContains) ConstructFrom(args []any) any {
	return NewAnySetContains(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// AnySetCardinality is case class AnySetCardinality(s: Exp) extends AnySetUnExp.
type AnySetCardinality struct {
	anySetExpBase
	exp   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewAnySetCardinality(s Exp, pos Position, info Info, errT ErrorTrafo) *AnySetCardinality {
	x := &AnySetCardinality{exp: s}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *AnySetCardinality) Is_AnySetUnExp() {}
func (x *AnySetCardinality) Is_UnExp()       {}
func (x *AnySetCardinality) S() Exp          { return x.exp }
func (x *AnySetCardinality) Exp() Exp        { return x.exp }
func (x *AnySetCardinality) Args2() []Exp    { return []Exp{x.exp} }
func (x *AnySetCardinality) Args() []Exp     { return x.Args2() }
func (x *AnySetCardinality) Typ() Type {
	return x.typ.Get(func() Type { return Int })
}
func (x *AnySetCardinality) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if !isSetOrMultiset(x.exp.Typ()) {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Set type expected SetType or MultisetType, but found %s", rt.Str(x.exp.Typ())), x.exp.Pos())}
		}
		return nil
	})
}
func (x *AnySetCardinality) GetArgs() []Exp { return []Exp{x.exp} }
func (x *AnySetCardinality) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewAnySetCardinality(rt.Head(newArgs), x.pos, x.info, x.errT)
}
func (*AnySetCardinality) ProductPrefix() string    { return "AnySetCardinality" }
func (x *AnySetCardinality) ProductElements() []any { return []any{x.exp} }
func (*AnySetCardinality) ConstructFrom(args []any) any {
	return NewAnySetCardinality(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// --- Mathematical maps

// MapExp is the marker trait for all map-related expressions.
type MapExp interface {
	Exp
	PossibleTrigger
	Is_MapExp()
	Typ() Type
	IsSubtype(other Type) bool
	IsSubtype2(other Typed) bool
}

type mapExpBase struct {
	expBase
	typ rt.Lazy[Type]
}

func (*mapExpBase) Is_MapExp()                    {}
func (*mapExpBase) Is_PossibleTrigger()           {}
func (b *mapExpBase) IsSubtype(other Type) bool   { return Typed_IsSubtype(b.Self().(Typed), other) }
func (b *mapExpBase) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(b.Self().(Typed), other) }

// EmptyMap is case class EmptyMap(keyType, valueType) extends MapExp.
type EmptyMap struct {
	mapExpBase
	keyType   Type
	valueType Type
}

func NewEmptyMap(keyType Type, valueType Type, pos Position, info Info, errT ErrorTrafo) *EmptyMap {
	x := &EmptyMap{keyType: keyType, valueType: valueType}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *EmptyMap) KeyType() Type   { return x.keyType }
func (x *EmptyMap) ValueType() Type { return x.valueType }
func (x *EmptyMap) Typ() Type {
    if sourceDerivedCollectionMarked(x){return sourceDerivedCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewMapType(x.keyType, x.valueType) })
}
func (x *EmptyMap) GetArgs() []Exp                         { return nil }
func (x *EmptyMap) WithArgs(newArgs []Exp) PossibleTrigger { return x }
func (*EmptyMap) ProductPrefix() string                    { return "EmptyMap" }
func (x *EmptyMap) ProductElements() []any                 { return []any{x.keyType, x.valueType} }
func (x *EmptyMap) ConstructFrom(args []any) any {
    if sourceDerivedCollectionMarked(x){if _,k:=sourceDerivedCollectionKnown(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection mirror owner"})};return sourceMarkDerivedCollection(NewEmptyMap(rt.As[Type](args[0]), rt.As[Type](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4])))}
	return NewEmptyMap(rt.As[Type](args[0]), rt.As[Type](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// ExplicitMap is case class ExplicitMap(elems: Seq[Exp]) extends MapExp.
type ExplicitMap struct {
    sourceExplicitCollection *sourceExplicitCollectionOwner
	mapExpBase
	elems     []Exp
	pairs     rt.Lazy[[]*Maplet]
	keyType   rt.Lazy[Type]
	valueType rt.Lazy[Type]
	check     rt.Lazy[[]*ConsistencyError]
	desugared rt.Lazy[MapExp]
}

func NewExplicitMap(elems []Exp, pos Position, info Info, errT ErrorTrafo) *ExplicitMap {
	x := &ExplicitMap{elems: elems}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *ExplicitMap) Elems() []Exp { return x.elems }
func (x *ExplicitMap) Pairs() []*Maplet {
    if x.sourceExplicitCollection!=nil{p,known:=sourceExplicitMapPairs(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual explicit Map pairs"})};return p.Values()}
	return x.pairs.Get(func() []*Maplet {
		var out []*Maplet
		for _, e := range x.elems {
			if p, ok := e.(*Maplet); ok {
				out = append(out, p)
			}
		}
		return out
	})
}
func (x *ExplicitMap) KeyType() Type {
    if x.sourceExplicitCollection!=nil{return sourceExplicitMapComponent(x,true)}
	return x.keyType.Get(func() Type { return rt.Head(x.Pairs()).Key().Typ() })
}
func (x *ExplicitMap) ValueType() Type {
    if x.sourceExplicitCollection!=nil{return sourceExplicitMapComponent(x,false)}
	return x.valueType.Get(func() Type { return rt.Head(x.Pairs()).Value().Typ() })
}
func (x *ExplicitMap) Typ() Type {
    if x.sourceExplicitCollection!=nil{return sourceExplicitCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewMapType(x.KeyType(), x.ValueType()) })
}
func (x *ExplicitMap) Check() []*ConsistencyError {
    if x.sourceExplicitCollection!=nil{return sourceExplicitCollectionCheck(x,&x.check)}
	return x.check.Get(func() []*ConsistencyError {
		pairs := x.Pairs()
		s := rt.Concat(
			statement_errIf(len(x.elems) == 0, "Explicit map must be non-empty.", x.pos),
			statement_errIf(len(x.elems) != len(pairs), "All elements of a map must be key-value pairs.", x.pos),
		)
		keysSame := rt.Forall(rt.Tail(pairs), func(e *Maplet) bool { return rt.Equal(e.Key().Typ(), pairs[0].Key().Typ()) })
		s = rt.Concat(s, statement_errIf(!keysSame, "All keys within the map must have same type.", pairs[0].Key().Pos()))
		valsSame := rt.Forall(rt.Tail(pairs), func(e *Maplet) bool { return rt.Equal(e.Value().Typ(), pairs[0].Value().Typ()) })
		s = rt.Concat(s, statement_errIf(!valsSame, "All values within the map must have same type.", pairs[0].Value().Pos()))
		return rt.Concat(s, rt.FlatMap(x.elems, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) }))
	})
}

// Desugared: desugar this explicit map into a nested sequence of map updates, started from an
// empty map.
func (x *ExplicitMap) Desugared() MapExp {
	return x.desugared.Get(func() MapExp {
		pairs := x.Pairs()
		var m MapExp = NewEmptyMap(x.KeyType(), x.ValueType(), x.pos, x.info, x.errT)
		for _, p := range pairs {
			m = NewMapUpdate(m, p.Key(), p.Value(), x.pos, x.info, x.errT)
		}
		return m
	})
}
func (x *ExplicitMap) GetArgs() []Exp { return x.elems }
func (x *ExplicitMap) WithArgs(newArgs []Exp) PossibleTrigger {
    if x.sourceExplicitCollection!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit collection native WithArgs"})}
	return NewExplicitMap(newArgs, x.pos, x.info, x.errT)
}
func (*ExplicitMap) ProductPrefix() string    { return "ExplicitMap" }
func (x *ExplicitMap) ProductElements() []any { return []any{x.elems} }
func (*ExplicitMap) ConstructFrom(args []any) any {
	return NewExplicitMap(rt.CastSeq[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Maplet is a single map entry as a key-value pair.
type Maplet struct {
	mapExpBase
	key       Exp
	value     Exp
	desugared rt.Lazy[MapExp]
}

func NewMaplet(key Exp, value Exp, pos Position, info Info, errT ErrorTrafo) *Maplet {
	x := &Maplet{key: key, value: value}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *Maplet) Key() Exp   { return x.key }
func (x *Maplet) Value() Exp { return x.value }
func (x *Maplet) Typ() Type {
    if sourceDerivedCollectionMarked(x){return sourceDerivedCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewMapType(x.key.Typ(), x.value.Typ()) })
}
func (x *Maplet) GetArgs() []Exp { return []Exp{x.key, x.value} }
func (x *Maplet) WithArgs(args []Exp) PossibleTrigger {
	return NewMaplet(rt.Head(args), args[1], x.pos, x.info, x.errT)
}
func (x *Maplet) Desugared() MapExp {
	return x.desugared.Get(func() MapExp {
		return NewMapUpdate(NewEmptyMap(x.key.Typ(), x.value.Typ(), x.pos, x.info, x.errT), x.key, x.value, x.pos, x.info, x.errT)
	})
}
func (*Maplet) ProductPrefix() string    { return "Maplet" }
func (x *Maplet) ProductElements() []any { return []any{x.key, x.value} }
func (x *Maplet) ConstructFrom(args []any) any {
    if sourceDerivedCollectionMarked(x){if _,k:=sourceDerivedCollectionKnown(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection mirror owner"})};return sourceMarkDerivedCollection(NewMaplet(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4])))}
	return NewMaplet(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// MapUpdate is the same map as `base`, but with `key` mapping to `value`.
type MapUpdate struct {
	mapExpBase
	base  Exp
	key   Exp
	value Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewMapUpdate(base Exp, key Exp, value Exp, pos Position, info Info, errT ErrorTrafo) *MapUpdate {
	x := &MapUpdate{base: base, key: key, value: value}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *MapUpdate) Base() Exp  { return x.base }
func (x *MapUpdate) Key() Exp   { return x.key }
func (x *MapUpdate) Value() Exp { return x.value }
func (x *MapUpdate) Typ() Type {
	return x.typ.Get(func() Type { return x.base.Typ() })
}
func (x *MapUpdate) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		s := Consistency.CheckPure(x.value)
		if mt, ok := x.base.Typ().(*MapType); ok {
			s = rt.Concat(s,
				statement_errIfMsg(!x.key.Typ().IsSubtype(mt.KeyType()), func() string { return fmt.Sprintf("Expected the key to be of type %s, but found %s", rt.Str(mt.KeyType()), rt.Str(x.key.Typ())) }, x.key.Pos()),
				statement_errIfMsg(!x.value.Typ().IsSubtype(mt.ValueType()), func() string { return fmt.Sprintf("Expected the value to be of type %s, but found %s", rt.Str(mt.ValueType()), rt.Str(x.value.Typ())) }, x.value.Pos()),
			)
		} else {
			s = rt.Concat(s, statement_errIfMsg(true, func() string { return fmt.Sprintf("Expected map type but found %s", rt.Str(x.base.Typ())) }, x.base.Pos()))
		}
		return s
	})
}
func (x *MapUpdate) GetArgs() []Exp { return []Exp{x.base, x.key, x.value} }
func (x *MapUpdate) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewMapUpdate(rt.Head(newArgs), newArgs[1], newArgs[2], x.pos, x.info, x.errT)
}
func (*MapUpdate) ProductPrefix() string    { return "MapUpdate" }
func (x *MapUpdate) ProductElements() []any { return []any{x.base, x.key, x.value} }
func (*MapUpdate) ConstructFrom(args []any) any {
	return NewMapUpdate(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Exp](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// MapLookup is lookup of the value within the map `base` at the given `key`.
type MapLookup struct {
	mapExpBase
	base  Exp
	key   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewMapLookup(base Exp, key Exp, pos Position, info Info, errT ErrorTrafo) *MapLookup {
	x := &MapLookup{base: base, key: key}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *MapLookup) Base() Exp { return x.base }
func (x *MapLookup) Key() Exp  { return x.key }
func (x *MapLookup) Typ() Type {
	return x.typ.Get(func() Type { return rt.As[*MapType](x.base.Typ()).ValueType() })
}
func (x *MapLookup) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if mt, ok := x.base.Typ().(*MapType); ok {
			if !x.key.Typ().IsSubtype(mt.KeyType()) {
				return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected the key to be of type %s, but found %s", rt.Str(mt.KeyType()), rt.Str(x.key.Typ())), x.key.Pos())}
			}
			return nil
		}
		return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected map type but found %s", rt.Str(x.base.Typ())), x.base.Pos())}
	})
}
func (x *MapLookup) GetArgs() []Exp { return []Exp{x.base, x.key} }
func (x *MapLookup) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewMapLookup(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}
func (*MapLookup) ProductPrefix() string    { return "MapLookup" }
func (x *MapLookup) ProductElements() []any { return []any{x.base, x.key} }
func (*MapLookup) ConstructFrom(args []any) any {
	return NewMapLookup(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// MapContains determines whether `key` is mapped by (contained in) the given map `base`.
type MapContains struct {
 // Original per-expression lazy operator fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
	mapExpBase
	key       Exp
	base      Exp
	check     rt.Lazy[[]*ConsistencyError]
	desugared rt.Lazy[SetExp]
}

func NewMapContains(key Exp, base Exp, pos Position, info Info, errT ErrorTrafo) *MapContains {
	x := &MapContains{key: key, base: base}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *MapContains) Is_PrettyBinaryExpression() {}
func (x *MapContains) Is_PrettyOperatorExpression() {}
func (x *MapContains) Key() Exp                   { return x.key }
func (x *MapContains) Base() Exp                  { return x.base }
func (x *MapContains) Left() Exp                  { return x.key }
func (x *MapContains) Right() Exp                 { return x.base }
func (x *MapContains) Op() string { return x.prettyOp.Get(func()string{return "in"}) }
func (x *MapContains) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *MapContains) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (x *MapContains) Typ() Type {
	return x.typ.Get(func() Type { return Bool })
}
func (x *MapContains) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if mt, ok := x.base.Typ().(*MapType); ok {
			if !x.key.Typ().IsSubtype(mt.KeyType()) {
				return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected the key to be of type %s, but found %s", rt.Str(mt.KeyType()), rt.Str(x.key.Typ())), x.key.Pos())}
			}
			return nil
		}
		return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected map type but found %s", rt.Str(x.base.Typ())), x.base.Pos())}
	})
}
func (x *MapContains) GetArgs() []Exp { return []Exp{x.key, x.base} }
func (x *MapContains) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewMapContains(rt.Head(newArgs), newArgs[1], x.pos, x.info, x.errT)
}

// Desugared: key in domain(base).
func (x *MapContains) Desugared() SetExp {
	return x.desugared.Get(func() SetExp {
		return NewAnySetContains(x.key, NewMapDomain(x.base, x.base.Pos(), x.base.Info(), x.base.ErrT()), x.pos, x.info, x.errT)
	})
}
func (*MapContains) ProductPrefix() string    { return "MapContains" }
func (x *MapContains) ProductElements() []any { return []any{x.key, x.base} }
func (*MapContains) ConstructFrom(args []any) any {
	return NewMapContains(rt.As[Exp](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// MapCardinality is the number of keys mapped by the given map `base`.
type MapCardinality struct {
	mapExpBase
	base  Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewMapCardinality(base Exp, pos Position, info Info, errT ErrorTrafo) *MapCardinality {
	x := &MapCardinality{base: base}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *MapCardinality) Base() Exp { return x.base }
func (x *MapCardinality) Typ() Type {
	return x.typ.Get(func() Type { return Int })
}
func (x *MapCardinality) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if _, ok := x.base.Typ().(*MapType); !ok {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected map type but found %s", rt.Str(x.base.Typ())), x.base.Pos())}
		}
		return nil
	})
}
func (x *MapCardinality) GetArgs() []Exp { return []Exp{x.base} }
func (x *MapCardinality) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewMapCardinality(rt.Head(newArgs), x.pos, x.info, x.errT)
}
func (*MapCardinality) ProductPrefix() string    { return "MapCardinality" }
func (x *MapCardinality) ProductElements() []any { return []any{x.base} }
func (*MapCardinality) ConstructFrom(args []any) any {
	return NewMapCardinality(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// MapDomain is the domain of the given map `base`; that is, the set of all keys containing a
// mapping in `base`.
type MapDomain struct {
	anySetExpBase
	base  Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewMapDomain(base Exp, pos Position, info Info, errT ErrorTrafo) *MapDomain {
	x := &MapDomain{base: base}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *MapDomain) Base() Exp { return x.base }
func (x *MapDomain) Typ() Type {
    if sourceDerivedCollectionMarked(x){return sourceDerivedCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewSetType(rt.As[*MapType](x.base.Typ()).KeyType()) })
}
func (x *MapDomain) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if _, ok := x.base.Typ().(*MapType); !ok {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected map type but found %s", rt.Str(x.base.Typ())), x.base.Pos())}
		}
		return nil
	})
}
func (x *MapDomain) GetArgs() []Exp { return []Exp{x.base} }
func (x *MapDomain) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewMapDomain(rt.Head(newArgs), x.pos, x.info, x.errT)
}
func (*MapDomain) ProductPrefix() string    { return "MapDomain" }
func (x *MapDomain) ProductElements() []any { return []any{x.base} }
func (x *MapDomain) ConstructFrom(args []any) any {
    if sourceDerivedCollectionMarked(x){if _,k:=sourceDerivedCollectionKnown(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection mirror owner"})};return sourceMarkDerivedCollection(NewMapDomain(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3])))}
	return NewMapDomain(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// MapRange is the range (or image) of the given map `base`; that is, the set of all values to
// which a mapping is contained in `base`.
type MapRange struct {
	anySetExpBase
	base  Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewMapRange(base Exp, pos Position, info Info, errT ErrorTrafo) *MapRange {
	x := &MapRange{base: base}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x);x.sourceInitSimplified(x)
	return x
}

func (x *MapRange) Base() Exp { return x.base }
func (x *MapRange) Typ() Type {
    if sourceDerivedCollectionMarked(x){return sourceDerivedCollectionType(x,&x.typ)}
	return x.typ.Get(func() Type { return NewSetType(rt.As[*MapType](x.base.Typ()).ValueType()) })
}
func (x *MapRange) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if _, ok := x.base.Typ().(*MapType); !ok {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Expected map type but found %s", rt.Str(x.base.Typ())), x.base.Pos())}
		}
		return nil
	})
}
func (x *MapRange) GetArgs() []Exp { return []Exp{x.base} }
func (x *MapRange) WithArgs(newArgs []Exp) PossibleTrigger {
	return NewMapRange(rt.Head(newArgs), x.pos, x.info, x.errT)
}
func (*MapRange) ProductPrefix() string    { return "MapRange" }
func (x *MapRange) ProductElements() []any { return []any{x.base} }
func (x *MapRange) ConstructFrom(args []any) any {
    if sourceDerivedCollectionMarked(x){if _,k:=sourceDerivedCollectionKnown(x);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection mirror owner"})};return sourceMarkDerivedCollection(NewMapRange(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3])))}
	return NewMapRange(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// FuncLikeAppObjT is the companion object FuncLikeApp.
type FuncLikeAppObjT struct{ _ byte }

var FuncLikeAppObj = &FuncLikeAppObjT{}

func (*FuncLikeAppObjT) Unapply(fa FuncLikeApp) rt.Option[rt.Tuple2[string, []Exp]] {
	return rt.Some(rt.T2(fa.Funcname(), fa.Args()))
}

// Apply builds a FuncApp or DomainFuncApp from a FuncLike.
func (*FuncLikeAppObjT) Apply(f FuncLike, args []Exp, typVars rt.Map[*TypeVar, Type]) Exp {
	switch v := f.(type) {
	case *Function:
		return FuncAppObj.Apply(v, args, NoPosition, NoInfo, NoTrafos)
	case *DomainFunc:
		return DomainFuncAppObj.Apply(v, args, typVars, NoPosition, NoInfo, NoTrafos)
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("should not occur: %s (class %s)", rt.Str(f), rt.JavaClassName("viper.silver.ast", f))))
}

// BinExpObjT is the companion object BinExp.
type BinExpObjT struct{ _ byte }

var BinExpObj = &BinExpObjT{}

func (*BinExpObjT) Unapply(b BinExp) rt.Option[rt.Tuple2[Exp, Exp]] {
	return rt.Some(rt.T2(b.Left(), b.Right()))
}

// UnExpObjT is the companion object UnExp.
type UnExpObjT struct{ _ byte }

var UnExpObj = &UnExpObjT{}

func (*UnExpObjT) Unapply(u UnExp) rt.Option[Exp] {
	return rt.Some(u.Exp())
}

// DomainBinExpObjT is the companion object DomainBinExp.
type DomainBinExpObjT struct{ _ byte }

var DomainBinExpObj = &DomainBinExpObjT{}

func (*DomainBinExpObjT) Unapply(e DomainBinExp) rt.Option[rt.Tuple3[Exp, BinOp, Exp]] {
	return rt.Some(rt.T3(e.Left(), e.Funct(), e.Right()))
}
