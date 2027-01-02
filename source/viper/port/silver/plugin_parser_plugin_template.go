// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/ParserPluginTemplate.scala

package silver

import (
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/rt"
)

// Extension is the companion-object type alias `Extension[T] = P[_] => P[T]`.
// In this port the fastparse context is passed when a parser runs, so an extension is a plain
// parser (the shape silicon's TryBlockParserPlugin already relies on).
type Extension[T any] = fastparse.P[T]

// ParserPluginTemplate is the trait with the main hooks for extending the parser.
type ParserPluginTemplate interface {
	Is_ParserPluginTemplate()
	// NewDeclAtEnd: the high level declarations which provide a hook for any type of independent declarations like new function or new predicates etc.
	// The high level declarations at the End Position are conservative extensions to the grammar. Extending the top level declaration using this parser
	// will not cause any effects in the pre existing parser and any other viper codes.
	NewDeclAtEnd() Extension[func(*PAnnotationsPosition) PMember]
	// NewDeclAtStart: the high level declarations that are checked at the start of the parser. These have the highest priority over
	// all the other top level declarations. A programmer can extend using this hook if any particular construct
	// if that particular top level construct is either particularly different from the top-level constructs in viper
	// or the programmer needs this particular rules to be executed with priority.
	NewDeclAtStart() Extension[func(*PAnnotationsPosition) PMember]
	// NewStmtAtEnd is the newStmt parser which is essentially an extension of the stmt rules in the new parser.
	// The statements at the End Position are conservative extensions to the grammar. Extending the statements using this parser
	// will not cause any effects in the pre existing parser and any other viper codes.
	NewStmtAtEnd() Extension[PStmt]
	// NewStmtAtStart provides an extension to statements that can be used to force the parser to parse certain rules with high priority.
	NewStmtAtStart() Extension[PStmt]
	// NewExpAtEnd: the newExp rule provides an extension to the expression parsers.
	// The expressions at the End Position are conservative extensions to the grammar. Extending the expressions using this parser
	// will not cause any effects in the pre existing parser and any other viper codes.
	NewExpAtEnd() Extension[PExp]
	// NewExpAtStart provides an extension to expressions that can be used to force the parser to parse certain rules with high priority.
	NewExpAtStart() Extension[PExp]
	// PreSpecification is the specification rule extending the precondition expressions.
	PreSpecification() Extension[*PSpecification]
	// PostSpecification is the specification rule extending the postcondition expressions.
	PostSpecification() Extension[*PSpecification]
	// InvSpecification is the specification rule extending the loop invariant specification expressions.
	InvSpecification() Extension[*PSpecification]
	// ExtendedKeywords extends the keywords; new strings added to the set will be considered as keywords.
	ExtendedKeywords() rt.Set[PKeyword]
}

// ParserPluginTemplateBase holds the default hooks of the trait ParserPluginTemplate.
type ParserPluginTemplateBase struct{}

func (*ParserPluginTemplateBase) Is_ParserPluginTemplate() {}

// NewDeclAtEnd is the default hook: ParserPluginTemplate.defaultExtension.
func (*ParserPluginTemplateBase) NewDeclAtEnd() Extension[func(*PAnnotationsPosition) PMember] {
	return ParserPluginTemplateObj.DefaultExtension()
}

// NewDeclAtStart is the default hook: ParserPluginTemplate.defaultExtension.
func (*ParserPluginTemplateBase) NewDeclAtStart() Extension[func(*PAnnotationsPosition) PMember] {
	return ParserPluginTemplateObj.DefaultExtension()
}

// NewStmtAtEnd is the default hook: ParserPluginTemplate.defaultStmtExtension.
func (*ParserPluginTemplateBase) NewStmtAtEnd() Extension[PStmt] {
	return ParserPluginTemplateObj.DefaultStmtExtension()
}

// NewStmtAtStart is the default hook: ParserPluginTemplate.defaultStmtExtension.
func (*ParserPluginTemplateBase) NewStmtAtStart() Extension[PStmt] {
	return ParserPluginTemplateObj.DefaultStmtExtension()
}

// NewExpAtEnd is the default hook: ParserPluginTemplate.defaultExpExtension.
func (*ParserPluginTemplateBase) NewExpAtEnd() Extension[PExp] {
	return ParserPluginTemplateObj.DefaultExpExtension()
}

// NewExpAtStart is the default hook: ParserPluginTemplate.defaultExpExtension.
func (*ParserPluginTemplateBase) NewExpAtStart() Extension[PExp] {
	return ParserPluginTemplateObj.DefaultExpExtension()
}

// PreSpecification is fp => ParserPluginTemplate.defaultExpExtension(fp).map(x => PSpecification(PReserved.implied(PKw.Requires), x)(NoPosition, NoPosition)).
func (*ParserPluginTemplateBase) PreSpecification() Extension[*PSpecification] {
	return fastparse.Map(ParserPluginTemplateObj.DefaultExpExtension(),
		func(x PExp) *PSpecification {
			return NewPSpecification(PReservedObj.Implied(Requires), x, rt.T2[Position, Position](NoPosition, NoPosition))
		})
}

// PostSpecification is fp => ParserPluginTemplate.defaultExpExtension(fp).map(x => PSpecification(PReserved.implied(PKw.Ensures), x)(NoPosition, NoPosition)).
func (*ParserPluginTemplateBase) PostSpecification() Extension[*PSpecification] {
	return fastparse.Map(ParserPluginTemplateObj.DefaultExpExtension(),
		func(x PExp) *PSpecification {
			return NewPSpecification(PReservedObj.Implied(Ensures), x, rt.T2[Position, Position](NoPosition, NoPosition))
		})
}

// InvSpecification is fp => ParserPluginTemplate.defaultExpExtension(fp).map(x => PSpecification(PReserved.implied(PKw.Invariant), x)(NoPosition, NoPosition)).
func (*ParserPluginTemplateBase) InvSpecification() Extension[*PSpecification] {
	return fastparse.Map(ParserPluginTemplateObj.DefaultExpExtension(),
		func(x PExp) *PSpecification {
			return NewPSpecification(PReservedObj.Implied(Invariant), x, rt.T2[Position, Position](NoPosition, NoPosition))
		})
}

// ExtendedKeywords is the default: Set[PKeyword]().
func (*ParserPluginTemplateBase) ExtendedKeywords() rt.Set[PKeyword] {
	return rt.EmptySet[PKeyword]()
}

// PExampleDeclaration is the case class PExampleDeclaration()(pos) extends PExtender.
type PExampleDeclaration struct {
	PNodeBase
}

func NewPExampleDeclaration(pos rt.Tuple2[Position, Position]) *PExampleDeclaration {
	x := &PExampleDeclaration{}
	x.InitPNode(x, pos)
	return x
}

func (*PExampleDeclaration) Is_PExtender() {}
func (x *PExampleDeclaration) Pos() rt.Tuple2[Position, Position] {
	return x.PNodeBase.Pos()
}

// Typecheck is the typechecker for this PAst node.
func (*PExampleDeclaration) Typecheck(t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// Typecheck2 is PExtender.typecheck(t, n, expected).
func (*PExampleDeclaration) Typecheck2(t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateMember is the translator for high level declarations.
func (*PExampleDeclaration) TranslateMember(t *Translator) Member {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateMemberSignature is super.translateMemberSignature(t).
func (x *PExampleDeclaration) TranslateMemberSignature(t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateStmt is PExtender.translateStmt.
func (*PExampleDeclaration) TranslateStmt(t *Translator) Stmt {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateExp is PExtender.translateExp.
func (*PExampleDeclaration) TranslateExp(t *Translator) Exp {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateType is PExtender.translateType.
func (*PExampleDeclaration) TranslateType(t *Translator) Type {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

func (*PExampleDeclaration) ProductPrefix() string  { return "PExampleDeclaration" }
func (*PExampleDeclaration) ProductElements() []any { return nil }
func (*PExampleDeclaration) ConstructFrom(args []any) any {
	return NewPExampleDeclaration(rt.As[rt.Tuple2[Position, Position]](args[0]))
}

// PExampleStmt is the case class PExampleStmt()(pos) extends PExtender with PStmt.
type PExampleStmt struct {
	PNodeBase
}

func NewPExampleStmt(pos rt.Tuple2[Position, Position]) *PExampleStmt {
	x := &PExampleStmt{}
	x.InitPNode(x, pos)
	return x
}

func (*PExampleStmt) Is_PExtender() {}
func (*PExampleStmt) Is_PStmt()     {}
func (x *PExampleStmt) Pos() rt.Tuple2[Position, Position] {
	return x.PNodeBase.Pos()
}

// Typecheck is the overridden typechecker for this PAst node.
func (*PExampleStmt) Typecheck(t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// Typecheck2 is PExtender.typecheck(t, n, expected).
func (*PExampleStmt) Typecheck2(t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateMember is PExtender.translateMember.
func (*PExampleStmt) TranslateMember(t *Translator) Member {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateMemberSignature is PExtender.translateMemberSignature.
func (*PExampleStmt) TranslateMemberSignature(t *Translator) Member {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateStmt is the overridden function to translate this node to a corresponding Ast node: super.translateStmt(t).
func (x *PExampleStmt) TranslateStmt(t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is PExtender.translateExp.
func (*PExampleStmt) TranslateExp(t *Translator) Exp {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateType is PExtender.translateType.
func (*PExampleStmt) TranslateType(t *Translator) Type {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

func (*PExampleStmt) ProductPrefix() string  { return "PExampleStmt" }
func (*PExampleStmt) ProductElements() []any { return nil }
func (*PExampleStmt) ConstructFrom(args []any) any {
	return NewPExampleStmt(rt.As[rt.Tuple2[Position, Position]](args[0]))
}

// PExampleExp is the case class PExampleExp()(pos) extends PExtender with PExp.
type PExampleExp struct {
	PExpBase
}

func NewPExampleExp(pos rt.Tuple2[Position, Position]) *PExampleExp {
	x := &PExampleExp{}
	x.InitPExp(x, pos)
	return x
}

func (*PExampleExp) Is_PExtender()   {}
func (*PExampleExp) Is_PDefineBody() {}
func (x *PExampleExp) Pos() rt.Tuple2[Position, Position] {
	return x.PExpBase.Pos()
}

// TypeSubstitutions must be extended due to semantic analysis rules.
func (*PExampleExp) TypeSubstitutions() []PTypeSubstitution {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PExampleExp) TypeSubsDistinct() []PTypeSubstitution {
	return PExp_TypeSubsDistinct(x)
}

// ForceSubstitution must be extended due to semantic analysis rules.
func (*PExampleExp) ForceSubstitution(ts PTypeSubstitution) {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// Reformat is PExp.reformat.
func (x *PExampleExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}

// ReformatExp is PExp.reformatExp: super.reformat.
func (x *PExampleExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}

// Typecheck is the typecheck funtion for PAst node corresponding to the expression: super.typecheck(t, n).
func (x *PExampleExp) Typecheck(t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return PExtender_Typecheck(x, t, n)
}

// Typecheck2 is PExtender.typecheck(t, n, expected).
func (*PExampleExp) Typecheck2(t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateMember is PExtender.translateMember.
func (*PExampleExp) TranslateMember(t *Translator) Member {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateMemberSignature is PExtender.translateMemberSignature.
func (*PExampleExp) TranslateMemberSignature(t *Translator) Member {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateStmt is PExtender.translateStmt.
func (*PExampleExp) TranslateStmt(t *Translator) Stmt {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// TranslateExp is the translator function to translate the PAst node corresponding to the Ast node: super.translateExp(t).
func (x *PExampleExp) TranslateExp(t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is PExtender.translateType.
func (*PExampleExp) TranslateType(t *Translator) Type {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

func (*PExampleExp) ProductPrefix() string  { return "PExampleExp" }
func (*PExampleExp) ProductElements() []any { return nil }
func (*PExampleExp) ConstructFrom(args []any) any {
	return NewPExampleExp(rt.As[rt.Tuple2[Position, Position]](args[0]))
}

// ExampleDeclaration is the Ast class for the high level declarations: it must inherit ExtensionMember.
type ExampleDeclaration struct {
	MemberBase
}

func NewExampleDeclaration() *ExampleDeclaration {
	x := &ExampleDeclaration{}
	x.InitSelf(x)
	return x
}

func (*ExampleDeclaration) Is_ExtensionMember() {}
func (*ExampleDeclaration) Pos() Position {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleDeclaration) ScopedDecls() []Declaration {
	return nil
}
func (x *ExampleDeclaration) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}
func (*ExampleDeclaration) ExtensionSubnodes() []Node {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleDeclaration) Name() string {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleDeclaration) ErrT() ErrorTrafo {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleDeclaration) Info() Info {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleDeclaration) PrettyPrint() Cont {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// ExampleStmt is the Ast class for the statements: it must inherit ExtensionStmt.
type ExampleStmt struct {
	StmtBase
}

func NewExampleStmt() *ExampleStmt {
	x := &ExampleStmt{}
	x.InitSelf(x)
	return x
}

func (*ExampleStmt) Is_ExtensionStmt() {}
func (*ExampleStmt) Pos() Position     { panic(rt.NewNotImplementedError("an implementation is missing")) }
func (*ExampleStmt) ExtensionSubnodes() []Node {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleStmt) ErrT() ErrorTrafo {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleStmt) Info() Info { panic(rt.NewNotImplementedError("an implementation is missing")) }
func (*ExampleStmt) PrettyPrint() Cont {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// DeclarationsInParentScope are declarations contributed by this statement that should be added to the parent scope.
func (*ExampleStmt) DeclarationsInParentScope() []Declaration {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// ExampleExp is the Ast class for the expressions: it must inherit ExtensionExp.
type ExampleExp struct {
	expBase
}

func NewExampleExp() *ExampleExp {
	x := &ExampleExp{}
	x.InitSelf(x)
	return x
}

func (*ExampleExp) Is_ExtensionExp() {}
func (*ExampleExp) ErrT() ErrorTrafo {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleExp) Info() Info    { panic(rt.NewNotImplementedError("an implementation is missing")) }
func (*ExampleExp) Pos() Position { panic(rt.NewNotImplementedError("an implementation is missing")) }
func (*ExampleExp) Typ() Type     { panic(rt.NewNotImplementedError("an implementation is missing")) }
// ExtensionIsValidTrigger is the inherited trait default `def extensionIsValidTrigger(): Boolean = false`.
func (*ExampleExp) ExtensionIsValidTrigger() bool { return false }

// ExtensionIsForbiddenInTrigger is the inherited trait default `def extensionIsForbiddenInTrigger(): Boolean = true`.
func (*ExampleExp) ExtensionIsForbiddenInTrigger() bool { return true }

func (*ExampleExp) ExtensionIsPure() bool {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*ExampleExp) ExtensionSubnodes() []Node {
	return nil
}
func (*ExampleExp) PrettyPrint() Cont {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// VerifyExtExp: this function is used to verify custom expressions.
// This function's usage has not at all been tested and hence
func (*ExampleExp) VerifyExtExp() VerificationResult {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// ParserPluginTemplateObjT is the companion object ParserPluginTemplate.
type ParserPluginTemplateObjT struct{ _ byte }

// ParserPluginTemplateObj defines the default values of the parser extensions of types PExtender(basic), PStmt(Statements) and PExp(Expressions).
var ParserPluginTemplateObj = &ParserPluginTemplateObjT{}

// Combine is ParserPluginTemplate.combine(left, right) = ctx => P(left(ctx) | right(ctx)).
func (*ParserPluginTemplateObjT) Combine[T any](left Extension[T], right Extension[T]) Extension[T] {
	return fastparse.Alt(left, right)
}

// DefaultExtension is ParserPluginTemplate.defaultExtension = Fail(_).
func (*ParserPluginTemplateObjT) DefaultExtension() Extension[func(*PAnnotationsPosition) PMember] {
	return fastparse.Fail[func(*PAnnotationsPosition) PMember]()
}

// DefaultStmtExtension is ParserPluginTemplate.defaultStmtExtension = Fail(_).
func (*ParserPluginTemplateObjT) DefaultStmtExtension() Extension[PStmt] {
	return fastparse.Fail[PStmt]()
}

// DefaultExpExtension is ParserPluginTemplate.defaultExpExtension = Fail(_).
func (*ParserPluginTemplateObjT) DefaultExpExtension() Extension[PExp] {
	return fastparse.Fail[PExp]()
}

func (*ExampleDeclaration) ProductPrefix() string    { return "ExampleDeclaration" }
func (*ExampleDeclaration) ProductElements() []any   { return nil }
func (*ExampleDeclaration) ConstructFrom(args []any) any { return NewExampleDeclaration() }

func (*ExampleStmt) ProductPrefix() string    { return "ExampleStmt" }
func (*ExampleStmt) ProductElements() []any   { return nil }
func (*ExampleStmt) ConstructFrom(args []any) any { return NewExampleStmt() }

func (*ExampleExp) ProductPrefix() string    { return "ExampleExp" }
func (*ExampleExp) ProductElements() []any   { return nil }
func (*ExampleExp) ConstructFrom(args []any) any { return NewExampleExp() }
