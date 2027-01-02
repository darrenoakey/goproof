// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/adt/AdtPASTExtension.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// PAdtKeywordT is the case object PAdtKeyword extends PKw("adt") with PKeywordLang: keywords used to define ADT's.
type PAdtKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PAdtKeyword = newPAdtKeywordT()

func newPAdtKeywordT() *PAdtKeywordT {
	return &PAdtKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "adt",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PAdtKeywordT) Is_PKeyword()       {}
func (*PAdtKeywordT) Is_PKeywordLang()   {}
func (*PAdtKeywordT) Is_PKw()            {}
func (*PAdtKeywordT) Is_PReservedString() {}
func (*PAdtKeywordT) Is_RReformatPad()   {}
func (*PAdtKeywordT) Is_RRightSpace()    {}
func (*PAdtKeywordT) ProductPrefix() string { return "PAdtKeyword" }
func (*PAdtKeywordT) ProductElements() []any { return nil }

// PDerivesKeywordT is the case object PDerivesKeyword extends PKw("derives") with PKeywordLang.
type PDerivesKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PDerivesKeyword = newPDerivesKeywordT()

func newPDerivesKeywordT() *PDerivesKeywordT {
	return &PDerivesKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "derives",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PDerivesKeywordT) Is_PKeyword()       {}
func (*PDerivesKeywordT) Is_PKeywordLang()   {}
func (*PDerivesKeywordT) Is_PKw()            {}
func (*PDerivesKeywordT) Is_PReservedString() {}
func (*PDerivesKeywordT) Is_RReformatPad()   {}
func (*PDerivesKeywordT) Is_RRightSpace()    {}
func (*PDerivesKeywordT) ProductPrefix() string { return "PDerivesKeyword" }
func (*PDerivesKeywordT) ProductElements() []any { return nil }

// PWithoutKeywordT is the case object PWithoutKeyword extends PKw("without") with PKeywordLang with RLeftSpace.
type PWithoutKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PWithoutKeyword = newPWithoutKeywordT()

func newPWithoutKeywordT() *PWithoutKeywordT {
	return &PWithoutKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "without",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PWithoutKeywordT) Is_PKeyword()       {}
func (*PWithoutKeywordT) Is_PKeywordLang()   {}
func (*PWithoutKeywordT) Is_PKw()            {}
func (*PWithoutKeywordT) Is_PReservedString() {}
func (*PWithoutKeywordT) Is_RReformatPad()   {}
func (*PWithoutKeywordT) Is_RLeftSpace()     {}
func (*PWithoutKeywordT) Is_RRightSpace()    {}
func (*PWithoutKeywordT) ProductPrefix() string { return "PWithoutKeyword" }
func (*PWithoutKeywordT) ProductElements() []any { return nil }

// PAdt is the case class PAdt(annotations: Seq[PAnnotation], adt: PReserved[PAdtKeyword.type], idndef: PIdnDef, typVars: Option[PDelimited.Comma[PSym.Bracket, PTypeVarDecl]], c: PAdtSeq[PAdtConstructor], derive: Option[PAdtDeriving]) extends PExtender with PSingleMember with PGlobalDeclaration.
type PAdt struct {
	PNodeBase
	PScopeMixin
	annotations []*PAnnotation
	adt         *PReserved
	idndef      *PIdnDef
	typVars     rt.Option[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]]
	c           *PAdtSeq[*PAdtConstructor]
	derive      rt.Option[*PAdtDeriving]
}

func NewPAdt(annotations []*PAnnotation, adt *PReserved, idndef *PIdnDef, typVars rt.Option[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]], c *PAdtSeq[*PAdtConstructor], derive rt.Option[*PAdtDeriving], pos rt.Tuple2[Position, Position]) *PAdt {
	x := &PAdt{annotations: annotations, adt: adt, idndef: idndef, typVars: typVars, c: c, derive: derive}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PAdt) Is_PExtender()         {}
func (*PAdt) Is_PSingleMember()     {}
func (*PAdt) Is_PGlobalDeclaration() {}
func (*PAdt) Is_PDeclaration()      {}
func (*PAdt) Is_PMember()           {}
func (*PAdt) Is_PScope()            {}
func (*PAdt) Is_PAnnotated()        {}
func (*PAdt) Is_PBackwardDeclaration() {}
func (*PAdt) Is_PDeclarationInner() {}
func (*PAdt) Is_PEntity()           {}
func (*PAdt) Is_PGlobalUniqueDeclaration() {}
func (*PAdt) Is_PUniqueDeclaration() {}
func (*PAdt) Is_REndLineBreak()     {}
func (*PAdt) EndLinebreak() bool    { return REndLineBreak_EndLinebreak() }
func (*PAdt) ProductPrefix() string { return "PAdt" }
func (x *PAdt) ProductElements() []any {
	return []any{x.annotations, x.adt, x.idndef, x.typVars, x.c, x.derive}
}
func (x *PAdt) ConstructFrom(args []any) any {
	return NewPAdt(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PReserved](args[1]), rt.As[*PIdnDef](args[2]), rt.CastOption[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]](args[3]), rt.As[*PAdtSeq[*PAdtConstructor]](args[4]), rt.CastOption[*PAdtDeriving](args[5]), rt.As[rt.Tuple2[Position, Position]](args[6]))
}
func (x *PAdt) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PAdt) Annotations() []*PAnnotation { return x.annotations }
func (x *PAdt) Adt() *PReserved             { return x.adt }
func (x *PAdt) Idndef() *PIdnDef             { return x.idndef }
func (x *PAdt) TypVars() rt.Option[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]] { return x.typVars }
func (x *PAdt) C() *PAdtSeq[*PAdtConstructor] { return x.c }
func (x *PAdt) Derive() rt.Option[*PAdtDeriving] { return x.derive }
func (x *PAdt) Declares() []PGlobalDeclaration { return PSingleMember_Declares(x) }

// TypVarsSeq is def typVarsSeq: Seq[PTypeVarDecl] = typVars.map(_.inner.toSeq).getOrElse(Nil).
func (x *PAdt) TypVarsSeq() []*PTypeVarDecl {
	if x.typVars.IsDefined() {
		return x.typVars.Get().Inner().ToSeq()
	}
	return nil
}

// Constructors is def constructors: Seq[PAdtConstructor] = c.inner.
func (x *PAdt) Constructors() []*PAdtConstructor { return x.c.Inner() }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PAdt) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	t.CheckMember(x, func() {
		for _, c := range x.Constructors() {
			c.Typecheck(t, n)
		}
		if x.derive.IsDefined() {
			x.derive.Get().Typecheck(t, n)
		}
	})
	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PAdt) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is override def translateMemberSignature(t: Translator): Adt.
func (x *PAdt) TranslateMemberSignature(
	t *Translator) Member {
	derivingInfo := rt.MapFromSeq(rt.FlatMap(x.derive.ToSeq(), func(d *PAdtDeriving) []rt.Tuple2[string, rt.Tuple2[rt.Option[Type], rt.Set[string]]] {
		return rt.Map1(d.DerivingInfos().Inner(), func(a *PAdtDerivingInfo) rt.Tuple2[string, rt.Tuple2[rt.Option[Type], rt.Set[string]]] {
			without := rt.SetOf[*PAdtWithout]()
			if a.Without().IsDefined() {
				without = without.Plus(a.Without().Get())
			}
			var param rt.Option[Type]
			if a.Param().IsDefined() {
				param = rt.Some(t.Ttyp(a.Param().Get().Inner()))
			}
			names := rt.SetOf[string]()
			for _, w := range without.ToSeq() {
				for _, b := range w.BlockList().ToSeq() {
					names = names.Plus(b.Name())
				}
			}
			return rt.T2[string, rt.Tuple2[rt.Option[Type], rt.Set[string]]](a.Idndef().Name(), rt.T2[rt.Option[Type], rt.Set[string]](param, names))
		})
	}))
	return NewAdt(
		x.idndef.Name(),
		nil,
		rt.Map1(x.TypVarsSeq(), func(tv *PTypeVarDecl) *TypeVar { return NewTypeVar(tv.Idndef().Name()) }),
		derivingInfo,
		t.LiftPos(x), TranslatorObj.ToInfo(x.annotations, x), NoTrafos)
}

// TranslateMember is override def translateMember(t: Translator): Member.
func (x *PAdt) TranslateMember(
	t *Translator) Member {
	// In a first step translate constructor signatures
	for _, c := range x.Constructors() {
		cc := c.TranslateMemberSignature(t)
		t.GetMembers().Put(c.Idndef().Name(), cc)
	}

	a := PAdtObj.FindAdt(x.idndef, t)
	aa := NewAdt(a.Name(), rt.Map1(x.Constructors(), func(c *PAdtConstructor) *AdtConstructor { return c.TranslateMember(t).(*AdtConstructor) }), a.TypVars(), a.DerivingInfo(), a.Pos(), a.Info(), a.ErrT())
	t.GetMembers().Put(a.Name(), aa)
	return aa
}

// TranslateStmt is the default translateStmt.
func (x *PAdt) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is the default translateExp.
func (x *PAdt) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is the default translateType.
func (x *PAdt) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// GetAdtType is def getAdtType: PAdtType: a helper method that creates an AdtType from the ADT's signature.
// It returns an AdtType that corresponds to the ADTs signature.
func (x *PAdt) GetAdtType() *PAdtType {
	noPos := rt.T2[Position, Position](NoPosition, NoPosition)
	adtType := NewPAdtType(NewPIdnRef[*PAdt](x.idndef.Name(), noPos), rt.None[*PGrouped[*PDelimited[PType, *PReserved]]](), noPos)
	if tv, ok := x.typVars.Unpack(); ok {
		types := rt.Map1(tv.Inner().ToSeq(), func(t *PTypeVarDecl) PType {
			typeVar := NewPDomainType(NewPIdnRef[PTypeDeclaration](t.Idndef().Name(), noPos), rt.None[*PGrouped[*PDelimited[PType, *PReserved]]](), noPos)
			typeVar.SetKind(TypeVarObj)
			return typeVar
		})
		adtType = NewPAdtType(NewPIdnRef[*PAdt](x.idndef.Name(), noPos), rt.Some(tv.Update(tv.Inner().Update(types))), noPos)
	}
	adtType.Adt().NewDecl(x)
	adtType.SetKind(AdtObj)
	return adtType
}

// PAdtObjT is the object PAdt.
type PAdtObjT struct{ _ byte }

// PAdtObj is the singleton object PAdt.
var PAdtObj = &PAdtObjT{}

// FindAdt is def findAdt(id: PIdentifier, t: Translator): Adt: helper that can be called if one knows which 'id' refers to an ADT.
// id is the identifier of the ADT, t the translator unit; the result is the corresponding ADT object.
func (*PAdtObjT) FindAdt(id PIdentifier, t *Translator) *Adt {
	return rt.As[*Adt](t.GetMembers().Apply(id.Name()))
}

// PAdtChild is the trait PAdtChild extends PNode.
type PAdtChild interface {
	PNode
	Is_PAdtChild()
	Adt() *PAdt
}

// PAdtChildBase holds the shared members of the trait PAdtChild.
type PAdtChildBase struct {
	PNodeBase
}

func (*PAdtChildBase) Is_PAdtChild() {}

// Adt is def adt: PAdt = getAncestor[PAdt].get.
func (b *PAdtChildBase) Adt() *PAdt {
	return PNode_GetAncestor[*PAdt](b.Self().(PNode)).Get()
}

// PAdtSeq is the case class PAdtSeq[T <: PNode](seq: PDelimited.Block[T]) extends PExtender with RLeftSpace.
type PAdtSeq[T PNode] struct {
	PNodeBase
	seq *PGrouped[*PDelimited[T, *ND[rt.Option[*PReserved]]]]
}

func NewPAdtSeq[T PNode](seq *PGrouped[*PDelimited[T, *ND[rt.Option[*PReserved]]]], pos rt.Tuple2[Position, Position]) *PAdtSeq[T] {
	x := &PAdtSeq[T]{seq: seq}
	x.InitPNode(x, pos)
	return x
}
func (*PAdtSeq[T]) Is_PExtender()   {}
func (*PAdtSeq[T]) Is_RLeftSpace()  {}
func (*PAdtSeq[T]) Is_RReformatPad() {}

// LeftPad is RLeftSpace.leftPad = Some(RSpace()).
func (*PAdtSeq[T]) LeftPad() rt.Option[RNode] { return RLeftSpace_LeftPad() }
func (*PAdtSeq[T]) RightPad() rt.Option[RNode] { return rt.None[RNode]() }
func (*PAdtSeq[T]) RightNest() bool { return false }
func (*PAdtSeq[T]) RightGroup() bool { return false }
func (x *PAdtSeq[T]) ProductPrefix() string { return "PAdtSeq" }
func (x *PAdtSeq[T]) ProductElements() []any { return []any{x.seq} }
func (*PAdtSeq[T]) ConstructFrom(args []any) any {
	return NewPAdtSeq(rt.As[*PGrouped[*PDelimited[T, *ND[rt.Option[*PReserved]]]]](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PAdtSeq[T]) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PAdtSeq[T]) Seq() *PGrouped[*PDelimited[T, *ND[rt.Option[*PReserved]]]] { return x.seq }

// Inner is def inner: Seq[T] = seq.inner.toSeq.
func (x *PAdtSeq[T]) Inner() []T { return x.seq.Inner().ToSeq() }

// Map is def map[U <: PNode](f: T => U): PAdtSeq[U] = PAdtSeq(seq.update(inner.map(f)))(pos).
func PAdtSeq_Map[T, U PNode](x *PAdtSeq[T], f func(T) U) *PAdtSeq[U] {
	return NewPAdtSeq(x.seq.Update(x.seq.Inner().Update(rt.Map1(x.Inner(), f))), x.Pos())
}

// Typecheck is the default typecheck.
func (x *PAdtSeq[T]) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return PExtender_Typecheck(x, t, n)
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PAdtSeq[T]) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PAdtSeq[T]) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PAdtSeq[T]) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PAdtSeq[T]) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is the default translateExp.
func (x *PAdtSeq[T]) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is the default translateType.
func (x *PAdtSeq[T]) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// PAdtFieldDecl is the case class PAdtFieldDecl(idndef: PIdnDef, c: PSym.Colon, typ: PType) extends PAnyFormalArgDecl with PTypedDeclaration with PGlobalDeclaration with PMemberUniqueDeclaration with PAdtChild: any argument to a method, function or predicate.
type PAdtFieldDecl struct {
	PAdtChildBase
	idndef *PIdnDef
	c      *PReserved
	typ    PType
}

func NewPAdtFieldDecl(idndef *PIdnDef, c *PReserved, typ PType, pos rt.Tuple2[Position, Position]) *PAdtFieldDecl {
	x := &PAdtFieldDecl{idndef: idndef, c: c, typ: typ}
	x.InitPNode(x, pos)
	return x
}
func (*PAdtFieldDecl) Is_PAnyFormalArgDecl()       {}
func (*PAdtFieldDecl) Is_PTypedDeclaration()       {}
func (*PAdtFieldDecl) Is_PGlobalDeclaration()      {}
func (*PAdtFieldDecl) Is_PMemberUniqueDeclaration() {}
func (*PAdtFieldDecl) Is_PAnnotated()        {}
func (*PAdtFieldDecl) Is_PUnnamedTypedDeclaration() {}
func (*PAdtFieldDecl) Is_PUniqueDeclaration() {}
func (*PAdtFieldDecl) Is_PBackwardDeclaration() {}
func (*PAdtFieldDecl) Is_PDeclarationInner() {}
func (*PAdtFieldDecl) Is_PEntity()           {}
func (*PAdtFieldDecl) Is_PDeclaration()            {}
func (*PAdtFieldDecl) ProductPrefix() string { return "PAdtFieldDecl" }
func (x *PAdtFieldDecl) ProductElements() []any { return []any{x.idndef, x.c, x.typ} }
func (x *PAdtFieldDecl) ConstructFrom(args []any) any {
	return NewPAdtFieldDecl(rt.As[*PIdnDef](args[0]), rt.As[*PReserved](args[1]), rt.As[PType](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PAdtFieldDecl) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PAdtFieldDecl) Idndef() *PIdnDef { return x.idndef }
func (x *PAdtFieldDecl) C() *PReserved    { return x.c }
func (x *PAdtFieldDecl) Typ() PType       { return x.typ }

// Constructor is def constructor: PAdtConstructor = getAncestor[PAdtConstructor].get.
func (x *PAdtFieldDecl) Constructor() *PAdtConstructor {
	return PNode_GetAncestor[*PAdtConstructor](x).Get()
}

// Annotations is def annotations: Seq[PAnnotation] = Nil.
func (x *PAdtFieldDecl) Annotations() []*PAnnotation { return nil }

// PAdtFieldDeclObjT is the object PAdtFieldDecl.
type PAdtFieldDeclObjT struct{ _ byte }

// PAdtFieldDeclObj is the singleton object PAdtFieldDecl.
var PAdtFieldDeclObj = &PAdtFieldDeclObjT{}

// Apply is def apply(d: PIdnTypeBinding): PAdtFieldDecl = PAdtFieldDecl(d.idndef, d.c, d.typ)(d.pos).
func (*PAdtFieldDeclObjT) Apply(d *PIdnTypeBinding) *PAdtFieldDecl {
	return NewPAdtFieldDecl(d.Idndef(), d.C(), d.Typ(), d.Pos())
}

// PAdtConstructor is the case class PAdtConstructor(annotations: Seq[PAnnotation], idndef: PIdnDef, args: PDelimited.Comma[PSym.Paren, PAdtFieldDecl]) extends PExtender with PNoSpecsFunction with PGlobalUniqueDeclaration with PAdtChild.
type PAdtConstructor struct {
	PAdtChildBase
	PScopeMixin
	annotations []*PAnnotation
	idndef      *PIdnDef
	args        *PGrouped[*PDelimited[*PAdtFieldDecl, *PReserved]]
}

func NewPAdtConstructor(annotations []*PAnnotation, idndef *PIdnDef, args *PGrouped[*PDelimited[*PAdtFieldDecl, *PReserved]], pos rt.Tuple2[Position, Position]) *PAdtConstructor {
	x := &PAdtConstructor{annotations: annotations, idndef: idndef, args: args}
	x.InitPNode(x, pos)
	x.InitPScope()
	return x
}
func (*PAdtConstructor) Is_PExtender()              {}
func (*PAdtConstructor) Is_PNoSpecsFunction()       {}
func (*PAdtConstructor) Is_PGlobalUniqueDeclaration() {}
func (*PAdtConstructor) Is_PUniqueDeclaration() {}
func (*PAdtConstructor) Is_PDeclarationInner() {}
func (*PAdtConstructor) Is_PEntity()           {}
func (*PAdtConstructor) Is_PAnnotated()        {}
func (*PAdtConstructor) Is_PAnyFunction()      {}
func (*PAdtConstructor) Is_PBackwardDeclaration() {}
func (*PAdtConstructor) Is_PGlobalCallable()   {}
func (*PAdtConstructor) Is_PGlobalDeclaration() {}
func (*PAdtConstructor) Is_PScope()            {}
func (*PAdtConstructor) Is_PTypedDeclaration() {}
func (*PAdtConstructor) Is_PUnnamedTypedDeclaration() {}
func (*PAdtConstructor) Is_PCallable()              {}
func (*PAdtConstructor) Is_PDeclaration()           {}
func (*PAdtConstructor) ProductPrefix() string { return "PAdtConstructor" }
func (x *PAdtConstructor) ProductElements() []any { return []any{x.annotations, x.idndef, x.args} }
func (x *PAdtConstructor) ConstructFrom(args []any) any {
	return NewPAdtConstructor(rt.CastSeq[*PAnnotation](args[0]), rt.As[*PIdnDef](args[1]), rt.As[*PGrouped[*PDelimited[*PAdtFieldDecl, *PReserved]]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PAdtConstructor) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PAdtConstructor) Annotations() []*PAnnotation { return x.annotations }
func (x *PAdtConstructor) Idndef() *PIdnDef { return x.idndef }
func (x *PAdtConstructor) Args() *PGrouped[*PDelimited[PAnyFormalArgDecl, *PReserved]] {
	return x.args.Update(x.args.Inner().Update(rt.Up[PAnyFormalArgDecl](x.args.Inner().ToSeq())))
}

// ResultType is override def resultType: PType = adt.getAdtType.
func (x *PAdtConstructor) ResultType() PType { return x.Adt().GetAdtType() }

// Typ is PAnyFunction.typ: PFunctionType = PFunctionType(formalArgs.map(_.typ), resultType).
func (x *PAdtConstructor) Typ() PType { return PAnyFunction_Typ(x) }

// FieldDecls is def fieldDecls: Seq[PAdtFieldDecl] = this.args.inner.toSeq.
func (x *PAdtConstructor) FieldDecls() []*PAdtFieldDecl { return x.args.Inner().ToSeq() }

// FormalArgs is PCallable.formalArgs = args.inner.toSeq.
func (x *PAdtConstructor) FormalArgs() []PAnyFormalArgDecl { return PCallable_FormalArgs(x) }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PAdtConstructor) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	for _, a := range x.FormalArgs() {
		t.Check6(a.Typ())
	}
	// Check if there are name clashes for the corresponding discriminator, if so we raise a type-check error
	discClashes := t.Names().GlobalDefinitions("is" + x.idndef.Name())
	if len(discClashes) > 0 {
		decl := discClashes[0]
		t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(x.idndef, fmt.Sprintf("corresponding adt discriminator identifier `%s` at %s is shadowed at %s", decl.Idndef().Name(), rt.Str(x.idndef.Pos().F1), rt.Str(decl.Idndef().Pos().F1)), true, true)))
	}
	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PAdtConstructor) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is override def translateMemberSignature(t: Translator): AdtConstructor.
func (x *PAdtConstructor) TranslateMemberSignature(
	t *Translator) Member {
	return AdtConstructorObj.Apply(
		PAdtObj.FindAdt(x.Adt().Idndef(), t),
		x.idndef.Name(),
		rt.Map1(x.FormalArgs(), func(a PAnyFormalArgDecl) *LocalVarDecl {
			arg := rt.As[*PAdtFieldDecl](a)
			return NewLocalVarDecl(arg.Idndef().Name(), t.Ttyp(arg.Typ()), t.LiftPos(arg.Idndef()), NoInfo, NoTrafos)
		}),
		t.LiftPos(x), TranslatorObj.ToInfo(x.annotations, x), NoTrafos)
}

// TranslateMember is override def translateMember(t: Translator): AdtConstructor.
func (x *PAdtConstructor) TranslateMember(
	t *Translator) Member {
	return PAdtConstructorObj.FindAdtConstructor(x.idndef, t)
}

// TranslateStmt is the default translateStmt.
func (x *PAdtConstructor) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is the default translateExp.
func (x *PAdtConstructor) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is the default translateType.
func (x *PAdtConstructor) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// Keyword is override def keyword = adt.adt.
func (x *PAdtConstructor) Keyword() *PReserved { return x.Adt().Adt() }

// C is override def c = PReserved.implied(PSym.Colon).
func (x *PAdtConstructor) C() *PReserved {
	return PReservedObj.Implied(Colon)
}

// Pres is PNoSpecsFunction.pres = PSpecs.empty.
func (x *PAdtConstructor) Pres() *PSpecs { return PNoSpecsFunction_Pres(x) }

// Posts is PNoSpecsFunction.posts = PSpecs.empty.
func (x *PAdtConstructor) Posts() *PSpecs { return PNoSpecsFunction_Posts(x) }

// ReturnNodes is PAnyFunction.returnNodes.
func (x *PAdtConstructor) ReturnNodes() []PNode { return PAnyFunction_ReturnNodes(x) }

// Body is override def body = None.
func (x *PAdtConstructor) Body() rt.Option[PNode] { return rt.None[PNode]() }

// PAdtConstructorObjT is the object PAdtConstructor.
type PAdtConstructorObjT struct{ _ byte }

// PAdtConstructorObj is the singleton object PAdtConstructor.
var PAdtConstructorObj = &PAdtConstructorObjT{}

// FindAdtConstructor is def findAdtConstructor(id: PIdentifier, t: Translator): AdtConstructor: helper that can be called if one
// knows which 'id' refers to an ADTConstructor. id is the identifier of the ADT constructor, t the translator unit; the result is
// the corresponding ADTConstructor object.
func (*PAdtConstructorObjT) FindAdtConstructor(id PIdentifier, t *Translator) *AdtConstructor {
	return rt.As[*AdtConstructor](t.GetMembers().Apply(id.Name()))
}

// PAdtDeriving is the case class PAdtDeriving(k: PReserved[PDerivesKeyword.type], derivingInfos: PAdtSeq[PAdtDerivingInfo]) extends PExtender with PAdtChild.
type PAdtDeriving struct {
	PAdtChildBase
	k             *PReserved
	derivingInfos *PAdtSeq[*PAdtDerivingInfo]
}

func NewPAdtDeriving(k *PReserved, derivingInfos *PAdtSeq[*PAdtDerivingInfo], pos rt.Tuple2[Position, Position]) *PAdtDeriving {
	x := &PAdtDeriving{k: k, derivingInfos: derivingInfos}
	x.InitPNode(x, pos)
	return x
}
func (*PAdtDeriving) Is_PExtender() {}
func (*PAdtDeriving) ProductPrefix() string { return "PAdtDeriving" }
func (x *PAdtDeriving) ProductElements() []any { return []any{x.k, x.derivingInfos} }
func (x *PAdtDeriving) ConstructFrom(args []any) any {
	return NewPAdtDeriving(rt.As[*PReserved](args[0]), rt.As[*PAdtSeq[*PAdtDerivingInfo]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PAdtDeriving) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PAdtDeriving) K() *PReserved { return x.k }
func (x *PAdtDeriving) DerivingInfos() *PAdtSeq[*PAdtDerivingInfo] { return x.derivingInfos }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PAdtDeriving) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	for _, di := range x.derivingInfos.Inner() {
		di.Typecheck(t, n)
	}

	// Check duplicate deriving infos
	groups := rt.GroupBy(x.derivingInfos.Inner(), func(di *PAdtDerivingInfo) string { return di.Idndef().Name() })
	for _, ys := range groups.Values() {
		if len(ys) > 1 {
			di := ys[0]
			t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(di.Idndef(), fmt.Sprintf("duplicate derivation of function `%s`", di.Idndef().Name()), true, true)))
		}
	}

	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PAdtDeriving) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PAdtDeriving) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PAdtDeriving) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PAdtDeriving) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is the default translateExp.
func (x *PAdtDeriving) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is the default translateType.
func (x *PAdtDeriving) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// PAdtWithout is the case class PAdtWithout(k: PReserved[PWithoutKeyword.type], blockList: PDelimited[PIdnRef[PAdtFieldDecl], PSym.Comma]) extends PExtender with PAdtChild.
type PAdtWithout struct {
	PAdtChildBase
	k         *PReserved
	blockList *PDelimited[*PIdnRef, *PReserved]
}

func NewPAdtWithout(k *PReserved, blockList *PDelimited[*PIdnRef, *PReserved], pos rt.Tuple2[Position, Position]) *PAdtWithout {
	x := &PAdtWithout{k: k, blockList: blockList}
	x.InitPNode(x, pos)
	return x
}
func (*PAdtWithout) Is_PExtender() {}
func (*PAdtWithout) ProductPrefix() string { return "PAdtWithout" }
func (x *PAdtWithout) ProductElements() []any { return []any{x.k, x.blockList} }
func (x *PAdtWithout) ConstructFrom(args []any) any {
	return NewPAdtWithout(rt.As[*PReserved](args[0]), rt.As[*PDelimited[*PIdnRef, *PReserved]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PAdtWithout) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PAdtWithout) K() *PReserved { return x.k }
func (x *PAdtWithout) BlockList() *PDelimited[*PIdnRef, *PReserved] { return x.blockList }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PAdtWithout) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	for _, idnref := range x.blockList.ToSeq() {
		if idnref.FilterDecls(func(d PDeclarationInner) bool {
			return rt.As[*PAdtFieldDecl](d).Constructor().Adt().ScopeId() == x.Adt().ScopeId()
		}) {
			t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(idnref, fmt.Sprintf("undeclared adt field `%s`, expected field in containing adt", idnref.Name()), true, true)))
		} else if idnref.Decl().IsEmpty() {
			t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(idnref, fmt.Sprintf("ambiguous adt field `%s`", idnref.Name()), true, true)))
		}
	}
	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PAdtWithout) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PAdtWithout) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PAdtWithout) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PAdtWithout) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is the default translateExp.
func (x *PAdtWithout) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is the default translateType.
func (x *PAdtWithout) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// PAdtDerivingInfo is the case class PAdtDerivingInfo(idndef: PIdnDef, param: Option[PGrouped[PSym.Bracket, PType]], without: Option[PAdtWithout]) extends PExtender.
type PAdtDerivingInfo struct {
	PNodeBase
	idndef  *PIdnDef
	param   rt.Option[*PGrouped[PType]]
	without rt.Option[*PAdtWithout]
}

func NewPAdtDerivingInfo(idndef *PIdnDef, param rt.Option[*PGrouped[PType]], without rt.Option[*PAdtWithout], pos rt.Tuple2[Position, Position]) *PAdtDerivingInfo {
	x := &PAdtDerivingInfo{idndef: idndef, param: param, without: without}
	x.InitPNode(x, pos)
	return x
}
func (*PAdtDerivingInfo) Is_PExtender() {}
func (*PAdtDerivingInfo) ProductPrefix() string { return "PAdtDerivingInfo" }
func (x *PAdtDerivingInfo) ProductElements() []any { return []any{x.idndef, x.param, x.without} }
func (x *PAdtDerivingInfo) ConstructFrom(args []any) any {
	return NewPAdtDerivingInfo(rt.As[*PIdnDef](args[0]), rt.CastOption[*PGrouped[PType]](args[1]), rt.CastOption[*PAdtWithout](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PAdtDerivingInfo) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PAdtDerivingInfo) Idndef() *PIdnDef { return x.idndef }
func (x *PAdtDerivingInfo) Param() rt.Option[*PGrouped[PType]] { return x.param }
func (x *PAdtDerivingInfo) Without() rt.Option[*PAdtWithout] { return x.without }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PAdtDerivingInfo) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	if x.param.IsDefined() {
		t.Check6(x.param.Get().Inner())
	}
	if x.without.IsDefined() {
		x.without.Get().Typecheck(t, n)
	}
	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PAdtDerivingInfo) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PAdtDerivingInfo) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PAdtDerivingInfo) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PAdtDerivingInfo) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is the default translateExp.
func (x *PAdtDerivingInfo) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is the default translateType.
func (x *PAdtDerivingInfo) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// PAdtTypeKinds_Kind is the trait Kind of object PAdtTypeKinds.
type PAdtTypeKinds_Kind interface {
	Is_PAdtTypeKinds_Kind()
}

// PAdtTypeKinds is the object PAdtTypeKinds.
type PAdtTypeKindsT struct{ _ byte }

var PAdtTypeKinds = &PAdtTypeKindsT{}

// UnresolvedObjT is the case object Unresolved extends Kind.
type UnresolvedObjT struct{ _ byte }

func (*UnresolvedObjT) Is_PAdtTypeKinds_Kind() {}
func (*UnresolvedObjT) ProductPrefix() string  { return "Unresolved" }
func (*UnresolvedObjT) ProductElements() []any { return nil }

// UnresolvedObj is case object Unresolved extends Kind.
var UnresolvedObj PAdtTypeKinds_Kind = &UnresolvedObjT{}

// AdtObjT is the case object Adt extends Kind.
type AdtObjT struct{ _ byte }

func (*AdtObjT) Is_PAdtTypeKinds_Kind() {}
func (*AdtObjT) ProductPrefix() string  { return "Adt" }
func (*AdtObjT) ProductElements() []any { return nil }

// AdtObj is case object Adt extends Kind.
var AdtObj PAdtTypeKinds_Kind = &AdtObjT{}

// UndeclaredObjT is the case object Undeclared extends Kind.
type UndeclaredObjT struct{ _ byte }

func (*UndeclaredObjT) Is_PAdtTypeKinds_Kind() {}
func (*UndeclaredObjT) ProductPrefix() string  { return "Undeclared" }
func (*UndeclaredObjT) ProductElements() []any { return nil }

// UndeclaredObj is case object Undeclared extends Kind.
var UndeclaredObj PAdtTypeKinds_Kind = &UndeclaredObjT{}

// PAdtType is the case class PAdtType(adt: PIdnRef[PAdt], args: Option[PDelimited.Comma[PSym.Bracket, PType]]) extends PExtender with PGenericType with HasExtraVars.
type PAdtType struct {
	PNodeBase
	adt  *PIdnRef
	args rt.Option[*PGrouped[*PDelimited[PType, *PReserved]]]
	kind PAdtTypeKinds_Kind
}

func NewPAdtType(adt *PIdnRef, args rt.Option[*PGrouped[*PDelimited[PType, *PReserved]]], pos rt.Tuple2[Position, Position]) *PAdtType {
	x := &PAdtType{adt: adt, args: args, kind: UnresolvedObj}
	x.InitPNode(x, pos)
	return x
}
func (*PAdtType) Is_PExtender()     {}
func (*PAdtType) Is_PGenericType()  {}
func (*PAdtType) Is_HasExtraVars()  {}
func (*PAdtType) Is_PType()         {}
func (*PAdtType) ProductPrefix() string { return "PAdtType" }
func (x *PAdtType) ProductElements() []any { return []any{x.adt, x.args} }
func (x *PAdtType) ConstructFrom(args []any) any {
	return NewPAdtType(rt.As[*PIdnRef](args[0]), rt.CastOption[*PGrouped[*PDelimited[PType, *PReserved]]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PAdtType) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PAdtType) Adt() *PIdnRef { return x.adt }
func (x *PAdtType) Args() rt.Option[*PGrouped[*PDelimited[PType, *PReserved]]] { return x.args }
func (x *PAdtType) Kind() PAdtTypeKinds_Kind { return x.kind }
func (x *PAdtType) SetKind(v PAdtTypeKinds_Kind) { x.kind = v }

// TypeArgs is def typeArgs = args.map(_.inner.toSeq).getOrElse(Nil).
func (x *PAdtType) TypeArgs() []PType {
	if x.args.IsDefined() {
		return x.args.Get().Inner().ToSeq()
	}
	return nil
}

// GenericName is override def genericName: String = adt.name.
func (x *PAdtType) GenericName() string { return x.adt.Name() }

// TypeArguments is override def typeArguments: Seq[PType] = typeArgs.
func (x *PAdtType) TypeArguments() []PType { return x.TypeArgs() }

// IsValidOrUndeclared is override def isValidOrUndeclared: Boolean.
func (x *PAdtType) IsValidOrUndeclared() bool {
	return (x.kind == AdtObj || x.IsUndeclared()) && rt.Forall(x.TypeArgs(), func(a PType) bool { return a.IsValidOrUndeclared() })
}

// IsUndeclared is def isUndeclared: Boolean = kind == PAdtTypeKinds.Undeclared.
func (x *PAdtType) IsUndeclared() bool { return x.kind == UndeclaredObj }

// IsResolved is def isResolved: Boolean = kind != PAdtTypeKinds.Unresolved.
func (x *PAdtType) IsResolved() bool { return x.kind != UnresolvedObj }

// Substitute is override def substitute(ts: PTypeSubstitution): PType.
func (x *PAdtType) Substitute(ts PTypeSubstitution) PType {
	rt.Require(x.kind == AdtObj || x.IsUndeclared(), nil)
	oldArgs := x.TypeArgs()
	newArgs := rt.Map1(oldArgs, func(a PType) PType { return a.Substitute(ts) })
	if rt.Equal(oldArgs, newArgs) {
		return x
	}
	noPos := rt.T2[Position, Position](NoPosition, NoPosition)
	var newArgsOpt rt.Option[*PGrouped[*PDelimited[PType, *PReserved]]]
	if x.args.IsDefined() {
		newArgsOpt = rt.Some(x.args.Get().Update(x.args.Get().Inner().Update(newArgs)))
	}
	newAdtType := NewPAdtType(x.adt, newArgsOpt, noPos)
	newAdtType.kind = AdtObj
	return newAdtType
}

// SubNodes is override def subNodes: Seq[PType] = typeArgs.
func (x *PAdtType) SubNodes() []PType { return x.TypeArgs() }

// IsGround is isGround (all type arguments ground).
func (x *PAdtType) IsGround() bool {
	return PGenericType_IsGround(x)
}

func (x *PAdtType) IsUnknown() bool { return PType_IsUnknown(x) }
func (x *PAdtType) IsPure() bool    { return PType_IsPure(x) }
func (x *PAdtType) Umbrella() rt.Option[PType] { return PType_Umbrella(x) }
func (x *PAdtType) FreeTypeVariables() rt.Set[string] {
	return PType_FreeTypeVariables(x)
}
func (x *PAdtType) ExistsFreeTypeVariable(p func(string) bool) bool {
	return PType_ExistsFreeTypeVariable(x, p)
}
func (x *PAdtType) freeTypeVariableName() rt.Option[string] { return PType_freeTypeVariableName(x) }
func (x *PAdtType) String() string                           { return PType_String(x) }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PAdtType) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	if x.IsResolved() {
		return rt.None[[]string]()
	}
	/* Already resolved, nothing left to do */
	rt.Assert(!x.IsResolved(), func() string { return "Only yet-unresolved adt types should be type-checked and resolved" })

	for _, a := range x.TypeArgs() {
		t.Check6(a)
	}

	x.kind = UndeclaredObj

	if len(x.adt.Decls()) == 0 {
		return rt.Some([]string{fmt.Sprintf("undeclared type `%s`, expected adt", x.adt.Name())})
	} else if x.adt.Decl().IsEmpty() {
		return rt.Some([]string{fmt.Sprintf("ambiguous adt type `%s`", x.adt.Name())})
	}
	x.kind = AdtObj
	decl := rt.As[*PAdt](x.adt.Decl().Get())
	var argsLen rt.Option[int]
	if x.args.IsDefined() {
		argsLen = rt.Some(x.args.Get().Inner().Length())
	}
	var typVarsLen rt.Option[int]
	if decl.TypVars().IsDefined() {
		typVarsLen = rt.Some(decl.TypVars().Get().Inner().Length())
	}
	t.Ensure(rt.Equal(argsLen, typVarsLen), x, "wrong number of type arguments")
	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PAdtType) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PAdtType) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PAdtType) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PAdtType) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is the default translateExp.
func (x *PAdtType) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is override def translateType(t: Translator): Type.
func (x *PAdtType) TranslateType(
	t *Translator) Type {
	if member, ok := t.GetMembers().Lookup(x.adt.Name()); ok {
		adt := rt.As[*Adt](member)
		typVarMapping := rt.MapFromSeq(rt.Zip(adt.TypVars(), rt.Map1(x.TypeArgs(), func(a PType) Type { return t.Ttyp(a) })))
		return AdtTypeObj.Apply(adt, typVarMapping)
	}
	panic(rt.NewRuntimeException("undeclared adt type"))
}

// WithTypeArguments is override def withTypeArguments(s: Seq[PType]): PAdtType.
func (x *PAdtType) WithTypeArguments(s []PType) PGenericType {
	if len(s) == 0 && x.args.IsEmpty() {
		return x
	}
	return NewPAdtType(x.adt, rt.Some(x.args.Get().Update(x.args.Get().Inner().Update(s))), x.Pos())
}

// CopyExtraVars is override def copyExtraVars(from: Any): Unit = this.kind = from.asInstanceOf[PAdtType].kind.
func (x *PAdtType) CopyExtraVars(from any) {
	x.kind = rt.As[*PAdtType](from).Kind()
}

// PAdtOpApp is the sealed trait PAdtOpApp extends PExtender with POpApp: common trait for ADT operator applications.
type PAdtOpApp interface {
	PExtender
	POpApp
	Is_PAdtOpApp()
	AdtTypeRenaming() rt.Option[*PTypeRenaming]
	SetAdtTypeRenaming(v rt.Option[*PTypeRenaming])
	AdtSubstitution() rt.Option[PTypeSubstitution]
	SetAdtSubstitution(v rt.Option[PTypeSubstitution])
	ExtraLocalTypeVariables_() rt.Set[*PDomainType]
	SetExtraLocalTypeVariables_(v rt.Set[*PDomainType])
	SetTypeSubstitutions(v []PTypeSubstitution)
}

// PAdtOpAppBase holds the fields of the trait PAdtOpApp (set during resolving, respectively in the typecheck method).
type PAdtOpAppBase struct {
	POpAppMixin
	adtTypeRenaming          rt.Option[*PTypeRenaming]
	adtSubstitution          rt.Option[PTypeSubstitution]
	extraLocalTypeVariables_ rt.Set[*PDomainType]
}

func (*PAdtOpAppBase) Is_PAdtOpApp() {}
func (*PAdtOpAppBase) Is_PExtender() {}
func (b *PAdtOpAppBase) AdtTypeRenaming() rt.Option[*PTypeRenaming] { return b.adtTypeRenaming }
func (b *PAdtOpAppBase) SetAdtTypeRenaming(v rt.Option[*PTypeRenaming]) { b.adtTypeRenaming = v }
func (b *PAdtOpAppBase) AdtSubstitution() rt.Option[PTypeSubstitution] { return b.adtSubstitution }
func (b *PAdtOpAppBase) SetAdtSubstitution(v rt.Option[PTypeSubstitution]) { b.adtSubstitution = v }
func (b *PAdtOpAppBase) ExtraLocalTypeVariables_() rt.Set[*PDomainType] { return b.extraLocalTypeVariables_ }
func (b *PAdtOpAppBase) SetExtraLocalTypeVariables_(v rt.Set[*PDomainType]) { b.extraLocalTypeVariables_ = v }

// ExtraLocalTypeVariables is override def extraLocalTypeVariables: Set[PDomainType] = _extraLocalTypeVariables.
func (b *PAdtOpAppBase) ExtraLocalTypeVariables() rt.Set[*PDomainType] { return b.extraLocalTypeVariables_ }

// SetTypeSubstitutions replaces the type substitutions (Scala typeSubstitutions.clear() ++= ...).
func (b *PAdtOpAppBase) SetTypeSubstitutions(v []PTypeSubstitution) {
	b.typeSubstitutions_.Clear()
	for _, ts := range v {
		b.typeSubstitutions_.Append(ts)
	}
}

// pAdtOpAppForceSubstitution is override def forceSubstitution(ots: PTypeSubstitution): Unit of the trait PAdtOpApp.
func pAdtOpAppForceSubstitution(self PAdtOpApp, b *PAdtOpAppBase, ots PTypeSubstitution) {
	ts := ots
	if b.adtTypeRenaming.IsDefined() {
		dtr := b.adtTypeRenaming.Get()
		s3 := NewPTypeSubstitution(rt.MapFromSeq(rt.Map1(dtr.Mm().Entries(), func(kv rt.Tuple2[string, string]) rt.Tuple2[string, PType] {
			if pt, ok := ots.Get(kv.F2).Unpack(); ok {
				return rt.T2[string, PType](kv.F1, pt)
			}
			return rt.T2[string, PType](kv.F1, PTypeSubstitutionObj.DefaultType())
		})), false)
		rt.Assert(rt.Equal(s3.M().KeySet(), dtr.Mm().KeySet()), nil)
		rt.Assert(rt.Forall(s3.M().Values(), func(v PType) bool { return v.IsGround() }), nil)
		b.adtSubstitution = rt.Some(s3)
		for _, s := range dtr.Mm().Values() {
			if !ts.Contains2(s) {
				ts = ts.Add2(s, PTypeSubstitutionObj.DefaultType()).RightGet()
			}
		}
	}
	POpApp_ForceSubstitution(self, &b.POpAppMixin, ts)
}

// PAdtOpAppObjT is the object PAdtOpApp.
type PAdtOpAppObjT struct{ _ byte }

// PAdtOpAppObj is the singleton object PAdtOpApp.
var PAdtOpAppObj = &PAdtOpAppObjT{}

// Typecheck is def typecheck(poa: PAdtOpApp)(t: TypeChecker, n: NameAnalyser): Option[Seq[String]]:
// mirrors the functionality in Resolver.scala that handles operation applications, adapted to ADT operator applications.
func (*PAdtOpAppObjT) Typecheck(poa PAdtOpApp,
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	getFreshTypeSubstitution := func(tvs []*PDomainType) *PTypeRenaming {
		return PTypeVar.FreshTypeSubstitutionPTVs(tvs)
	}
	// Checks that a substitution is fully reduced (idempotent)
	refreshWith := func(ts PTypeSubstitution, rts *PTypeRenaming) PTypeSubstitution {
		rt.Require(ts.IsFullyReduced(), nil)
		rt.Require(rts.IsFullyReduced(), nil)
		return PTypeSubstitutionObj.This(PTypeSubstitution_Map(ts, func(kv rt.Tuple2[string, PType]) rt.Tuple2[string, PType] {
			return rt.T2[string, PType](rts.Rename(kv.F1), kv.F2.Substitute(rts))
		}))
	}
	var extraReturnTypeConstraint rt.Option[PType]

	if len(poa.TypeSubstitutions()) == 0 {
		for _, a := range poa.Args() {
			t.Self().CheckInternal(a)
		}
		nestedTypeError := !rt.Forall(poa.Args(), func(a PExp) bool { return a.Typ().IsValidOrUndeclared() })
		switch p := poa.(type) {
		case *PConstructorCall:
			if len(p.idnref.Decls()) == 0 {
				nestedTypeError = true
				t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p.Idnref(), fmt.Sprintf("undefined adt constructor `%s`", p.idnref.Name()), true, true)))
			}
			if p.TypeAnnotated().IsDefined() {
				ta := p.TypeAnnotated().Get().F2
				t.Check6(ta)
				if !ta.IsValidOrUndeclared() {
					nestedTypeError = true
				}
				if !nestedTypeError {
					adtName := rt.As[*PAdtType](ta).Adt().Name()
					if p.idnref.FilterDecls(func(d PDeclarationInner) bool {
						return rt.As[*PAdtConstructor](d).Adt().Idndef().Name() == adtName
					}) {
						nestedTypeError = true
						t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p.Idnref(), fmt.Sprintf("undefined constructor `%s` in adt `%s`", p.idnref.Name(), adtName), true, true)))
					} else if len(p.idnref.Decls()) > 1 {
						nestedTypeError = true
						t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p.Idnref(), fmt.Sprintf("ambiguous adt constructor `%s` in adt `%s`", p.idnref.Name(), adtName), true, true)))
					}
				}
			} else {
				if len(p.idnref.Decls()) > 1 {
					nestedTypeError = true
					t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p.Idnref(), fmt.Sprintf("ambiguous adt constructor `%s`", p.idnref.Name()), true, true)))
				}
			}
			if !nestedTypeError {
				ac := p.Constructor().Get()
				t.Ensure(len(ac.FormalArgs()) == len(p.Args()), p, "wrong number of arguments")
				adt := ac.Adt()
				fdtv := PTypeVar.FreshTypeSubstitution(rt.Distinct(rt.Map1(adt.TypVarsSeq(), func(tv *PTypeVarDecl) string { return tv.Idndef().Name() })), rt.None[string]()) //fresh domain type variables
				p.SetAdtTypeRenaming(rt.Some(fdtv))
				p.SetExtraLocalTypeVariables_(rt.SetFromSeq(rt.Map1(adt.TypVarsSeq(), func(tv *PTypeVarDecl) *PDomainType { return PTypeVar.Apply(tv.Idndef().Name()) })))
				if p.TypeAnnotated().IsDefined() {
					extraReturnTypeConstraint = rt.Some(p.TypeAnnotated().Get().F2)
				}
			}
		case *PDestructorCall:
			switch at := p.Rcv().Typ().(type) {
			case *PAdtType:
				// Otherwise error already reported by `PAdtType.typecheck`
				if !nestedTypeError && at.Adt().Decl().IsDefined() {
					adt := rt.As[*PAdt](at.Adt().Decl().Get())
					name := p.Idnref()
					if name.FilterDecls(func(d PDeclarationInner) bool {
						return rt.As[*PAdtFieldDecl](d).Constructor().Adt().Idndef().Name() == adt.Idndef().Name()
					}) {
						nestedTypeError = true
						t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p, fmt.Sprintf("undefined adt field `%s` when destructing, in adt `%s`", name.Name(), adt.Idndef().Name()), true, true)))
					} else if name.Decl().IsEmpty() {
						nestedTypeError = true
						t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p, fmt.Sprintf("ambiguous adt field `%s` when destructing, in adt `%s`", name.Name(), adt.Idndef().Name()), true, true)))
					} else {
						fdtv := PTypeVar.FreshTypeSubstitution(rt.Distinct(rt.Map1(adt.TypVarsSeq(), func(tv *PTypeVarDecl) string { return tv.Idndef().Name() })), rt.None[string]()) //fresh domain type variables
						p.SetAdtTypeRenaming(rt.Some(fdtv))
						p.SetExtraLocalTypeVariables_(rt.SetFromSeq(rt.Map1(adt.TypVarsSeq(), func(tv *PTypeVarDecl) *PDomainType { return PTypeVar.Apply(tv.Idndef().Name()) })))
					}
				}
			default:
				nestedTypeError = true
				t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p, fmt.Sprintf("found incompatible receiver type `%s` when destructing adt field `%s`, expected an adt", p.Rcv().Typ().Pretty(rt.EmptyPF[PNode, string]()), p.idnref.Name()), true, true)))
			}
		case *PDiscriminatorCall:
			name := p.Idnref()
			if len(name.Decls()) == 0 {
				nestedTypeError = true
				t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p, fmt.Sprintf("undefined adt constructor `%s` when checking `%s%s`", name.Name(), p.Is().Pretty(rt.EmptyPF[PNode, string]()), name.Name()), true, true)))
			} else if name.Decl().IsEmpty() {
				nestedTypeError = true
				t.SetMessages(rt.Concat(t.Messages(), FastMessaging.Message(p, fmt.Sprintf("ambiguous adt constructor `%s` when checking `%s%s`", name.Name(), p.Is().Pretty(rt.EmptyPF[PNode, string]()), name.Name()), true, true)))
			} else if !nestedTypeError {
				ac := rt.As[*PAdtConstructor](name.Decl().Get())
				adt := ac.Adt()
				fdtv := PTypeVar.FreshTypeSubstitution(rt.Distinct(rt.Map1(adt.TypVarsSeq(), func(tv *PTypeVarDecl) string { return tv.Idndef().Name() })), rt.None[string]()) //fresh domain type variables
				p.SetAdtTypeRenaming(rt.Some(fdtv))
				p.SetExtraLocalTypeVariables_(rt.SetFromSeq(rt.Map1(adt.TypVarsSeq(), func(tv *PTypeVarDecl) *PDomainType { return PTypeVar.Apply(tv.Idndef().Name()) })))
			}
		default:
			panic(rt.NewRuntimeException("PAdtOpApp#typecheck: unexpectable type"))
		}

		if !nestedTypeError && len(poa.Signatures()) > 0 && rt.Forall(poa.Args(), func(a PExp) bool { return len(a.TypeSubstitutions()) > 0 }) {
			ltr := getFreshTypeSubstitution(poa.LocalScope().ToSeq()) //local type renaming - fresh versions
			rlts := rt.Map1(poa.Signatures(), func(ts PTypeSubstitution) PTypeSubstitution { return refreshWith(ts, ltr) }) //local substitutions refreshed
			rt.Assert(len(rlts) > 0, nil)
			rrt := rt.As[*PDomainType](POpAppObj.PRes().Substitute(ltr)) // return type (which is a dummy type variable) replaced with fresh type
			flat := rt.Map1(rt.Indices(poa.Args()), func(i int) PType { return POpAppObj.PArg(i).Substitute(ltr) }) //fresh local argument types
			// the tuples below are: (fresh argument type, argument type as used in domain of substitutions, substitutions, the argument itself)
			argData := rt.Map1(rt.Indices(flat), func(i int) rt.Tuple4[PType, PType, []PTypeSubstitution, PExp] {
				return rt.T4[PType, PType, []PTypeSubstitution, PExp](poa.Args()[i].Typ(), flat[i], poa.Args()[i].TypeSubsDistinct(), poa.Args()[i])
			})
			if extraReturnTypeConstraint.IsDefined() {
				argData = append(argData, rt.T4[PType, PType, []PTypeSubstitution, PExp](extraReturnTypeConstraint.Get(), rrt, []PTypeSubstitution{PTypeSubstitutionObj.Id()}, poa.(PExp)))
			}
			unified := t.UnifySequenceWithSubstitutions(rlts, argData)
			var unifiedSeq []PTypeSubstitution
			if unified.IsRight() {
				unifiedSeq = unified.RightGet()
			}
			poa.SetTypeSubstitutions(rt.Concat(poa.TypeSubstitutions(), unifiedSeq))
			ts := poa.TypeSubsDistinct()
			if len(ts) == 0 {
				t.TypeError(poa.(PExp))
			}
			if len(ts) == 1 {
				poa.SetTyp(rrt.Substitute(ts[0]))
			} else {
				poa.SetTyp(rrt)
			}
		} else {
			poa.SetTypeSubstitutions(nil)
			poa.SetTyp(NewPUnknown())
		}
	}
	return rt.None[[]string]()
}

// PConstructorCall is the case class PConstructorCall(idnref: PIdnRef[PAdtConstructor], callArgs: PDelimited.Comma[PSym.Paren, PExp], typeAnnotated: Option[(PSym.Colon, PType)]) extends PAdtOpApp with PCallLike with PLocationAccess.
type PConstructorCall struct {
	PAdtOpAppBase
	PExpBase
	idnref        *PIdnRef
	callArgs      *PGrouped[*PDelimited[PExp, *PReserved]]
	typeAnnotated rt.Option[rt.Tuple2[*PReserved, PType]]
}

func NewPConstructorCall(idnref *PIdnRef, callArgs *PGrouped[*PDelimited[PExp, *PReserved]], typeAnnotated rt.Option[rt.Tuple2[*PReserved, PType]], pos rt.Tuple2[Position, Position]) *PConstructorCall {
	x := &PConstructorCall{idnref: idnref, callArgs: callArgs, typeAnnotated: typeAnnotated}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	return x
}
func (*PConstructorCall) Is_PCallLike()       {}
func (*PConstructorCall) Is_PHeapOpApp()      {}
func (*PConstructorCall) Is_PResourceAccess() {}
func (*PConstructorCall) Is_PLocationAccess() {}

// RequirePure is POpApp.requirePure.
func (x *PConstructorCall) RequirePure() []PExp { return POpApp_RequirePure(x) }

// LocalScope is POpApp.localScope.
func (x *PConstructorCall) LocalScope() rt.Set[*PDomainType] { return POpApp_LocalScope(x) }

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PConstructorCall) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

func (x *PConstructorCall) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PConstructorCall) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (*PConstructorCall) Is_PDefineBody() {}

func (*PConstructorCall) ProductPrefix() string { return "PConstructorCall" }
func (x *PConstructorCall) ProductElements() []any { return []any{x.idnref, x.callArgs, x.typeAnnotated} }
func (x *PConstructorCall) ConstructFrom(args []any) any {
	return NewPConstructorCall(rt.As[*PIdnRef](args[0]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[1]), rt.CastOption[rt.Tuple2[*PReserved, PType]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PConstructorCall) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PConstructorCall) Idnref() PIdnUse { return x.idnref }

// CallableIdnref is the typed idnref of the constructor call.
func (x *PConstructorCall) CallableIdnref() *PIdnRef { return x.idnref }
func (x *PConstructorCall) CallArgs() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.callArgs }

// CallArgsGrouped is the grouped form of callArgs.
func (x *PConstructorCall) CallArgsGrouped() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.callArgs }
func (x *PConstructorCall) TypeAnnotated() rt.Option[rt.Tuple2[*PReserved, PType]] { return x.typeAnnotated }

// Constructor is def constructor: Option[PAdtConstructor] = idnref.decl.filter(_.isInstanceOf[PAdtConstructor]).map(_.asInstanceOf[PAdtConstructor]).
func (x *PConstructorCall) Constructor() rt.Option[*PAdtConstructor] {
	if x.idnref.Decl().IsDefined() {
		if c, ok := x.idnref.Decl().Get().(*PAdtConstructor); ok {
			return rt.Some(c)
		}
	}
	return rt.None[*PAdtConstructor]()
}

// Adt is def adt: Option[PAdt] = constructor.map(_.adt).
func (x *PConstructorCall) Adt() rt.Option[*PAdt] {
	if x.Constructor().IsDefined() {
		return rt.Some(x.Constructor().Get().Adt())
	}
	return rt.None[*PAdt]()
}

// Args is args (from callArgs).
func (x *PConstructorCall) Args() []PExp { return PCallLike_Args(x) }

// Signatures is override def signatures: List[PTypeSubstitution].
func (x *PConstructorCall) Signatures() []PTypeSubstitution {
	if x.Adt().IsDefined() && len(x.Constructor().Get().FormalArgs()) == len(x.Args()) {
		pairs := rt.Map1(rt.Indices(x.Args()), func(i int) rt.Tuple2[string, PType] {
			return rt.T2[string, PType](POpAppObj.PArg(i).Domain().Name(), x.Constructor().Get().FormalArgs()[i].Typ().Substitute(x.AdtTypeRenaming().Get()))
		})
		pairs = append(pairs, rt.T2[string, PType](POpAppObj.PRes().Domain().Name(), x.Adt().Get().GetAdtType().Substitute(x.AdtTypeRenaming().Get())))
		return []PTypeSubstitution{PTypeSubstitutionObj.This(pairs)}
	}
	return nil
}

// ForceSubstitution is override def forceSubstitution(ots: PTypeSubstitution): Unit.
func (x *PConstructorCall) ForceSubstitution(ots PTypeSubstitution) {
	pAdtOpAppForceSubstitution(x, &x.PAdtOpAppBase, ots)
}

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]] = PAdtOpApp.typecheck(this)(t, n).
func (x *PConstructorCall) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return PAdtOpAppObj.Typecheck(x, t, n)
}

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PConstructorCall) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	t.CheckTopTyped(x, rt.Some(expected))
	return rt.None[[]string]()
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PConstructorCall) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PConstructorCall) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PConstructorCall) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is override def translateExp(t: Translator): Exp.
func (x *PConstructorCall) TranslateExp(
	t *Translator) Exp {
	constructor := PAdtConstructorObj.FindAdtConstructor(x.idnref, t)
	actualArgs := rt.Map1(x.Args(), func(a PExp) Exp { return t.Exp(a) })
	if x.AdtSubstitution().IsDefined() {
		ps := x.AdtSubstitution().Get()
		s := rt.MapFromSeq(rt.Map1(ps.M().Entries(), func(kv rt.Tuple2[string, PType]) rt.Tuple2[*TypeVar, Type] {
			return rt.T2[*TypeVar, Type](NewTypeVar(kv.F1), t.Ttyp(kv.F2))
		}))
		adt := rt.As[*Adt](t.GetMembers().Apply(constructor.AdtName()))
		rt.Assert(rt.Equal(rt.SetOf(s.Keys()...), rt.SetOf(adt.TypVars()...)), nil)
		return AdtConstructorAppObj.Apply(constructor, actualArgs, s, t.LiftPos(x), NoInfo, NoTrafos)
	}
	panic(rt.NewRuntimeException("type unification error - should report and not crash"))
}

// TranslateType is the default translateType.
func (x *PConstructorCall) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// PDestructorCall is the case class PDestructorCall(rcv: PExp, dot: PReserved[PDiscDot.type], idnref: PIdnRef[PAdtFieldDecl]) extends PAdtOpApp.
type PDestructorCall struct {
	PAdtOpAppBase
	PExpBase
	rcv    PExp
	dot    *PReserved
	idnref *PIdnRef
}

func NewPDestructorCall(rcv PExp, dot *PReserved, idnref *PIdnRef, pos rt.Tuple2[Position, Position]) *PDestructorCall {
	x := &PDestructorCall{rcv: rcv, dot: dot, idnref: idnref}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	return x
}

// RequirePure is POpApp.requirePure.
func (x *PDestructorCall) RequirePure() []PExp { return POpApp_RequirePure(x) }

// LocalScope is POpApp.localScope.
func (x *PDestructorCall) LocalScope() rt.Set[*PDomainType] { return POpApp_LocalScope(x) }

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PDestructorCall) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

func (x *PDestructorCall) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PDestructorCall) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (*PDestructorCall) Is_PDefineBody() {}

func (*PDestructorCall) ProductPrefix() string { return "PDestructorCall" }
func (x *PDestructorCall) ProductElements() []any { return []any{x.rcv, x.dot, x.idnref} }
func (x *PDestructorCall) ConstructFrom(args []any) any {
	return NewPDestructorCall(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[*PIdnRef](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PDestructorCall) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PDestructorCall) Rcv() PExp     { return x.rcv }
func (x *PDestructorCall) Dot() *PReserved { return x.dot }
func (x *PDestructorCall) Idnref() *PIdnRef { return x.idnref }

// Field is def field: Option[PAdtFieldDecl] = idnref.decl.filter(_.isInstanceOf[PAdtFieldDecl]).map(_.asInstanceOf[PAdtFieldDecl]).
func (x *PDestructorCall) Field() rt.Option[*PAdtFieldDecl] {
	if x.idnref.Decl().IsDefined() {
		if f, ok := x.idnref.Decl().Get().(*PAdtFieldDecl); ok {
			return rt.Some(f)
		}
	}
	return rt.None[*PAdtFieldDecl]()
}

// Adt is def adt: Option[PAdt] = field.map(_.constructor.adt).
func (x *PDestructorCall) Adt() rt.Option[*PAdt] {
	if x.Field().IsDefined() {
		return rt.Some(x.Field().Get().Constructor().Adt())
	}
	return rt.None[*PAdt]()
}

// Signatures is override def signatures: List[PTypeSubstitution].
func (x *PDestructorCall) Signatures() []PTypeSubstitution {
	if x.Adt().IsDefined() && x.AdtTypeRenaming().IsDefined() {
		rt.Assert(len(x.Args()) == 1, func() string { return fmt.Sprintf("PDestructorCall: Expected args to be of length 1 but was of length %d", len(x.Args())) })
		pairs := rt.Map1(rt.Indices(x.Args()), func(i int) rt.Tuple2[string, PType] {
			return rt.T2[string, PType](POpAppObj.PArg(i).Domain().Name(), x.Adt().Get().GetAdtType().Substitute(x.AdtTypeRenaming().Get()))
		})
		pairs = append(pairs, rt.T2[string, PType](POpAppObj.PRes().Domain().Name(), x.Field().Get().Typ().Substitute(x.AdtTypeRenaming().Get())))
		return []PTypeSubstitution{PTypeSubstitutionObj.This(pairs)}
	}
	return nil
}

// Args is override def args: Seq[PExp] = Seq(rcv).
func (x *PDestructorCall) Args() []PExp { return []PExp{x.rcv} }

// ForceSubstitution is override def forceSubstitution(ots: PTypeSubstitution): Unit.
func (x *PDestructorCall) ForceSubstitution(ots PTypeSubstitution) {
	pAdtOpAppForceSubstitution(x, &x.PAdtOpAppBase, ots)
}

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]] = PAdtOpApp.typecheck(this)(t, n).
func (x *PDestructorCall) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return PAdtOpAppObj.Typecheck(x, t, n)
}

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PDestructorCall) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	t.CheckTopTyped(x, rt.Some(expected))
	return rt.None[[]string]()
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PDestructorCall) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PDestructorCall) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PDestructorCall) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is override def translateExp(t: Translator): Exp.
func (x *PDestructorCall) TranslateExp(
	t *Translator) Exp {
	actualRcv := t.Exp(x.rcv)
	if x.AdtSubstitution().IsDefined() {
		ps := x.AdtSubstitution().Get()
		s := rt.MapFromSeq(rt.Map1(ps.M().Entries(), func(kv rt.Tuple2[string, PType]) rt.Tuple2[*TypeVar, Type] {
			return rt.T2[*TypeVar, Type](NewTypeVar(kv.F1), t.Ttyp(kv.F2))
		}))
		adt := rt.As[*Adt](t.GetMembers().Apply(x.Adt().Get().Idndef().Name()))
		rt.Assert(rt.Equal(rt.SetOf(s.Keys()...), rt.SetOf(adt.TypVars()...)), nil)
		return AdtDestructorAppObj.Apply(adt, x.idnref.Name(), actualRcv, s, t.LiftPos(x), NoInfo, NoTrafos)
	}
	panic(rt.NewRuntimeException("type unification error - should report and not crash"))
}

// TranslateType is the default translateType.
func (x *PDestructorCall) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// PIsKeywordT is the case object PIsKeyword extends PKwOp("is").
type PIsKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PIsKeyword = newPIsKeywordT()

func newPIsKeywordT() *PIsKeywordT {
	return &PIsKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "is",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PIsKeywordT) Is_PKwOp()          {}
func (*PIsKeywordT) Is_PKeyword()       {}
func (*PIsKeywordT) Is_POperatorKeyword() {}
func (*PIsKeywordT) Is_POperator()      {}
func (*PIsKeywordT) Is_PReservedString() {}
func (*PIsKeywordT) Is_RReformatPad()   {}
func (*PIsKeywordT) ProductPrefix() string { return "PIsKeyword" }
func (*PIsKeywordT) ProductElements() []any { return nil }

// RightPad is override def rightPad = None.
func (*PIsKeywordT) RightPad() rt.Option[RNode] { return rt.None[RNode]() }

// PDiscDotT is the case object PDiscDot extends PSym(".") with PSymbolOp.
type PDiscDotT struct {
	parser_parse_ast_keyword_tokBase
}

var PDiscDot = newPDiscDotT()

func newPDiscDotT() *PDiscDotT {
	return &PDiscDotT{parser_parse_ast_keyword_tokBase{
		token:       ".",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PDiscDotT) Is_PSym()           {}
func (*PDiscDotT) Is_PSymbol()        {}
func (*PDiscDotT) Is_PSymbolOp()      {}
func (*PDiscDotT) Is_POperator()      {}
func (*PDiscDotT) Is_PReservedString() {}
func (*PDiscDotT) Is_RReformatPad()   {}
func (*PDiscDotT) ProductPrefix() string { return "PDiscDot" }
func (*PDiscDotT) ProductElements() []any { return nil }

// PDiscriminatorCall is the case class PDiscriminatorCall(rcv: PExp, dot: PReserved[PDiscDot.type], is: PReserved[PIsKeyword.type], idnref: PIdnRef[PAdtConstructor]) extends PAdtOpApp.
type PDiscriminatorCall struct {
	PAdtOpAppBase
	PExpBase
	rcv    PExp
	dot    *PReserved
	is     *PReserved
	idnref *PIdnRef
}

func NewPDiscriminatorCall(rcv PExp, dot *PReserved, is *PReserved, idnref *PIdnRef, pos rt.Tuple2[Position, Position]) *PDiscriminatorCall {
	x := &PDiscriminatorCall{rcv: rcv, dot: dot, is: is, idnref: idnref}
	x.InitPExp(x, pos)
	x.InitPOpApp()
	return x
}

// RequirePure is POpApp.requirePure.
func (x *PDiscriminatorCall) RequirePure() []PExp { return POpApp_RequirePure(x) }

// LocalScope is POpApp.localScope.
func (x *PDiscriminatorCall) LocalScope() rt.Set[*PDomainType] { return POpApp_LocalScope(x) }

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PDiscriminatorCall) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

func (x *PDiscriminatorCall) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PDiscriminatorCall) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (*PDiscriminatorCall) Is_PDefineBody() {}

func (*PDiscriminatorCall) ProductPrefix() string { return "PDiscriminatorCall" }
func (x *PDiscriminatorCall) ProductElements() []any { return []any{x.rcv, x.dot, x.is, x.idnref} }
func (x *PDiscriminatorCall) ConstructFrom(args []any) any {
	return NewPDiscriminatorCall(rt.As[PExp](args[0]), rt.As[*PReserved](args[1]), rt.As[*PReserved](args[2]), rt.As[*PIdnRef](args[3]), rt.As[rt.Tuple2[Position, Position]](args[4]))
}
func (x *PDiscriminatorCall) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PDiscriminatorCall) Rcv() PExp     { return x.rcv }
func (x *PDiscriminatorCall) Dot() *PReserved { return x.dot }
func (x *PDiscriminatorCall) Is() *PReserved  { return x.is }
func (x *PDiscriminatorCall) Idnref() *PIdnRef { return x.idnref }

// Constructor is def constructor: Option[PAdtConstructor] = idnref.decl.filter(_.isInstanceOf[PAdtConstructor]).map(_.asInstanceOf[PAdtConstructor]).
func (x *PDiscriminatorCall) Constructor() rt.Option[*PAdtConstructor] {
	if x.idnref.Decl().IsDefined() {
		if c, ok := x.idnref.Decl().Get().(*PAdtConstructor); ok {
			return rt.Some(c)
		}
	}
	return rt.None[*PAdtConstructor]()
}

// Adt is def adt: Option[PAdt] = constructor.map(_.adt).
func (x *PDiscriminatorCall) Adt() rt.Option[*PAdt] {
	if x.Constructor().IsDefined() {
		return rt.Some(x.Constructor().Get().Adt())
	}
	return rt.None[*PAdt]()
}

// Signatures is override def signatures: List[PTypeSubstitution].
func (x *PDiscriminatorCall) Signatures() []PTypeSubstitution {
	if x.Adt().IsDefined() {
		rt.Assert(len(x.Args()) == 1, func() string { return fmt.Sprintf("PDiscriminatorCall: Expected args to be of length 1 but was of length %d", len(x.Args())) })
		pairs := rt.Map1(rt.Indices(x.Args()), func(i int) rt.Tuple2[string, PType] {
			return rt.T2[string, PType](POpAppObj.PArg(i).Domain().Name(), x.Adt().Get().GetAdtType().Substitute(x.AdtTypeRenaming().Get()))
		})
		pairs = append(pairs, rt.T2[string, PType](POpAppObj.PRes().Domain().Name(), TypeHelper.Bool()))
		return []PTypeSubstitution{PTypeSubstitutionObj.This(pairs)}
	}
	return nil
}

// Args is override def args: Seq[PExp] = Seq(rcv).
func (x *PDiscriminatorCall) Args() []PExp { return []PExp{x.rcv} }

// ForceSubstitution is override def forceSubstitution(ots: PTypeSubstitution): Unit.
func (x *PDiscriminatorCall) ForceSubstitution(ots PTypeSubstitution) {
	pAdtOpAppForceSubstitution(x, &x.PAdtOpAppBase, ots)
}

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]] = PAdtOpApp.typecheck(this)(t, n).
func (x *PDiscriminatorCall) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return PAdtOpAppObj.Typecheck(x, t, n)
}

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PDiscriminatorCall) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	t.CheckTopTyped(x, rt.Some(expected))
	return rt.None[[]string]()
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PDiscriminatorCall) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PDiscriminatorCall) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PDiscriminatorCall) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is override def translateExp(t: Translator): Exp.
func (x *PDiscriminatorCall) TranslateExp(
	t *Translator) Exp {
	actualRcv := t.Exp(x.rcv)
	if x.AdtSubstitution().IsDefined() {
		ps := x.AdtSubstitution().Get()
		s := rt.MapFromSeq(rt.Map1(ps.M().Entries(), func(kv rt.Tuple2[string, PType]) rt.Tuple2[*TypeVar, Type] {
			return rt.T2[*TypeVar, Type](NewTypeVar(kv.F1), t.Ttyp(kv.F2))
		}))
		adt := rt.As[*Adt](t.GetMembers().Apply(x.Adt().Get().Idndef().Name()))
		rt.Assert(rt.Equal(rt.SetOf(s.Keys()...), rt.SetOf(adt.TypVars()...)), nil)
		return AdtDiscriminatorAppObj.Apply(adt, x.idnref.Name(), actualRcv, s, t.LiftPos(x), NoInfo, NoTrafos)
	}
	panic(rt.NewRuntimeException("type unification error - should report and not crash"))
}

// TranslateType is the default translateType.
func (x *PDiscriminatorCall) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}
