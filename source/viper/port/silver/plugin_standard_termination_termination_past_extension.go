// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/termination/TerminationPASTExtension.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// PDecreasesKeywordT is the case object PDecreasesKeyword extends PKw("decreases") with PKeywordLang with PKw.AnySpec.
type PDecreasesKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PDecreasesKeyword = newPDecreasesKeywordT()

func newPDecreasesKeywordT() *PDecreasesKeywordT {
	return &PDecreasesKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "decreases",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PDecreasesKeywordT) Is_PKeyword()       {}
func (*PDecreasesKeywordT) Is_PKeywordLang()   {}
func (*PDecreasesKeywordT) Is_PKw()            {}
func (*PDecreasesKeywordT) Is_AnySpec()        {}
func (*PDecreasesKeywordT) Is_PreSpec()        {}
func (*PDecreasesKeywordT) Is_PostSpec()       {}
func (*PDecreasesKeywordT) Is_InvSpec()        {}
func (*PDecreasesKeywordT) Is_Spec()           {}
func (*PDecreasesKeywordT) Is_PReservedString() {}
func (*PDecreasesKeywordT) Is_RReformatPad()   {}
func (*PDecreasesKeywordT) Is_RRightSpace()    {}
func (*PDecreasesKeywordT) ProductPrefix() string { return "PDecreasesKeyword" }
func (*PDecreasesKeywordT) ProductElements() []any { return nil }

// PIfKeywordT is the case object PIfKeyword extends PKw("if") with PKeywordLang with RLeftSpace.
type PIfKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PIfKeyword = newPIfKeywordT()

func newPIfKeywordT() *PIfKeywordT {
	return &PIfKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "if",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PIfKeywordT) Is_PKeyword()       {}
func (*PIfKeywordT) Is_PKeywordLang()   {}
func (*PIfKeywordT) Is_PKw()            {}
func (*PIfKeywordT) Is_PReservedString() {}
func (*PIfKeywordT) Is_RReformatPad()   {}
func (*PIfKeywordT) Is_RLeftSpace()     {}
func (*PIfKeywordT) Is_RRightSpace()    {}
func (*PIfKeywordT) ProductPrefix() string { return "PIfKeyword" }
func (*PIfKeywordT) ProductElements() []any { return nil }

// PWildcardSymT is the case object PWildcardSym extends PSym("_") with PSymbolLang with RLeftSpace.
type PWildcardSymT struct {
	parser_parse_ast_keyword_tokBase
}

var PWildcardSym = newPWildcardSymT()

func newPWildcardSymT() *PWildcardSymT {
	return &PWildcardSymT{parser_parse_ast_keyword_tokBase{
		token:       "_",
		sigs:        nil,
		leftPad:     rt.Some[RNode](NewRSpace()),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PWildcardSymT) Is_PSymbol()        {}
func (*PWildcardSymT) Is_PSymbolLang()    {}
func (*PWildcardSymT) Is_PReservedString() {}
func (*PWildcardSymT) Is_RReformatPad()   {}
func (*PWildcardSymT) Is_RLeftSpace()     {}
func (*PWildcardSymT) ProductPrefix() string { return "PWildcardSym" }
func (*PWildcardSymT) ProductElements() []any { return nil }

// PDecreasesClause is the sealed trait PDecreasesClause extends PExtender with PExp: any possible decreases clause extends from this trait.
type PDecreasesClause interface {
	PExtender
	PExp
	Is_PDecreasesClause()
	TypeSubstitutions_() []PTypeSubstitution
}

// PDecreasesClauseBase holds the shared state of the trait PDecreasesClause (typ = TypeHelper.Bool).
type PDecreasesClauseBase struct {
	PExpBase
	typeSubstitutions_ []PTypeSubstitution
 sourceDecreases *sourcePDecreasesOwner
}

// InitPDecreasesClause is the constructor step of every PDecreasesClause class.
func (b *PDecreasesClauseBase) InitPDecreasesClause(self any, pos rt.Tuple2[Position, Position]) {
	b.InitPExp(self, pos)
	b.typ = TypeHelper.Bool()
	// TODO: Don't know if this is necessary...
	b.typeSubstitutions_ = []PTypeSubstitution{PTypeSubstitutionObj.Id()}
}

func (*PDecreasesClauseBase) Is_PDecreasesClause() {}
func (*PDecreasesClauseBase) Is_PExtender()        {}
func (*PDecreasesClauseBase) Is_PDefineBody()      {}
func (b *PDecreasesClauseBase) TypeSubstitutions_() []PTypeSubstitution {
 if b.sourceDecreases!=nil{v,k:=sourcePDecreasesSubs(b.Self().(PDecreasesClause));if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PDecreases substitutions"})};return v.Values()}
	return b.typeSubstitutions_
}

// TypeSubstitutions is override def typeSubstitutions: Seq[PTypeSubstitution] = _typeSubstitutions.
func (b *PDecreasesClauseBase) TypeSubstitutions() []PTypeSubstitution { return b.TypeSubstitutions_() }

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (b *PDecreasesClauseBase) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(b.Self().(PExp)) }

// ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution): Unit = {}.
func (b *PDecreasesClauseBase) ForceSubstitution(ts PTypeSubstitution) {}

func (b *PDecreasesClauseBase) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(b.Self().(PExp), ctx, f)
}
func (b *PDecreasesClauseBase) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(b.Self().(PExp), ctx, f)
}

// Typecheck is the default typecheck (only Typecheck2 is overridden by the decreases clauses).
func (b *PDecreasesClauseBase) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return PExtender_Typecheck(b.Self().(PExtender), t, n)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (b *PDecreasesClauseBase) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(b.Self().(PExtender), t)
}

// TranslateMember is the default translateMember.
func (b *PDecreasesClauseBase) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(b.Self().(PExtender), t)
}

// TranslateStmt is the default translateStmt.
func (b *PDecreasesClauseBase) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(b.Self().(PExtender), t)
}

// TranslateType is the default translateType.
func (b *PDecreasesClauseBase) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(b.Self().(PExtender), t)
}

// PDecreasesTuple is the case class PDecreasesTuple(tuple: PDelimited[PExp, PSym.Comma], condition: Option[(PReserved[PIfKeyword.type], PExp)] = None) extends PDecreasesClause.
type PDecreasesTuple struct {
	PDecreasesClauseBase
	tuple     *PDelimited[PExp, *PReserved]
	condition rt.Option[rt.Tuple2[*PReserved, PExp]]
}

func NewPDecreasesTuple(tuple *PDelimited[PExp, *PReserved], condition rt.Option[rt.Tuple2[*PReserved, PExp]], pos rt.Tuple2[Position, Position]) *PDecreasesTuple {
	x := &PDecreasesTuple{tuple: tuple, condition: condition}
	x.InitPDecreasesClause(x, pos)
	return x
}
func (*PDecreasesTuple) ProductPrefix() string { return "PDecreasesTuple" }
func (x *PDecreasesTuple) ProductElements() []any { return []any{x.tuple, x.condition} }
func (x *PDecreasesTuple) ConstructFrom(args []any) any {
 if x.sourceDecreases!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source PDecreases native copy"})}
	return NewPDecreasesTuple(rt.As[*PDelimited[PExp, *PReserved]](args[0]), rt.CastOption[rt.Tuple2[*PReserved, PExp]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PDecreasesTuple) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PDecreasesTuple) Tuple() *PDelimited[PExp, *PReserved] { return x.tuple }
func (x *PDecreasesTuple) Condition() rt.Option[rt.Tuple2[*PReserved, PExp]] { return x.condition }

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PDecreasesTuple) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	// require condition to be of type bool
	if x.condition.IsDefined() {
		t.CheckTopTyped(x.condition.Get().F2, rt.Some[PType](TypeHelper.Bool()))
	}
	for _, a := range x.tuple.ToSeq() {
		t.CheckTopTyped(a, rt.None[PType]())
	}
	return rt.None[[]string]()
}

// TranslateExp is override def translateExp(t: Translator): ExtensionExp = DecreasesTuple(tuple.toSeq map t.exp, condition map (_._2) map t.exp)(t.liftPos(this)).
func (x *PDecreasesTuple) TranslateExp(
	t *Translator) Exp {
	tupleExpressions := rt.Map1(x.tuple.ToSeq(), func(a PExp) Exp { return t.Exp(a) })
	var condition rt.Option[Exp]
	if x.condition.IsDefined() {
		condition = rt.Some(t.Exp(x.condition.Get().F2))
	}
	return NewDecreasesTuple(tupleExpressions, condition, t.LiftPos(x), NoInfo, NoTrafos)
}

// PDecreasesWildcard is the case class PDecreasesWildcard(wildcard: PReserved[PWildcardSym.type], condition: Option[(PReserved[PIfKeyword.type], PExp)] = None) extends PDecreasesClause.
type PDecreasesWildcard struct {
	PDecreasesClauseBase
	wildcard  *PReserved
	condition rt.Option[rt.Tuple2[*PReserved, PExp]]
}

func NewPDecreasesWildcard(wildcard *PReserved, condition rt.Option[rt.Tuple2[*PReserved, PExp]], pos rt.Tuple2[Position, Position]) *PDecreasesWildcard {
	x := &PDecreasesWildcard{wildcard: wildcard, condition: condition}
	x.InitPDecreasesClause(x, pos)
	return x
}
func (*PDecreasesWildcard) ProductPrefix() string { return "PDecreasesWildcard" }
func (x *PDecreasesWildcard) ProductElements() []any { return []any{x.wildcard, x.condition} }
func (x *PDecreasesWildcard) ConstructFrom(args []any) any {
 if x.sourceDecreases!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source PDecreases native copy"})}
	return NewPDecreasesWildcard(rt.As[*PReserved](args[0]), rt.CastOption[rt.Tuple2[*PReserved, PExp]](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PDecreasesWildcard) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PDecreasesWildcard) Wildcard() *PReserved { return x.wildcard }
func (x *PDecreasesWildcard) Condition() rt.Option[rt.Tuple2[*PReserved, PExp]] { return x.condition }

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PDecreasesWildcard) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	// require condition to be of type bool
	if x.condition.IsDefined() {
		t.CheckTopTyped(x.condition.Get().F2, rt.Some[PType](TypeHelper.Bool()))
	}
	return rt.None[[]string]()
}

// TranslateExp is override def translateExp(t: Translator): ExtensionExp = DecreasesWildcard(condition map (_._2) map t.exp)(t.liftPos(this)).
func (x *PDecreasesWildcard) TranslateExp(
	t *Translator) Exp {
	var condition rt.Option[Exp]
	if x.condition.IsDefined() {
		condition = rt.Some(t.Exp(x.condition.Get().F2))
	}
	return NewDecreasesWildcard(condition, t.LiftPos(x), NoInfo, NoTrafos)
}

// PDecreasesStar is the case class PDecreasesStar(star: PSym.Star) extends PDecreasesClause.
type PDecreasesStar struct {
	PDecreasesClauseBase
	star *PReserved
}

func NewPDecreasesStar(star *PReserved, pos rt.Tuple2[Position, Position]) *PDecreasesStar {
	x := &PDecreasesStar{star: star}
	x.InitPDecreasesClause(x, pos)
	return x
}
func (*PDecreasesStar) ProductPrefix() string { return "PDecreasesStar" }
func (x *PDecreasesStar) ProductElements() []any { return []any{x.star} }
func (x *PDecreasesStar) ConstructFrom(args []any) any {
 if x.sourceDecreases!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source PDecreases native copy"})}
	return NewPDecreasesStar(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PDecreasesStar) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PDecreasesStar) Star() *PReserved { return x.star }

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PDecreasesStar) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return rt.None[[]string]()
}

// TranslateExp is override def translateExp(t: Translator): ExtensionExp = DecreasesStar()(t.liftPos(this)).
func (x *PDecreasesStar) TranslateExp(
	t *Translator) Exp {
	return NewDecreasesStar(t.LiftPos(x), NoInfo, NoTrafos)
}
