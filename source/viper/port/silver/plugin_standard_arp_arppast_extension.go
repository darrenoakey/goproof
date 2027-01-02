// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/arp/ARPPASTExtension.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// PRdKeywordT is the case object PRdKeyword extends PKw("rd") with PKeywordConstant:
// keyword denoting an abstract read permission.
type PRdKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PRdKeyword = newPRdKeywordT()

func newPRdKeywordT() *PRdKeywordT {
	return &PRdKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "rd",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PRdKeywordT) Is_PKeyword()       {}
func (*PRdKeywordT) Is_PKeywordConstant() {}
func (*PRdKeywordT) Is_PKw()            {}
func (*PRdKeywordT) Is_PReservedString() {}
func (*PRdKeywordT) Is_RReformatPad()   {}
func (*PRdKeywordT) ProductPrefix() string { return "PRdKeyword" }
func (*PRdKeywordT) ProductElements() []any { return nil }

// PRdPerm is the case class PRdPerm(keyword: PReserved[PRdKeyword.type]) extends PExtender with PExp:
// an abstract read permission `rd`, i.e., some unknown, positive permission amount.
type PRdPerm struct {
	PExpBase
	keyword *PReserved
}

func NewPRdPerm(keyword *PReserved, pos rt.Tuple2[Position, Position]) *PRdPerm {
	x := &PRdPerm{keyword: keyword}
	x.InitPExp(x, pos)
	x.typ = TypeHelper.Perm()
	return x
}
func (*PRdPerm) Is_PExtender()   {}
func (*PRdPerm) Is_PDefineBody() {}
func (x *PRdPerm) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PRdPerm) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (*PRdPerm) ProductPrefix() string { return "PRdPerm" }
func (x *PRdPerm) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PRdPerm) ProductElements() []any { return []any{x.keyword} }
func (x *PRdPerm) ConstructFrom(args []any) any {
	return NewPRdPerm(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PRdPerm) Keyword() *PReserved { return x.keyword }

// TypeSubstitutions is override val typeSubstitutions: Seq[PTypeSubstitution] = Seq(PTypeSubstitution.id).
func (x *PRdPerm) TypeSubstitutions() []PTypeSubstitution {
	return []PTypeSubstitution{PTypeSubstitutionObj.Id()}
}

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PRdPerm) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution): Unit = {}.
func (x *PRdPerm) ForceSubstitution(ts PTypeSubstitution) {}

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]] = None.
func (x *PRdPerm) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return rt.None[[]string]()
}

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PRdPerm) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	t.CheckTopTyped(x, rt.Some(expected))
	return rt.None[[]string]()
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PRdPerm) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PRdPerm) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PRdPerm) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is override def translateExp(t: Translator): Exp = RdPerm()(t.liftPos(this)).
func (x *PRdPerm) TranslateExp(
	t *Translator) Exp {
	return NewRdPerm(t.LiftPos(x), NoInfo, NoTrafos)
}

// TranslateType is the default translateType.
func (x *PRdPerm) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}
