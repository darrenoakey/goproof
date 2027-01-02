// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/refute/RefutePASTExtension.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// PRefuteKeywordT is the case object PRefuteKeyword extends PKw("refute") with PKeywordStmt:
// keyword used to define refute statements.
type PRefuteKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PRefuteKeyword = newPRefuteKeywordT()

func newPRefuteKeywordT() *PRefuteKeywordT {
	return &PRefuteKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "refute",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PRefuteKeywordT) Is_PKeyword()       {}
func (*PRefuteKeywordT) Is_PKeywordStmt()   {}
func (*PRefuteKeywordT) Is_PKw()            {}
func (*PRefuteKeywordT) Is_PReservedString() {}
func (*PRefuteKeywordT) Is_RReformatPad()   {}
func (*PRefuteKeywordT) Is_RRightSpace()    {}
func (*PRefuteKeywordT) ProductPrefix() string { return "PRefuteKeyword" }
func (*PRefuteKeywordT) ProductElements() []any { return nil }

// PRefute is the case class PRefute(refute: PReserved[PRefuteKeyword.type], e: PExp) extends PExtender with PStmt.
type PRefute struct {
	PNodeBase
 sourceRefute *sourcePRefuteOwner
	refute *PReserved
	e      PExp
}

func NewPRefute(refute *PReserved, e PExp, pos rt.Tuple2[Position, Position]) *PRefute {
	x := &PRefute{refute: refute, e: e}
	x.InitPNode(x, pos)
	return x
}
func (*PRefute) Is_PExtender() {}
func (*PRefute) Is_PStmt()     {}
func (*PRefute) ProductPrefix() string { return "PRefute" }
func (x *PRefute) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PRefute) ProductElements() []any { return []any{x.refute, x.e} }
func (x *PRefute) ConstructFrom(args []any) any {
 if x.sourceRefute!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source PRefute native copy"})}
	return NewPRefute(rt.As[*PReserved](args[0]), rt.As[PExp](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PRefute) Refute() *PReserved { return x.refute }
func (x *PRefute) E() PExp            { return x.e }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PRefute) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	t.Check7(x.e, TypeHelper.Bool())
	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PRefute) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PRefute) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PRefute) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is override def translateStmt(t: Translator): Stmt = Refute(t.exp(e))(t.liftPos(this)).
func (x *PRefute) TranslateStmt(
	t *Translator) Stmt {
	return NewRefute(t.Exp(x.e), t.LiftPos(x), NoInfo, NoTrafos)
}

// TranslateExp is the default translateExp.
func (x *PRefute) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is the default translateType.
func (x *PRefute) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}
