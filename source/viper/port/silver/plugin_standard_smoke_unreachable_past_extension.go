// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/smoke/UnreachablePASTExtension.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// PUnreachableKeywordT is the case object PUnreachableKeyword extends PKw("unreachable") with PKeywordStmt:
// keyword used to define `unreachable` statement.
type PUnreachableKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PUnreachableKeyword = newPUnreachableKeywordT()

func newPUnreachableKeywordT() *PUnreachableKeywordT {
	return &PUnreachableKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "unreachable",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PUnreachableKeywordT) Is_PKeyword()       {}
func (*PUnreachableKeywordT) Is_PKeywordStmt()   {}
func (*PUnreachableKeywordT) Is_PKw()            {}
func (*PUnreachableKeywordT) Is_PReservedString() {}
func (*PUnreachableKeywordT) Is_RReformatPad()   {}
func (*PUnreachableKeywordT) Is_RRightSpace()    {}
func (*PUnreachableKeywordT) ProductPrefix() string { return "PUnreachableKeyword" }
func (*PUnreachableKeywordT) ProductElements() []any { return nil }

// PUnreachable is the case class PUnreachable(kw: PReserved[PUnreachableKeyword.type]) extends PExtender with PStmt.
type PUnreachable struct {
	PNodeBase
	kw *PReserved
}

func NewPUnreachable(kw *PReserved, pos rt.Tuple2[Position, Position]) *PUnreachable {
	x := &PUnreachable{kw: kw}
	x.InitPNode(x, pos)
	return x
}
func (*PUnreachable) Is_PExtender() {}
func (*PUnreachable) Is_PStmt()     {}
func (*PUnreachable) ProductPrefix() string { return "PUnreachable" }
func (x *PUnreachable) Pos() rt.Tuple2[Position, Position] { return x.PNodeBase.Pos() }
func (x *PUnreachable) ProductElements() []any { return []any{x.kw} }
func (x *PUnreachable) ConstructFrom(args []any) any {
	return NewPUnreachable(rt.As[*PReserved](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PUnreachable) Kw() *PReserved { return x.kw }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]] = None.
func (x *PUnreachable) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PUnreachable) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PUnreachable) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PUnreachable) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is override def translateStmt(t: Translator): Stmt = Unreachable()(t.liftPos(this)).
func (x *PUnreachable) TranslateStmt(
	t *Translator) Stmt {
	return NewUnreachable(t.LiftPos(x), NoInfo, NoTrafos)
}

// TranslateExp is the default translateExp.
func (x *PUnreachable) TranslateExp(
	t *Translator) Exp {
	return PExtender_TranslateExp(x, t)
}

// TranslateType is the default translateType.
func (x *PUnreachable) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}
