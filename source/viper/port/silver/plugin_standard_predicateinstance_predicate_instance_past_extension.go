// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/predicateinstance/PredicateInstancePASTExtension.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// PPredicateInstanceKeywordT is the case object PPredicateInstanceKeyword extends PKw("PredicateInstance") with PKeywordType.
type PPredicateInstanceKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PPredicateInstanceKeyword = newPPredicateInstanceKeywordT()

func newPPredicateInstanceKeywordT() *PPredicateInstanceKeywordT {
	return &PPredicateInstanceKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "PredicateInstance",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PPredicateInstanceKeywordT) Is_PKeyword()       {}
func (*PPredicateInstanceKeywordT) Is_PKeywordType()   {}
func (*PPredicateInstanceKeywordT) Is_PKw()            {}
func (*PPredicateInstanceKeywordT) Is_PReservedString() {}
func (*PPredicateInstanceKeywordT) Is_RReformatPad()   {}
func (*PPredicateInstanceKeywordT) ProductPrefix() string { return "PPredicateInstanceKeyword" }
func (*PPredicateInstanceKeywordT) ProductElements() []any { return nil }

// PMarkerSymbolT is the case object PMarkerSymbol extends PSym("#") with PSymbolLang: syntactic marker for predicate instances.
type PMarkerSymbolT struct {
	parser_parse_ast_keyword_tokBase
}

var PMarkerSymbol = newPMarkerSymbolT()

func newPMarkerSymbolT() *PMarkerSymbolT {
	return &PMarkerSymbolT{parser_parse_ast_keyword_tokBase{
		token:       "#",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.None[RNode](),
		requirePure: false,
	}}
}
func (*PMarkerSymbolT) Is_PSym()           {}
func (*PMarkerSymbolT) Is_PSymbol()        {}
func (*PMarkerSymbolT) Is_PSymbolLang()    {}
func (*PMarkerSymbolT) Is_PReservedString() {}
func (*PMarkerSymbolT) Is_RReformatPad()   {}
func (*PMarkerSymbolT) ProductPrefix() string { return "PMarkerSymbol" }
func (*PMarkerSymbolT) ProductElements() []any { return nil }

// PPredicateInstance is the case class PPredicateInstance(m: PReserved[PMarkerSymbol.type], idnuse: PIdnRef[PPredicate], args: PDelimited.Comma[PSym.Paren, PExp]) extends PExtender with PExp.
type PPredicateInstance struct {
	PExpBase
 sourceInstance *sourcePPredicateInstanceOwner
	m      *PReserved
	idnuse *PIdnRef
	args   *PGrouped[*PDelimited[PExp, *PReserved]]
	typeSubstitutions_ []PTypeSubstitution
}

func NewPPredicateInstance(m *PReserved, idnuse *PIdnRef, args *PGrouped[*PDelimited[PExp, *PReserved]], pos rt.Tuple2[Position, Position]) *PPredicateInstance {
	x := &PPredicateInstance{m: m, idnuse: idnuse, args: args}
	x.InitPExp(x, pos)
	x.typ = NewPPrimitiv[*PPredicateInstanceKeywordT](NewPReserved(PPredicateInstanceKeyword, rt.T2[Position, Position](NoPosition, NoPosition)), rt.T2[Position, Position](NoPosition, NoPosition))
	return x
}
func (*PPredicateInstance) Is_PExtender()   {}
func (*PPredicateInstance) Is_PDefineBody() {}
func (x *PPredicateInstance) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PPredicateInstance) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (*PPredicateInstance) ProductPrefix() string { return "PPredicateInstance" }
func (x *PPredicateInstance) ProductElements() []any { return []any{x.m, x.idnuse, x.args} }
func (x *PPredicateInstance) ConstructFrom(args []any) any {
 if x.sourceInstance!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified source predicate instance native copy"})}
	return NewPPredicateInstance(rt.As[*PReserved](args[0]), rt.As[*PIdnRef](args[1]), rt.As[*PGrouped[*PDelimited[PExp, *PReserved]]](args[2]), rt.As[rt.Tuple2[Position, Position]](args[3]))
}
func (x *PPredicateInstance) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PPredicateInstance) M() *PReserved { return x.m }
func (x *PPredicateInstance) Idnuse() *PIdnRef { return x.idnuse }
func (x *PPredicateInstance) Args() *PGrouped[*PDelimited[PExp, *PReserved]] { return x.args }

// TypeSubstitutions is final override def typeSubstitutions: mutable.ArrayDeque[PTypeSubstitution] = _typeSubstitutions.
func (x *PPredicateInstance) TypeSubstitutions() []PTypeSubstitution { if x.sourceInstance!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified native source predicate instance ArrayDeque"})};return x.typeSubstitutions_ }

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PPredicateInstance) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution): Unit = args.inner.toSeq.foreach(_.forceSubstitution(ts)).
func (x *PPredicateInstance) ForceSubstitution(ts PTypeSubstitution) {
 if x.sourceInstance!=nil{if !sourcePredicateInstanceForce(x,ts){panic(SourceAnnotationInfoUnavailable{Stage:"actual source predicate instance force"})};return}
	for _, a := range x.args.Inner().ToSeq() {
		a.ForceSubstitution(ts)
	}
}

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PPredicateInstance) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
 if x.sourceInstance!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified native predicate instance checker"})}
	if len(x.idnuse.Decls()) == 0 {
		// Upstream builds this message but does not return it: the next `if` is a separate statement, so checking continues.
		_ = rt.Some([]string{fmt.Sprintf("undefined predicate instance `%s`", x.idnuse.Name())})
	}
	if len(x.idnuse.Decls()) > 1 {
		return rt.Some([]string{fmt.Sprintf("ambiguous predicate instance `%s`", x.idnuse.Name())})
	}
	// type checking should be the same as for PPredicateAccess nodes
	predicateAccess := NewPCall(PIdnRef_Retype[*PPredicate](x.idnuse), x.args, rt.None[rt.Tuple2[*PReserved, PType]](), x.Pos())
	t.Self().CheckInternal(predicateAccess)
	x.typeSubstitutions_ = predicateAccess.TypeSubstitutions()
	return rt.None[[]string]()
}

// Typecheck2 is the default typecheck with an expected type.
func (x *PPredicateInstance) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	return PExtender_Typecheck2(x, t, n, expected)
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PPredicateInstance) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PPredicateInstance) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PPredicateInstance) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is override def translateExp(t: Translator): ExtensionExp = PredicateInstance(idnuse.name, args.inner.toSeq map t.exp)(t.liftPos(this)).
func (x *PPredicateInstance) TranslateExp(
	t *Translator) Exp {
	return NewPredicateInstance(x.idnuse.Name(), rt.Map1(x.args.Inner().ToSeq(), func(a PExp) Exp { return t.Exp(a) }), t.LiftPos(x), NoInfo, NoTrafos)
}

// TranslateType is the default translateType.
func (x *PPredicateInstance) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}
