// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/sif/SIFPAstExtensions.scala

package silver

import (
	"fmt"
	"math/big"

	"gobra-direct/viper/rt"
)

// PLowExp is the case class PLowExp(e: PExp) extends PExtender with PExp.
type PLowExp struct {
	PExpBase
	e PExp
}

func NewPLowExp(e PExp, pos rt.Tuple2[Position, Position]) *PLowExp {
	x := &PLowExp{e: e}
	x.InitPExp(x, pos)
	x.typ = TypeHelper.Bool()
	return x
}
func (*PLowExp) Is_PExtender()   {}
func (*PLowExp) Is_PDefineBody() {}
func (x *PLowExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PLowExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (*PLowExp) ProductPrefix() string { return "PLowExp" }
func (x *PLowExp) ProductElements() []any { return []any{x.e} }
func (x *PLowExp) ConstructFrom(args []any) any {
	return NewPLowExp(rt.As[PExp](args[0]), rt.As[rt.Tuple2[Position, Position]](args[1]))
}
func (x *PLowExp) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PLowExp) E() PExp { return x.e }

// TypeSubstitutions is override def typeSubstitutions = e.typeSubstitutions.
func (x *PLowExp) TypeSubstitutions() []PTypeSubstitution { return x.e.TypeSubstitutions() }

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PLowExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution): Unit = e.forceSubstitution(ts).
func (x *PLowExp) ForceSubstitution(ts PTypeSubstitution) { x.e.ForceSubstitution(ts) }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PLowExp) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	t.CheckTopTyped(x.e, rt.None[PType]())
	return rt.None[[]string]()
}

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PLowExp) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	t.CheckTopTyped(x.e, rt.None[PType]())
	if rt.Equal(expected, TypeHelper.Bool()) || rt.Equal(expected, TypeHelper.Impure()) {
		return rt.None[[]string]()
	}
	return rt.Some([]string{fmt.Sprintf("Expected type %s, but got Bool.", rt.Str(expected))})
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PLowExp) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PLowExp) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PLowExp) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is override def translateExp(t: Translator): ExtensionExp = SIFLowExp(t.exp(e))(t.liftPos(this)).
func (x *PLowExp) TranslateExp(
	t *Translator) Exp {
	return NewSIFLowExp(t.Exp(x.e), rt.None[string](), rt.EmptyMap[*TypeVar, Type](), t.LiftPos(x), NoInfo, NoTrafos)
}

// TranslateType is the default translateType.
func (x *PLowExp) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// PLowEventExp is the case class PLowEventExp() extends PExtender with PExp.
type PLowEventExp struct {
	PExpBase
}

func NewPLowEventExp(pos rt.Tuple2[Position, Position]) *PLowEventExp {
	x := &PLowEventExp{}
	x.InitPExp(x, pos)
	x.typ = TypeHelper.Bool()
	return x
}
func (*PLowEventExp) Is_PExtender()   {}
func (*PLowEventExp) Is_PDefineBody() {}
func (x *PLowEventExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PLowEventExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (*PLowEventExp) ProductPrefix() string { return "PLowEventExp" }
func (x *PLowEventExp) ProductElements() []any { return []any{} }
func (x *PLowEventExp) ConstructFrom(args []any) any {
	return NewPLowEventExp(rt.As[rt.Tuple2[Position, Position]](args[0]))
}
func (x *PLowEventExp) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }

// TypeSubstitutions is override def typeSubstitutions = Seq().
func (x *PLowEventExp) TypeSubstitutions() []PTypeSubstitution { return nil }

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PLowEventExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution): Unit = {}.
func (x *PLowEventExp) ForceSubstitution(ts PTypeSubstitution) {}

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]] = None.
func (x *PLowEventExp) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	return rt.None[[]string]()
}

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PLowEventExp) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	if rt.Equal(expected, TypeHelper.Bool()) || rt.Equal(expected, TypeHelper.Impure()) {
		return rt.None[[]string]()
	}
	return rt.Some([]string{fmt.Sprintf("Expected type %s, but got Bool.", rt.Str(expected))})
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PLowEventExp) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PLowEventExp) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PLowEventExp) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is override def translateExp(t: Translator): ExtensionExp = SIFLowEventExp()(t.liftPos(this)).
func (x *PLowEventExp) TranslateExp(
	t *Translator) Exp {
	return NewSIFLowEventExp(t.LiftPos(x), NoInfo, NoTrafos)
}

// TranslateType is the default translateType.
func (x *PLowEventExp) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}

// PRelExp is the case class PRelExp(e: PExp, i: PIntLit) extends PExtender with PExp.
type PRelExp struct {
	PExpBase
	e PExp
	i *PIntLit
}

func NewPRelExp(e PExp, i *PIntLit, pos rt.Tuple2[Position, Position]) *PRelExp {
	x := &PRelExp{e: e, i: i}
	x.InitPExp(x, pos)
	return x
}
func (*PRelExp) Is_PExtender()   {}
func (*PRelExp) Is_PDefineBody() {}
func (x *PRelExp) Reformat(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_Reformat(x, ctx, f)
}
func (x *PRelExp) ReformatExp(ctx *ReformatterContext, f rt.PF[PNode, []RNode]) []RNode {
	return PExp_ReformatExp(x, ctx, f)
}
func (*PRelExp) ProductPrefix() string { return "PRelExp" }
func (x *PRelExp) ProductElements() []any { return []any{x.e, x.i} }
func (x *PRelExp) ConstructFrom(args []any) any {
	return NewPRelExp(rt.As[PExp](args[0]), rt.As[*PIntLit](args[1]), rt.As[rt.Tuple2[Position, Position]](args[2]))
}
func (x *PRelExp) Pos() rt.Tuple2[Position, Position] { return x.PExpBase.Pos() }
func (x *PRelExp) E() PExp     { return x.e }
func (x *PRelExp) I() *PIntLit { return x.i }

// TypeSubstitutions is override def typeSubstitutions = e.typeSubstitutions.
func (x *PRelExp) TypeSubstitutions() []PTypeSubstitution { return x.e.TypeSubstitutions() }

// TypeSubsDistinct is PExp.typeSubsDistinct.
func (x *PRelExp) TypeSubsDistinct() []PTypeSubstitution { return PExp_TypeSubsDistinct(x) }

// ForceSubstitution is override def forceSubstitution(ts: PTypeSubstitution): Unit = e.forceSubstitution(ts).
func (x *PRelExp) ForceSubstitution(ts PTypeSubstitution) { x.e.ForceSubstitution(ts) }

// Typecheck is override def typecheck(t: TypeChecker, n: NameAnalyser): Option[Seq[String]].
func (x *PRelExp) Typecheck(
	t *TypeChecker, n *NameAnalyser) rt.Option[[]string] {
	t.CheckTopTyped(x.e, rt.None[PType]())
	t.CheckTopTyped(x.i, rt.Some[PType](TypeHelper.Int()))
	x.typ = x.e.Typ()
	if x.i.I().Cmp(big.NewInt(0)) == 0 || x.i.I().Cmp(big.NewInt(1)) == 0 {
		return rt.None[[]string]()
	}
	return rt.Some([]string{fmt.Sprintf("Second argument of rel must be 0 or 1, but is %s.", x.i.I().String())})
}

// Typecheck2 is override def typecheck(t: TypeChecker, n: NameAnalyser, expected: PType): Option[Seq[String]].
func (x *PRelExp) Typecheck2(
	t *TypeChecker, n *NameAnalyser, expected PType) rt.Option[[]string] {
	t.CheckTopTyped(x.e, rt.None[PType]())
	t.CheckTopTyped(x.i, rt.Some[PType](TypeHelper.Int()))
	x.typ = x.e.Typ()
	if x.i.I().Cmp(big.NewInt(0)) == 0 || x.i.I().Cmp(big.NewInt(1)) == 0 {
		if rt.Equal(expected, x.e.Typ()) {
			return rt.None[[]string]()
		}
		return rt.Some([]string{fmt.Sprintf("Expected type %s, but got %s.", rt.Str(expected), rt.Str(x.e.Typ()))})
	}
	return rt.Some([]string{fmt.Sprintf("Second argument of rel must be 0 or 1, but is %s.", x.i.I().String())})
}

// TranslateMemberSignature is the default translateMemberSignature.
func (x *PRelExp) TranslateMemberSignature(
	t *Translator) Member {
	return PExtender_TranslateMemberSignature(x, t)
}

// TranslateMember is the default translateMember.
func (x *PRelExp) TranslateMember(
	t *Translator) Member {
	return PExtender_TranslateMember(x, t)
}

// TranslateStmt is the default translateStmt.
func (x *PRelExp) TranslateStmt(
	t *Translator) Stmt {
	return PExtender_TranslateStmt(x, t)
}

// TranslateExp is override def translateExp(t: Translator): ExtensionExp = SIFRelExp(t.exp(e), t.exp(i).asInstanceOf[IntLit])(t.liftPos(this)).
func (x *PRelExp) TranslateExp(
	t *Translator) Exp {
	return NewSIFRelExp(t.Exp(x.e), rt.As[*IntLit](t.Exp(x.i)), t.LiftPos(x), NoInfo, NoTrafos)
}

// TranslateType is the default translateType.
func (x *PRelExp) TranslateType(
	t *Translator) Type {
	return PExtender_TranslateType(x, t)
}
