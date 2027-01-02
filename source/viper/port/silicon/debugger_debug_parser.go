// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/debugger/DebugParser.scala

package silicon

import (
	"strings"

	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DebugParser extends silver.FastParser.
type DebugParser struct {
	silver.FastParserBase
}

// NewDebugParser constructs a DebugParser and registers its two rules with its own ParserExtension.
func NewDebugParser() *DebugParser {
	x := &DebugParser{}
	x.InitSelf(x)
	x.InitFastParser(x)
	x.ParserExtension().AddNewExpAtStart(x.DebugOld())
	x.ParserExtension().AddNewExpAtStart(fastparse.Map(x.Versionedidnuse(), func(e *silver.PVersionedIdnUseExp) silver.PExp { return e }))
	return x
}

// debugParserPos is `p.pos`; lineCol and _file are read when the parser runs.
func debugParserPos[T any](x *DebugParser, p fastparse.P[silver.PosFunc[T]]) fastparse.P[T] {
	return func(ctx *fastparse.Ctx) (T, bool) {
		return silver.NewPositionParsing(func() fastparse.P[silver.PosFunc[T]] { return p }).Pos(x.LineCol(), x.File_())(ctx)
	}
}

// versionedUse is `{ case id => val parts = id.split("@"); pp => PVersionedIdnUseExp(name = parts(0), version = parts(1))(pp) }`.
func versionedUse(id string) silver.PosFunc[*silver.PVersionedIdnUseExp] {
	parts := strings.Split(id, "@")
	return func(pp silver.Pos) *silver.PVersionedIdnUseExp {
		return silver.NewPVersionedIdnUseExp(parts[0], parts[1], "@", pp)
	}
}

// VersionedIdentifier is `def versionedIdentifier[$: P]: P[Unit]`.
func (p *DebugParser) VersionedIdentifier() fastparse.P[fastparse.Unit] {
	first := fastparse.Seq2NW(
		fastparse.CharIn("A-Z", "a-z", "$_"),
		fastparse.RepX(fastparse.CharIn("0-9", "A-Z", "a-z", "$_")),
	)
	second := fastparse.Seq2NW(
		fastparse.Seq2NW(
			fastparse.CharIn("@"),
			fastparse.CharIn("0-9"),
		),
		fastparse.RepX(fastparse.CharIn("0-9")),
	)
	return fastparse.Map(fastparse.Seq2NW(first, second), func(t rt.Tuple2[rt.Tuple2[fastparse.Unit, []fastparse.Unit], rt.Tuple2[rt.Tuple2[fastparse.Unit, fastparse.Unit], []fastparse.Unit]]) fastparse.Unit {
		return fastparse.Unit{}
	})
}

// VersionedIdent is `def versionedIdent[$: P]: P[String]`.
func (p *DebugParser) VersionedIdent() fastparse.P[string] {
	return fastparse.Opaque(
		fastparse.Capture(fastparse.Map(p.VersionedIdentifier(), func(u fastparse.Unit) fastparse.Unit { return u })),
		"versionedIdentifier")
}

// Versionedidnuse is `def versionedidnuse[$: P]: P[PVersionedIdnUseExp]`.
func (p *DebugParser) Versionedidnuse() fastparse.P[*silver.PVersionedIdnUseExp] {
	return debugParserPos(p, fastparse.Map(fastparse.Def("versionedidnuse", p.VersionedIdent), versionedUse))
}

// DebugOldLabel is `def debugOldLabel[$: P]: P[String]`.
func (p *DebugParser) DebugOldLabel() fastparse.P[string] {
	return fastparse.Opaque(
		fastparse.Capture(
			fastparse.Seq2NW(
				fastparse.Seq2NW(
					fastparse.StringIn("debug"),
					fastparse.CharIn("@"),
				),
				fastparse.RepX(fastparse.CharIn("0-9", "A-Z", "a-z", "#$_.:")),
			),
		),
		"debugOldLabel")
}

// DebugOldLabelUse is `def debugOldLabelUse[$: P]: P[PVersionedIdnUseExp]`.
func (p *DebugParser) DebugOldLabelUse() fastparse.P[*silver.PVersionedIdnUseExp] {
	return debugParserPos(p, fastparse.Map(fastparse.Def("debugOldLabelUse", p.DebugOldLabel), versionedUse))
}

// DebugOld is `def debugOld[$: P]: P[PExp] = P(P(PKwOp.Old) ~ "[" ~ debugOldLabelUse ~ "](" ~ exp ~ ")")`.
func (p *DebugParser) DebugOld() fastparse.P[silver.PExp] {
	type head = rt.Tuple2[rt.Tuple2[*silver.PReserved, fastparse.Unit], *silver.PVersionedIdnUseExp]
	type parts = rt.Tuple2[rt.Tuple2[rt.Tuple2[head, fastparse.Unit], silver.PExp], fastparse.Unit]
	return debugParserPos(p, fastparse.Map(fastparse.Def("debugOld", func() fastparse.P[parts] {
		old := silver.FastParserCompanion.ReservedKw(silver.OldObj, p.LineCol(), p.File_())
		label := fastparse.Seq2(fastparse.Seq2(old, fastparse.Lit("[")), p.DebugOldLabelUse())
		return fastparse.Seq2(fastparse.Seq2(fastparse.Seq2(label, fastparse.Lit("](")), p.Exp()), fastparse.Lit(")"))
	}), func(t parts) silver.PosFunc[silver.PExp] {
		h := t.F1.F1.F1
		return func(pp silver.Pos) silver.PExp { return silver.NewPDebugLabelledOldExp(h.F1.F1, h.F2, t.F1.F2, pp) }
	}))
}

// DebugTranslator is class DebugTranslator(p: PProgram, override val members: mutable.Map[String, Node]) extends Translator(p).
type DebugTranslator struct {
	silver.Translator
}

// NewDebugTranslator constructs a DebugTranslator, which shares the given members map with its creator.
func NewDebugTranslator(p *silver.PProgram, members *rt.MutMap[string, silver.Node]) *DebugTranslator {
	x := &DebugTranslator{}
	x.InitTranslator(x, p, false, members)
	return x
}

// ExpInternal2 is the override of expInternal in DebugTranslator.
func (x *DebugTranslator) ExpInternal2(pexp silver.PExp, pos silver.PExp, info silver.Info,
	dependencyType rt.Option[*silver.DependencyType]) silver.Exp {
	switch p := pexp.(type) {
	case *silver.PVersionedIdnUseExp:
		if p.Typ() == nil {
			panic(rt.NewRuntimeException("should not occur in type-checked program"))
		}
		return silver.NewLocalVarWithVersion(p.VersionedName(), x.Ttyp(p.Typ()), x.LiftPos(pos), info, silver.NoTrafos)
	case *silver.PDebugLabelledOldExp:
		lbl := p.Label()
		return silver.NewDebugLabelledOld(x.Exp(p.E()), lbl.VersionedName(), x.LiftPos(pos), info, silver.NoTrafos)
	default:
		return x.Translator.ExpInternal2(pexp, pos, info, dependencyType)
	}
}
