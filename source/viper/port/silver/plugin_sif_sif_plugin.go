// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/sif/SIFPlugin.scala

package silver

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/deps/logging"
)

// PLowKeywordT is the case object PLowKeyword extends PKw("low") with PKeywordLang.
type PLowKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PLowKeyword = newPLowKeywordT()

func newPLowKeywordT() *PLowKeywordT {
	return &PLowKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "low",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PLowKeywordT) Is_PKeyword()       {}
func (*PLowKeywordT) Is_PKeywordLang()   {}
func (*PLowKeywordT) Is_PKw()            {}
func (*PLowKeywordT) Is_PReservedString() {}
func (*PLowKeywordT) Is_RReformatPad()   {}
func (*PLowKeywordT) Is_RRightSpace()    {}
func (*PLowKeywordT) ProductPrefix() string { return "PLowKeyword" }
func (*PLowKeywordT) ProductElements() []any { return nil }

// PLowEventKeywordT is the case object PLowEventKeyword extends PKw("lowEvent") with PKeywordLang.
type PLowEventKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PLowEventKeyword = newPLowEventKeywordT()

func newPLowEventKeywordT() *PLowEventKeywordT {
	return &PLowEventKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "lowEvent",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PLowEventKeywordT) Is_PKeyword()       {}
func (*PLowEventKeywordT) Is_PKeywordLang()   {}
func (*PLowEventKeywordT) Is_PKw()            {}
func (*PLowEventKeywordT) Is_PReservedString() {}
func (*PLowEventKeywordT) Is_RReformatPad()   {}
func (*PLowEventKeywordT) Is_RRightSpace()    {}
func (*PLowEventKeywordT) ProductPrefix() string { return "PLowEventKeyword" }
func (*PLowEventKeywordT) ProductElements() []any { return nil }

// PRelKeywordT is the case object PRelKeyword extends PKw("rel") with PKeywordLang.
type PRelKeywordT struct {
	parser_parse_ast_keyword_tokBase
}

var PRelKeyword = newPRelKeywordT()

func newPRelKeywordT() *PRelKeywordT {
	return &PRelKeywordT{parser_parse_ast_keyword_tokBase{
		token:       "rel",
		sigs:        nil,
		leftPad:     rt.None[RNode](),
		rightNest:   false,
		rightGroup:  false,
		rightPad:    rt.Some[RNode](NewRSpace()),
		requirePure: false,
	}}
}
func (*PRelKeywordT) Is_PKeyword()       {}
func (*PRelKeywordT) Is_PKeywordLang()   {}
func (*PRelKeywordT) Is_PKw()            {}
func (*PRelKeywordT) Is_PReservedString() {}
func (*PRelKeywordT) Is_RReformatPad()   {}
func (*PRelKeywordT) Is_RRightSpace()    {}
func (*PRelKeywordT) ProductPrefix() string { return "PRelKeyword" }
func (*PRelKeywordT) ProductElements() []any { return nil }

// SIFPlugin is the class SIFPlugin(reporter, logger, config, fp: FastParser) extends SilverPlugin with ParserPluginTemplate.
type SIFPlugin struct {
	SilverPluginBase
	ParserPluginTemplateBase
	fp *FastParser
}

func NewSIFPlugin(reporter Reporter, logger *logging.Logger, config SilFrontendConfig, fp *FastParser) *SIFPlugin {
	x := &SIFPlugin{fp: fp}
	x.InitSelf(x)
	return x
}
func (x *SIFPlugin) Fp() *FastParser { return x.fp }

// Low is def low[$: P]: P[PLowExp] = P(P(PLowKeyword) ~ "(" ~ exp ~ ")").map { case (_, e) => PLowExp(e)(_) }.pos.
func (x *SIFPlugin) Low() fastparse.P[*PLowExp] {
	b := x.fp.Base()
	return b.pos(fastparse.Map(fastparse.Def("low", func() fastparse.P[rt.Tuple4[*PReserved, fastparse.Unit, PExp, fastparse.Unit]] {
		return fpSeq4(fastparse.Def("low", func() fastparse.P[*PReserved] { return b.reservedKw(PLowKeyword) }), fastparse.Lit("("), b.Exp(), fastparse.Lit(")"))
	}), func(t rt.Tuple4[*PReserved, fastparse.Unit, PExp, fastparse.Unit]) PosFunc[*PLowExp] {
		return func(pos Pos) *PLowExp { return NewPLowExp(t.F3, pos) }
	}))
}

// Rel is def rel[$: P]: P[PRelExp] = P(P(PRelKeyword) ~ "(" ~ exp ~ "," ~ integer ~ ")").map { case (_, e, i) => PRelExp(e, i)(_) }.pos.
func (x *SIFPlugin) Rel() fastparse.P[*PRelExp] {
	b := x.fp.Base()
	type args = rt.Tuple5[fastparse.Unit, PExp, fastparse.Unit, *PIntLit, fastparse.Unit]
	return b.pos(fastparse.Map(fastparse.Def("rel", func() fastparse.P[rt.Tuple2[*PReserved, args]] {
		return fastparse.Seq2(fastparse.Def("rel", func() fastparse.P[*PReserved] { return b.reservedKw(PRelKeyword) }), fpSeq5(fastparse.Lit("("), b.Exp(), fastparse.Lit(","), b.Integer(), fastparse.Lit(")")))
	}), func(t rt.Tuple2[*PReserved, args]) PosFunc[*PRelExp] {
		return func(pos Pos) *PRelExp { return NewPRelExp(t.F2.F2, t.F2.F4, pos) }
	}))
}

// LowEvent is def lowEvent[$: P]: P[PLowEventExp] = P(P(PLowEventKeyword)).map { case (_) => PLowEventExp()(_) }.pos.
func (x *SIFPlugin) LowEvent() fastparse.P[*PLowEventExp] {
	b := x.fp.Base()
	return b.pos(fastparse.Map(fastparse.Def("lowEvent", func() fastparse.P[*PReserved] {
		return fastparse.Def("lowEvent", func() fastparse.P[*PReserved] { return b.reservedKw(PLowEventKeyword) })
	}), func(_ *PReserved) PosFunc[*PLowEventExp] {
		return func(pos Pos) *PLowEventExp { return NewPLowEventExp(pos) }
	}))
}

// BeforeParse is override def beforeParse(input: String, isImported: Boolean): String.
func (x *SIFPlugin) BeforeParse(input string, isImported bool) string {
	x.fp.ParserExtension().AddNewKeywords(rt.SetOf[PKeyword](PLowKeyword, PLowEventKeyword, PRelKeyword))
	x.fp.ParserExtension().AddNewExpAtEnd(fastparse.Map(x.Low(), func(e *PLowExp) PExp { return e }))
	x.fp.ParserExtension().AddNewExpAtEnd(fastparse.Map(x.Rel(), func(e *PRelExp) PExp { return e }))
	x.fp.ParserExtension().AddNewExpAtEnd(fastparse.Map(x.LowEvent(), func(e *PLowEventExp) PExp { return e }))
	return input
}

// BeforeVerify is override def beforeVerify(input: Program): Program.
func (x *SIFPlugin) BeforeVerify(input *Program) *Program {
	ConfigObj.SetReportError(x.ReportError)
	return SIFExtendedTransformerObj.Transform(input, false)
}
