// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Silicon src/main/scala/extensions/TryBlockParserPlugin.scala

package silicon

import (
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// TryBlockParserPlugin is class TryBlockParserPlugin(fp: FastParser)
// extends SilverPlugin with ParserPluginTemplate.
type TryBlockParserPlugin struct {
	silver.SilverPluginBase
	silver.ParserPluginTemplateBase
	fp *silver.FastParser
}

func NewTryBlockParserPlugin(fp *silver.FastParser) *TryBlockParserPlugin {
	x := &TryBlockParserPlugin{fp: fp}
	x.InitSelf(x)
	return x
}

// TryBlock is
// def tryBlock[$: P]: P[PTryBlock] = P((P(PTryKeyword) ~ stmtBlock()) map (PTryBlock.apply _).tupled).pos
func (p *TryBlockParserPlugin) TryBlock() fastparse.P[*PTryBlock] {
	return func(ctx *fastparse.Ctx) (*PTryBlock, bool) {
		lineCol, file := p.fp.LineCol(), p.fp.File_()
		return silver.NewPositionParsing(func() fastparse.P[silver.PosFunc[*PTryBlock]] {
			return fastparse.Map(fastparse.Def("tryBlock", func() fastparse.P[rt.Tuple2[*silver.PReserved, *silver.PSeqn]] {
				return fastparse.Seq2(silver.FastParserCompanion.ReservedKw(PTryKeyword, lineCol, file), p.fp.StmtBlock(true))
			}), func(t rt.Tuple2[*silver.PReserved, *silver.PSeqn]) silver.PosFunc[*PTryBlock] {
				return func(pos silver.Pos) *PTryBlock { return NewPTryBlock(t.F1, t.F2, pos) }
			})
		}).Pos(lineCol, file)(ctx)
	}
}

func (p *TryBlockParserPlugin) BeforeParse(input string, isImported bool) string {
	p.fp.ParserExtension().AddNewKeywords(rt.SetOf[silver.PKeyword](PTryKeyword))
	p.fp.ParserExtension().AddNewStmtAtEnd(fastparse.Map(p.TryBlock(), func(s *PTryBlock) silver.PStmt { return s }))
	return input
}
