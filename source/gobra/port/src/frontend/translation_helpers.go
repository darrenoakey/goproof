// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/TranslationHelpers.scala.
package frontend

import (
	ast "gobra-direct/ast/frontend"
	antlr "gobra-direct/frontend/antlr"
)

func gobraLiteralName(token int) string {
	antlr.GobraParserInit()
	return antlr.GobraParserParserStaticData.LiteralNames[token]
}

var BinOp = map[string]func(left, right ast.PExpression) ast.PExpression{
	gobraLiteralName(antlr.GobraParserEQUALS):       func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PEquals{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserNOT_EQUALS):   func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PUnequals{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserGHOST_EQUALS): func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PGhostEquals{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserGHOST_NOT_EQUALS): func(left, right ast.PExpression) ast.PExpression {
		return ast.Init(&ast.PGhostUnequals{Left: left, Right: right})
	},
	gobraLiteralName(antlr.GobraParserLESS):              func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PLess{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserLESS_OR_EQUALS):    func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PAtMost{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserGREATER):           func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PGreater{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserGREATER_OR_EQUALS): func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PAtLeast{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserPLUS):              func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PAdd{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserMINUS):             func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PSub{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserOR):                func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PBitOr{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserCARET):             func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PBitXor{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserPLUS_PLUS): func(left, right ast.PExpression) ast.PExpression {
		return ast.Init(&ast.PSequenceAppend{Left: left, Right: right})
	},
	gobraLiteralName(antlr.GobraParserWAND):         func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PMagicWand{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserSTAR):         func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PMul{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserDIV):          func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PDiv{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserMOD):          func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PMod{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserLSHIFT):       func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PShiftLeft{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserRSHIFT):       func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PShiftRight{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserAMPERSAND):    func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PBitAnd{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserBIT_CLEAR):    func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PBitClear{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserELEM):         func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PElem{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserMULTI):        func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PMultiplicity{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserSUBSET):       func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PSubset{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserUNION):        func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PUnion{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserINTERSECTION): func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PIntersection{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserSETMINUS):     func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PSetMinus{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserLOGICAL_AND):  func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PAnd{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserLOGICAL_OR):   func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.POr{Left: left, Right: right}) },
	gobraLiteralName(antlr.GobraParserIMPLIES):      func(left, right ast.PExpression) ast.PExpression { return ast.Init(&ast.PImplication{Left: left, Right: right}) },
}
var UnaryOp = map[string]func(operand ast.PExpression) ast.PExpression{
	gobraLiteralName(antlr.GobraParserCAP):         func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PCapacity{Exp: operand}) },
	gobraLiteralName(antlr.GobraParserLEN):         func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PLength{Exp: operand}) },
	gobraLiteralName(antlr.GobraParserDOM):         func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PMapKeys{Exp: operand}) },
	gobraLiteralName(antlr.GobraParserRANGE):       func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PMapValues{Exp: operand}) },
	gobraLiteralName(antlr.GobraParserEXCLAMATION): func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PNegation{Operand: operand}) },
	gobraLiteralName(antlr.GobraParserCARET):       func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PBitNegation{Operand: operand}) },
	gobraLiteralName(antlr.GobraParserSTAR):        func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PDeref{Base: operand}) },
	gobraLiteralName(antlr.GobraParserAMPERSAND):   func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PReference{Operand: operand}) },
	gobraLiteralName(antlr.GobraParserRECEIVE):     func(operand ast.PExpression) ast.PExpression { return ast.Init(&ast.PReceive{Operand: operand}) },
}
