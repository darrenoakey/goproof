// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/InformativeErrorListener.scala
// Revision: baa53cceb32035d0edf36bad9f132a92a16d8d06
// Source blob: e8109011a7ece8323355616d259be5ec363c4793
package frontend

import (
	"regexp"
	"strconv"
	"strings"
	"unicode/utf16"

	"github.com/antlr4-go/antlr/v4"
	gobra "gobra-direct/frontend/antlr"
	"gobra-direct/reporting"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// InformativeErrorListener collects lexer and parser errors in the shared list.
type InformativeErrorListener struct {
	*antlr.DefaultErrorListener
	Messages *[]*reporting.ParserError
	Source Source
}

func NewInformativeErrorListener(messages *[]*reporting.ParserError, source Source) *InformativeErrorListener {
	return &InformativeErrorListener{
		DefaultErrorListener: antlr.NewDefaultErrorListener(),
		Messages: messages,
		Source: source,
	}
}

// The order of the token declarations in GobraLexer.g4 defines this range.
const (
	firstGobraReservedToken = gobra.GobraParserTRUE
	lastGobraReservedToken = gobra.GobraParserREL
)

type informativeErrorContext struct {
	recognizer antlr.Recognizer
	offendingSymbol antlr.Token
	line, column int
	msg string
}

func (l *InformativeErrorListener) SyntaxError(recognizer antlr.Recognizer, offendingSymbol any, line, column int, msg string, e antlr.RecognitionException) {
	context := informativeErrorContext{recognizer: recognizer, line: line, column: column, msg: msg}
	var diagnostic informativeErrorType
	switch r := recognizer.(type) {
	case antlr.Lexer:
		// Lexer errors retain the incoming message and have no offending token.
		diagnostic = informativeDefaultError(context)
	case antlr.Parser:
		if offendingSymbol != nil {
			context.offendingSymbol = offendingSymbol.(antlr.Token)
		}
		diagnostic = analyzeInformativeParserError(context, r, e)
	default:
		panic(rt.NewMatchError(recognizer))
	}

	var pos *vpr.SourcePosition
	switch l.Source.(type) {
	case FileSource, *FileSource, FromFileSource, *FromFileSource:
		pos = vpr.SourcePositionObj.Apply((TransformableSource{l.Source}).ToPath(), context.line, context.column)
	}
	*l.Messages = append(*l.Messages, reporting.NewParserError(diagnostic.full(), pos))
}

// Scala Regex's extractor matches the whole message. Java's dot excludes
// CR, LF, NEL, LS and PS (but not every Unicode whitespace character).
var (
	informativeExtraneous = regexp.MustCompile(`\Aextraneous[^\r\n\x{0085}\x{2028}\x{2029}]*\z`)
	informativeMissing = regexp.MustCompile(`\Amissing[^\r\n\x{0085}\x{2028}\x{2029}]*\z`)
	informativeLineBreak = regexp.MustCompile(`\r?\n`)
)

func analyzeInformativeParserError(context informativeErrorContext, parser antlr.Parser, e antlr.RecognitionException) informativeErrorType {
	switch exception := e.(type) {
	case *antlr.FailedPredicateException:
		return analyzeInformativeFailedPredicate(context, parser)
	case *antlr.InputMisMatchException:
		return analyzeInformativeInputMismatch(context, parser)
	case *antlr.NoViableAltException:
		return analyzeInformativeNoViable(context, parser, exception)
	case nil:
		switch {
		case informativeExtraneous.MatchString(context.msg):
			return analyzeInformativeExtraneous(context, parser)
		case informativeMissing.MatchString(context.msg):
			return informativeDefaultError(context)
		default:
			// The source's null-exception message match has no default case.
			// MatchError uses the Scala input class, not the Go string type name.
			failure := rt.NewMatchError(context.msg)
			failure.Msg = context.msg + " (of class java.lang.String)"
			panic(failure)
		}
	default:
		return informativeDefaultError(context)
	}
}

func analyzeInformativeFailedPredicate(context informativeErrorContext, parser antlr.Parser) informativeErrorType {
	if _, eosRule := parser.GetParserRuleContext().(*gobra.EosContext); !eosRule {
		return informativeDefaultError(context)
	}
	switch context.offendingSymbol.GetTokenType() {
	case gobra.GobraParserDECLARE_ASSIGN:
		return informativeGotAssign(context)
	case gobra.GobraParserIN:
		return informativeErrorType{context: context, msg: "Unexpected 'in' encountered. Did you mean to use 'elem' denoting ghost collection membership?"}
	default:
		return informativeErrorType{context: context, msg: "Could not finish parsing the line."}
	}
}

func informativeInCapSlice(ctx antlr.ParserRuleContext) bool {
	// Scala ExpressionContext also matches all labelled expression
	// subclasses. ANTLR-Go represents those by embedded contexts.
	expr, ok := ctx.(gobra.IExpressionContext)
	if !ok {
		return false
	}
	_, ok = expr.GetParent().(*gobra.CapSliceArgumentContext)
	return ok
}

func analyzeInformativeExtraneous(context informativeErrorContext, parser antlr.Parser) informativeErrorType {
	tokenType := context.offendingSymbol.GetTokenType()
	ctx := parser.GetParserRuleContext()
	switch tokenType {
	case gobra.GobraParserDECLARE_ASSIGN:
		if _, typeSpec := ctx.(*gobra.TypeSpecContext); typeSpec {
			return informativeGotAssign(context)
		}
	case gobra.GobraParserR_BRACKET:
		if informativeInCapSlice(ctx) {
			return informativeSliceMissingIndex(context, 3)
		}
	}
	text := context.offendingSymbol.GetText()
	ruleNames := parser.GetRuleNames()
	index := parser.GetParserRuleContext().GetRuleIndex()
	return informativeErrorType{
		context: context,
		msg: "extraneous " + text + " in " + ruleNames[index],
	}
}

func analyzeInformativeInputMismatch(context informativeErrorContext, parser antlr.Parser) informativeErrorType {
	tokenType := context.offendingSymbol.GetTokenType()
	ctx := parser.GetParserRuleContext()
	switch tokenType {
	case antlr.TokenEOF:
		return informativeDefaultMismatch(context, parser)
	case gobra.GobraParserDECLARE_ASSIGN:
		return informativeGotAssign(context)
	case gobra.GobraParserR_BRACKET:
		if informativeInCapSlice(ctx) {
			return informativeSliceMissingIndex(context, 3)
		}
	}
	return informativeDefaultMismatch(context, parser)
}

func analyzeInformativeNoViable(context informativeErrorContext, parser antlr.Parser, e *antlr.NoViableAltException) informativeErrorType {
	ctx := parser.GetParserRuleContext()
	switch ctx.(type) {
	case *gobra.Slice_Context:
		return informativeSliceMissingIndex(context, 0)
	case *gobra.VarSpecContext, *gobra.Type_Context:
		if context.offendingSymbol.GetTokenType() == gobra.GobraParserDECLARE_ASSIGN {
			return informativeGotAssign(context)
		}
	case *gobra.EosContext:
		if parser.GetTokenStream().LT(2).GetTokenType() == gobra.GobraParserDECLARE_ASSIGN {
			context.offendingSymbol = parser.GetTokenStream().LT(2)
			return informativeGotAssign(context)
		}
		return informativeDefaultNoViable(context, e)
	case gobra.IExpressionContext:
		if informativeInCapSlice(ctx) {
			return informativeSliceMissingIndex(context, 3)
		}
	}
	tokenType := context.offendingSymbol.GetTokenType()
	if firstGobraReservedToken <= tokenType && tokenType <= lastGobraReservedToken {
		return informativeErrorType{context: context, msg: "Unexpected reserved word " + context.offendingSymbol.GetText() + "."}
	}
	return informativeDefaultNoViable(context, e)
}

func (l *InformativeErrorListener) GetRuleDisplay(index int) string {
	return informativeRuleDisplay(index)
}

func informativeRuleDisplay(index int) string {
	// Scala's Map{ ... } passes one block argument. Only the last pair in
	// that block is returned; the other rules use the generated names.
	if index == gobra.GobraParserRULE_blockWithBodyParameterInfo {
		return "block"
	}
	gobra.GobraParserInit()
	return gobra.GobraParserParserStaticData.RuleNames[index]
}

func (l *InformativeErrorListener) GetTokenDisplay(token antlr.Token) string {
	return informativeTokenDisplay(token)
}

func informativeTokenDisplay(token antlr.Token) string {
	text := token.GetText()
	if text == "\n" {
		return "end of line"
	}
	return text
}

type informativeErrorType struct {
	context informativeErrorContext
	msg string
	underlineFrom antlr.Token
	bare bool
}

func (e informativeErrorType) expected() *antlr.IntervalSet {
	if _, lexer := e.context.recognizer.(antlr.Lexer); lexer {
		return antlr.NewIntervalSet()
	}
	return e.context.recognizer.(antlr.Parser).GetExpectedTokens()
}

func (e informativeErrorType) underlined() string {
	context := e.context
	if e.underlineFrom != nil {
		context.offendingSymbol = e.underlineFrom
	}
	return underlineInformativeError(context, e.underlineFrom != nil)
}

func (e informativeErrorType) full() string {
	if e.bare {
		return e.msg
	}
	return e.msg + "\n" + e.underlined()
}

func underlineInformativeError(context informativeErrorContext, restOfTheLine bool) string {
	token := context.offendingSymbol
	if token == nil {
		return ""
	}
	tokens := context.recognizer.(antlr.Parser).GetTokenStream()
	input := tokens.GetTokenSource().GetInputStream()
	lines := informativeLineBreak.Split(input.GetText(0, input.Size()-1), -1)
	message := lines[token.GetLine()-1]
	start := token.GetColumn()
	stop := 0
	if restOfTheLine {
		stop = len(utf16.Encode([]rune(message)))
	} else {
		stop = start + len(utf16.Encode([]rune(token.GetText())))
	}
	message += "\n" + strings.Repeat(" ", max(0, start))
	if start >= 0 && stop >= 0 {
		message += strings.Repeat("^", max(0, stop-start))
	}
	return message + "\n"
}

func informativeDefaultError(context informativeErrorContext) informativeErrorType {
	return informativeErrorType{context: context, msg: context.msg}
}

func informativeDefaultMismatch(context informativeErrorContext, parser antlr.Parser) informativeErrorType {
	msg := "unexpected " + informativeTokenDisplay(context.offendingSymbol)
	if context.offendingSymbol == parser.GetParserRuleContext().GetStart() {
		ruleNames := parser.GetRuleNames()
		index := parser.GetParserRuleContext().GetRuleIndex()
		msg += ", expecting " + ruleNames[index]
	} else {
		index := parser.GetParserRuleContext().GetRuleIndex()
		msg += " in " + informativeRuleDisplay(index) + ", expecting " + informativeExpectedTokenDisplay(parser.GetExpectedTokens())
	}
	return informativeErrorType{context: context, msg: msg}
}

// Render IntervalSet.toString(GobraParser.VOCABULARY), including the numeric
// name used by Java's vocabulary when neither generated name exists.
func informativeExpectedTokenDisplay(tokens *antlr.IntervalSet) string {
	gobra.GobraParserInit()
	literals := gobra.GobraParserParserStaticData.LiteralNames
	symbols := gobra.GobraParserParserStaticData.SymbolicNames
	var names []string
	for _, interval := range tokens.GetIntervals() {
		for i := interval.Start; i < interval.Stop; i++ {
			switch {
			case i == antlr.TokenEOF:
				names = append(names, "<EOF>")
			case i == antlr.TokenEpsilon:
				names = append(names, "<EPSILON>")
			case i >= 0 && i < len(literals) && literals[i] != "":
				names = append(names, literals[i])
			case i >= 0 && i < len(symbols) && symbols[i] != "":
				names = append(names, symbols[i])
			default:
				names = append(names, strconv.Itoa(i))
			}
		}
	}
	if len(names) == 1 {
		return names[0]
	}
	return "{" + strings.Join(names, ", ") + "}"
}

func informativeDefaultNoViable(context informativeErrorContext, e *antlr.NoViableAltException) informativeErrorType {
	// ANTLR Go v4.13.1 does not expose NoViableAltException.startToken.
	// AdaptivePredict rewinds its token stream to the decision start before the
	// generated rule reports the error. Direct grammar decisions construct the
	// exception with a nil start token, which ANTLR sets to the current token.
	// Read that position now, while the syntax-error callback is synchronous.
	start := e.GetInputStream().(antlr.TokenStream).LT(1)
	return informativeErrorType{context: context, msg: context.msg, underlineFrom: start}
}

func informativeGotAssign(context informativeErrorContext) informativeErrorType {
	return informativeErrorType{context: context, msg: "Unexpected ':=', did you mean '='?"}
}

func informativeSliceMissingIndex(context informativeErrorContext, index int) informativeErrorType {
	part := "2nd and 3rd are"
	switch index {
	case 2:
		part = "2nd is"
	case 3:
		part = "3rd is"
	}
	return informativeErrorType{context: context, msg: "Wrong syntax inside slice type. In a 3-index slice, the " + part + " required."}
}

func informativeRangeNoSpaces(context informativeErrorContext, _ string) informativeErrorType {
	return informativeErrorType{context: context, msg: "Missing spaces"}
}

func informativeEOFError(context informativeErrorContext) informativeErrorType {
	return informativeErrorType{context: context, msg: "Unexpectedly reached end of file.", bare: true}
}
