// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/ParseTreeTranslator.scala,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 (blob 4d6ea14a51566011c0507a323f2d53b8be4f549f).
package frontend

import (
	"fmt"
	"math/big"
	"reflect"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"unicode/utf16"

	"github.com/antlr4-go/antlr/v4"

	ast "gobra-direct/ast/frontend"
	gobra "gobra-direct/frontend/antlr"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// ParseTreeTranslator translates ANTLR parse trees to the frontend AST.
//
// It implements every GobraParserVisitor method itself: Go embedding has no virtual dispatch,
// so the generated base visitor would never reach the VisitChildren defined here.
//
// Scala also positions some Options, tuple objects, and Vectors. The
// admitted retained Options and body Tuple2 use their actual weak identity;
// legacy native slices and other value-only carriers remain unresolved.
type ParseTreeTranslator struct {
	pom      *ast.PositionManager
	source   Source
	specOnly bool
	// lineStarts caches the UTF-16 offsets of all lines, as Kiama's Source does: every visited
	// tree is positioned.
	lineStarts []int

	Warnings []*TranslationWarning
	rewriter PRewriter

	idnDef     ptIdn[*ast.PIdnDef]
	idnDefLike ptIdn[ast.PDefLikeId]
	idnUnk     ptIdn[*ast.PIdnUnk]
	idnUnkLike ptIdn[ast.PUnkLikeId]
	idnUse     ptIdn[*ast.PIdnUse]
	idnUseLike ptIdn[ast.PUseLikeId]
	// goIdnDef may only be used where Go allows the blank identifier, but Gobra doesn't. It
	// generates a unique identifier starting with "_" to not overlap any other identifiers.
	goIdnDef ptIdn[*ast.PIdnDef]
}

var _ gobra.GobraParserVisitor = (*ParseTreeTranslator)(nil)

// NewParseTreeTranslator creates a translator that positions nodes of source in pom.
func NewParseTreeTranslator(pom *ast.PositionManager, source Source, specOnly bool) *ParseTreeTranslator {
	t := &ParseTreeTranslator{pom: pom, source: source, specOnly: specOnly, rewriter: PRewriter{Positions: pom.Positions}}
	t.lineStarts = []int{0}
	for i, char := range utf16.Encode([]rune(source.SourceContent())) {
		if char == '\n' {
			t.lineStarts = append(t.lineStarts, i+1)
		}
	}
	newDef := func(name string) *ast.PIdnDef { return &ast.PIdnDef{Name: name} }
	newUnk := func(name string) *ast.PIdnUnk { return &ast.PIdnUnk{Name: name} }
	newUse := func(name string) *ast.PIdnUse { return &ast.PIdnUse{Name: name} }
	wildcard := func(term antlr.TerminalNode) *ast.PWildcard { return ptAt(t, &ast.PWildcard{}, term) }

	t.idnDef = ptIdn[*ast.PIdnDef]{t: t, constructor: newDef}
	t.idnDefLike = ptIdn[ast.PDefLikeId]{t,
		func(name string) ast.PDefLikeId { return newDef(name) },
		func(term antlr.TerminalNode) ast.PDefLikeId { return wildcard(term) }}
	t.idnUnk = ptIdn[*ast.PIdnUnk]{t: t, constructor: newUnk}
	t.idnUnkLike = ptIdn[ast.PUnkLikeId]{t,
		func(name string) ast.PUnkLikeId { return newUnk(name) },
		func(term antlr.TerminalNode) ast.PUnkLikeId { return wildcard(term) }}
	t.idnUse = ptIdn[*ast.PIdnUse]{t: t, constructor: newUse}
	t.idnUseLike = ptIdn[ast.PUseLikeId]{t,
		func(name string) ast.PUseLikeId { return newUse(name) },
		func(term antlr.TerminalNode) ast.PUseLikeId { return wildcard(term) }}
	t.goIdnDef = ptIdn[*ast.PIdnDef]{t, newDef,
		func(term antlr.TerminalNode) *ast.PIdnDef { return ptAt(t, ptUniqueWildcard(newDef, term), term) }}
	return t
}

// Translate translates a whole rule. The caller asserts the node type the rule produces.
func (t *ParseTreeTranslator) Translate(tree antlr.ParserRuleContext) any { return t.Visit(tree) }

// Intermediate visitor results, which Scala represents by tuples and local case classes.
type (
	ptBody      = *ast.SourceBodyPair
	ptSignature struct {
		args   ast.SourceParameterVector
		result *ast.PResult
	}
	ptFunction struct {
		id *ast.PIdnDef
		ptSignature
		body ast.SourceAstOption[ptBody]
	}
	ptMethod struct {
		ptFunction
		receiver ast.PReceiver
	}
	ptClosure struct {
		id ast.SourceAstOption[*ast.PIdnDef]
		ptSignature
		body ast.SourceAstOption[ptBody]
	}
	// ptClosureSpecSignature is completed by VisitSpecMember.
	ptClosureSpecSignature struct {
		id *ast.PIdnDef
		ptSignature
	}
	ptAdtFieldDecl struct {
		vars []*ast.PIdnDef
		typ  ast.PType
	}
	ptAddressableIdn struct {
		id          antlr.TerminalNode
		addressable bool
	}
	ptAddressableIdns struct {
		ids         []antlr.TerminalNode
		addressable ast.SourceAddressabilityVector
	}
	ptSlice      struct{ low, high, cap ast.SourceAstOption[ast.PExpression] }
	ptInvokeArgs struct{ args ast.SourceInvokeArgsVector }
	ptPredArgs   struct {
		args ast.SourcePredArgsVector
	}
	ptUpdates struct {
		upd ast.SourceGhostCollectionUpdateClausesVector
	}
)

//region Partial parsing

func (t *ParseTreeTranslator) VisitTypeOnly(ctx *gobra.TypeOnlyContext) interface{} {
	return ptVisit[ast.PType](t, ctx.Type_())
}

func (t *ParseTreeTranslator) VisitStmtOnly(ctx *gobra.StmtOnlyContext) interface{} {
	return ptVisit[ast.PStatement](t, ctx.Statement())
}

func (t *ParseTreeTranslator) VisitExprOnly(ctx *gobra.ExprOnlyContext) interface{} {
	return ptVisit[ast.PExpression](t, ctx.Expression())
}

//endregion
//region Identifiers

// ptIdn extracts identifier nodes from IDENTIFIER tokens. blank handles blank identifiers; it is
// nil where they are not allowed.
type ptIdn[N ast.PNode] struct {
	t           *ParseTreeTranslator
	constructor func(string) N
	blank       func(antlr.TerminalNode) N
}

func (e ptIdn[N]) unapply(term antlr.TerminalNode) (N, bool) {
	name := term.GetText()
	if name != "_" {
		return ptAt(e.t, e.constructor(name), term), true
	}
	if e.blank != nil {
		return e.blank(term), true
	}
	var none N
	return none, false
}

// get fails if the token doesn't match.
func (e ptIdn[N]) get(term antlr.TerminalNode) N {
	id, ok := e.unapply(term)
	if !ok {
		panic(e.t.failure(term, ""))
	}
	return id
}

func (e ptIdn[N]) list(terms []antlr.TerminalNode) []N {
	ids := make([]N, len(terms))
	for i, term := range terms {
		ids[i] = e.get(term)
	}
	return ids
}

// bind is the extractor pattern for a single identifier.
func (e ptIdn[N]) bind(target *N) func(any) bool {
	return func(v any) bool {
		term, ok := v.(antlr.TerminalNode)
		if ok {
			*target, ok = e.unapply(term)
		}
		return ok
	}
}

// bindList is the extractor pattern for an identifier list.
func (e ptIdn[N]) bindList(target *[]N) func(any) bool {
	return func(v any) bool {
		terms, ok := v.([]antlr.TerminalNode)
		if ok {
			*target = e.list(terms)
		}
		return ok
	}
}

func ptUniqueWildcard[N any](constructor func(string) N, term antlr.TerminalNode) N {
	return constructor("_" + strconv.Itoa(term.GetSymbol().GetTokenIndex()))
}

//endregion
//region Basic Literals

var (
	ptOctal = regexp.MustCompile(`^0[oO]?([0-7_]+)$`)
	ptHex   = regexp.MustCompile(`^0[xX]([0-9A-Fa-f_]+)$`)
	ptBin   = regexp.MustCompile(`^0[bB]([01_]+)$`)
	ptDec   = regexp.MustCompile(`^([0-9_]+)$`)
	// Java's `.` excludes all of these line terminators.
	ptRuneChar  = regexp.MustCompile(`^'([^\n\r\x{85}\x{2028}\x{2029}]*)'$`)
	ptBigU      = regexp.MustCompile(`^\\U([0-9a-fA-F]{8})$`)
	ptHexByte   = regexp.MustCompile(`^\\x([0-9a-fA-F]{2})$`)
	ptOctalByte = regexp.MustCompile(`^\\([0-7]{3})$`)
)

// ptNumberFormatError is the java.lang.NumberFormatException thrown for digits that BigInteger
// rejects. That includes the digit separators, which the patterns above let through.
type ptNumberFormatError struct{ text string }

func (e *ptNumberFormatError) Error() string { return `For input string: "` + e.text + `"` }

// VisitInteger supports octal, hex, binary, decimal and single char or little-u runes.
// (For example 'a', '本', '\t', '\u12e4')
func (t *ParseTreeTranslator) VisitInteger(ctx *gobra.IntegerContext) interface{} {
	text := t.VisitChildren(ctx).(string)
	literal := func(digits string, base util.NumBase) *ast.PIntLit {
		value, ok := new(big.Int).SetString(digits, base.Base())
		if !ok {
			panic(&ptNumberFormatError{digits})
		}
		return ptAt(t, &ast.PIntLit{Lit: value, Base: base}, ctx)
	}
	if m := ptOctal.FindStringSubmatch(text); m != nil {
		return literal(m[1], util.Octal)
	}
	if m := ptHex.FindStringSubmatch(text); m != nil {
		return literal(m[1], util.Hexadecimal)
	}
	if m := ptBin.FindStringSubmatch(text); m != nil {
		return literal(m[1], util.Binary)
	}
	if m := ptDec.FindStringSubmatch(text); m != nil {
		return literal(m[1], util.Decimal)
	}
	m := ptRuneChar.FindStringSubmatch(text)
	if m == nil {
		panic(t.failure(ctx, "This literal is not supported yet"))
	}
	char := m[1]
	if m := ptBigU.FindStringSubmatch(char); m != nil {
		return literal(m[1], util.Hexadecimal)
	}
	if m := ptHexByte.FindStringSubmatch(char); m != nil {
		return literal(m[1], util.Hexadecimal)
	}
	if m := ptOctalByte.FindStringSubmatch(char); m != nil {
		return literal(m[1], util.Octal)
	}
	// Single rune char
	codePoints, err := ptProcessEscapes(char)
	if err != nil {
		panic(ptViolation("Rune literal should not have been parsed: " + err.Error()))
	}
	if len(codePoints) != 1 {
		panic(ptMatchError(codePoints))
	}
	return ptAt(t, &ast.PIntLit{Lit: big.NewInt(int64(codePoints[0])), Base: util.Decimal}, ctx)
}

// ptProcessEscapes is StringContext.processEscapes(text).codePoints(). It returns code points
// instead of a string because '\ud800' denotes an unpaired surrogate, which Go strings cannot hold.
// Scala supports neither \a nor \v.
func ptProcessEscapes(text string) ([]rune, error) {
	chars := utf16.Encode([]rune(text))
	var out []uint16
	for i := 0; i < len(chars); i++ {
		if chars[i] != '\\' {
			out = append(out, chars[i])
			continue
		}
		invalid := func() error {
			problem := "at terminal"
			if i+1 < len(chars) {
				problem = `'\` + string(utf16.Decode(chars[i+1:i+2])) + `' not one of [\b, \t, \n, \f, \r, \\, \", \', \uxxxx] at`
			}
			return fmt.Errorf(`scala.StringContext$InvalidEscapeException: invalid escape %s index %d in "%s". Use \\ for literal \.`, problem, i, text)
		}
		if i+1 == len(chars) {
			return nil, invalid()
		}
		switch chars[i+1] {
		case 'b':
			out = append(out, '\b')
		case 't':
			out = append(out, '\t')
		case 'n':
			out = append(out, '\n')
		case 'f':
			out = append(out, '\f')
		case 'r':
			out = append(out, '\r')
		case '"', '\'', '\\':
			out = append(out, chars[i+1])
		case 'u':
			// The lexer only admits \u followed by exactly four hex digits.
			if i+6 > len(chars) {
				return nil, invalid()
			}
			unit, err := strconv.ParseUint(string(utf16.Decode(chars[i+2:i+6])), 16, 16)
			if err != nil {
				return nil, invalid()
			}
			out = append(out, uint16(unit))
			i += 4
		default:
			return nil, invalid()
		}
		i++
	}
	var codePoints []rune
	for i := 0; i < len(out); i++ {
		if i+1 < len(out) {
			if r := utf16.DecodeRune(rune(out[i]), rune(out[i+1])); r != '\uFFFD' {
				codePoints = append(codePoints, r)
				i++
				continue
			}
		}
		codePoints = append(codePoints, rune(out[i]))
	}
	return codePoints, nil
}

func (t *ParseTreeTranslator) visitFloat(node antlr.TerminalNode) ast.PBasicLiteral {
	literal, failed := ast.ParseSourceFloatLiteral(node.GetText())
	if failed != nil {
		if failed.HexOverflow {
			panic(t.failure(node, "Gobra only supports hex floats in the float64 range"))
		}
		panic(&ptNumberFormatError{failed.Text})
	}
	return ptAt(t, literal, node)
}

// scalaDoubleDecimal is the finite parser-facing entry to the exact JDK 21
// Double.toString law. Scala BigDecimal(Double) then parses this decimal
// with DECIMAL128; its <=17 significant digits need no rounding.
func scalaDoubleDecimal(value float64) string {
	return jdk21DoubleString(value)
}

// canonicalFloatDecimal is BigDecimal(String).toString for the decimal token
// alphabet supplied by the lexer (and for Java's Double decimal representation).
func canonicalFloatDecimal(text string) (string, bool) {
	return ast.CanonicalParsedFloatDecimal(text)
}

func (t *ParseTreeTranslator) VisitString_(ctx *gobra.String_Context) interface{} {
	token := t.VisitChildren(ctx).(string)
	// Remove the delimiters
	content := token[1 : len(token)-1]
	if ctx.RAW_STRING_LIT() != nil {
		return ptAt(t, &ast.PStringLit{Lit: util.GoStringFromRawLiteral(content)}, ctx)
	}
	value, err := util.GoStringFromInterpretedLiteral(content)
	if err != nil {
		panic(t.failure(ctx, err.Error()))
	}
	return ptAt(t, &ast.PStringLit{Lit: value}, ctx)
}

//endregion
//region Types

func (t *ParseTreeTranslator) VisitTypeName(ctx *gobra.TypeNameContext) interface{} {
	res := t.VisitChildren(ctx)
	var id *ast.PIdnUse
	if t.idnUse.bind(&id)(res) {
		return t.visitTypeIdentifier(id) // replace with `PNamedOperand(id)` when arrays etc. of custom types are supported
	}
	if qualified, ok := res.(*ast.PDot); ok {
		return qualified
	}
	panic(t.unexpected(ctx))
}

func (t *ParseTreeTranslator) VisitQualifiedIdent(ctx *gobra.QualifiedIdentContext) interface{} {
	var base, id *ast.PIdnUse
	if ptMatch(t.VisitChildren(ctx), t.idnUse.bind(&base), ".", t.idnUse.bind(&id)) {
		return ptAt(t, ast.NewPDot(ptAtNode(t, ast.NewPNamedOperand(base), base), id), ctx)
	}
	panic(t.unexpected(ctx))
}

func (t *ParseTreeTranslator) visitTypeIdentifier(typ *ast.PIdnUse) ast.PUnqualifiedTypeName {
	var res ast.PUnqualifiedTypeName
	switch typ.Name {
	case "perm":
		res = &ast.PPermissionType{}
	case "integer":
		res = &ast.PIntegerGhostType{}
	case "int":
		res = &ast.PIntType{}
	case "int8":
		res = &ast.PInt8Type{}
	case "int16":
		res = &ast.PInt16Type{}
	case "int32":
		res = &ast.PInt32Type{}
	case "int64":
		res = &ast.PInt64Type{}
	case "uint":
		res = &ast.PUIntType{}
	case "byte":
		res = &ast.PByte{}
	case "uint8":
		res = &ast.PUInt8Type{}
	case "uint16":
		res = &ast.PUInt16Type{}
	case "uint32":
		res = &ast.PUInt32Type{}
	case "uint64":
		res = &ast.PUInt64Type{}
	case "uintptr":
		res = &ast.PUIntPtr{}
	case "float32":
		res = &ast.PFloat32{}
	case "float64":
		res = &ast.PFloat64{}
	case "bool":
		res = &ast.PBoolType{}
	case "string":
		res = &ast.PStringType{}
	case "rune":
		res = &ast.PRune{}
	default:
		res = ast.NewPNamedOperand(typ)
	}
	return ptAtNode(t, res, typ)
}

func (t *ParseTreeTranslator) VisitArrayType(ctx *gobra.ArrayTypeContext) interface{} {
	var length ast.PExpression
	var elem ast.PType
	if ptMatch(t.VisitChildren(ctx), "[", ptBind(&length), "]", ptBind(&elem)) {
		return ast.Init(&ast.PArrayType{Len: length, Elem: elem})
	}
	panic(t.unexpected(ctx))
}

func (t *ParseTreeTranslator) VisitImplicitArray(ctx *gobra.ImplicitArrayContext) interface{} {
	res := t.VisitChildren(ctx)
	var elem ast.PType
	if ptMatch(res, "[", "...", "]", ptBind(&elem)) {
		return ast.Init(&ast.PImplicitSizeArrayType{Elem: elem})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitSliceType(ctx *gobra.SliceTypeContext) interface{} {
	var typ ast.PType
	if ptMatch(t.VisitChildren(ctx), "[", "]", ptBind(&typ)) {
		return ast.Init(&ast.PSliceType{Elem: typ})
	}
	panic(t.unexpected(ctx))
}

func (t *ParseTreeTranslator) VisitStructType(ctx *gobra.StructTypeContext) interface{} {
	return ptAt(t, &ast.PStructType{Clauses: ast.NewSourceStructClausesVectorFromMapped(ptVisitList[ast.PStructClause](t, ctx.AllFieldDecl()))}, ctx)
}

func (t *ParseTreeTranslator) VisitFieldDecl(ctx *gobra.FieldDeclContext) interface{} {
	var actual ast.PActualStructClause
	if ctx.EmbeddedField() != nil {
		et := ptVisit[ast.PEmbeddedType](t, ctx.EmbeddedField())
		actual = ast.Init(ast.NewPEmbeddedDecl(et, ptAtNode(t, &ast.PIdnDef{Name: et.GetName()}, et)))
	} else {
		ids := t.goIdnDef.list(ptIdentifiers(ctx.IdentifierList()))
		actual = ast.Init(&ast.PFieldDecls{Fields: t.fieldDecls(ids, ptVisit[ast.PType](t, ctx.Type_()))})
	}
	if ctx.GHOST() != nil {
		return ptAt(t, &ast.PExplicitGhostStructClause{Actual: actual}, ctx)
	}
	return actual
}

func (t *ParseTreeTranslator) fieldDecls(ids []*ast.PIdnDef, typ ast.PType) ast.SourceFieldDeclsVector {
	fields := make([]*ast.PFieldDecl, len(ids))
	for i, id := range ids {
		fields[i] = ptAtNode(t, &ast.PFieldDecl{Id: id, Typ: ptCopy(t, typ)}, id)
	}
	return ast.NewSourceFieldDeclsVectorFromMapped(fields)
}

func (t *ParseTreeTranslator) VisitEmbeddedField(ctx *gobra.EmbeddedFieldContext) interface{} {
	res := t.VisitChildren(ctx)
	var name ast.PUnqualifiedTypeName
	var dot *ast.PDot
	switch {
	case ptBind(&name)(res):
		return ast.Init(&ast.PEmbeddedName{Typ: name})
	case ptMatch(res, "*", ptBind(&name)):
		return ast.Init(&ast.PEmbeddedPointer{Typ: name})
	case ptBind(&dot)(res) || ptMatch(res, "*", ptBind(&dot)):
		panic(t.failure(ctx, "Imported types are not yet supported as embedded interface names"))
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitPointerType(ctx *gobra.PointerTypeContext) interface{} {
	var typ ast.PType
	if ptMatch(t.VisitChildren(ctx), "*", ptBind(&typ)) {
		return ast.Init(&ast.PDeref{Base: typ})
	}
	panic(t.unexpected(ctx))
}

func (t *ParseTreeTranslator) VisitFunctionType(ctx *gobra.FunctionTypeContext) interface{} {
	res := t.VisitChildren(ctx)
	var sig ptSignature
	if ptMatch(res, "func", ptBind(&sig)) {
		return ast.Init(&ast.PFunctionType{Args: sig.args, Result: sig.result})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitSignature(ctx *gobra.SignatureContext) interface{} {
	params := ptVisit[[][]ast.PParameter](t, ctx.Parameters())
	var result *ast.PResult
	if ctx.Result() != nil {
		result = ptDirect[*ast.PResult](t, ctx.Result())
	} else {
		result = ptAt(t, &ast.PResult{Outs:ast.NewSourceResultOutsVectorFromMapped(nil)}, ctx)
	}
	return ptSignature{ast.NewSourceParameterVectorFromSignatureFlatten(ptFlatten(params)), result}
}

func (t *ParseTreeTranslator) VisitParameters(ctx *gobra.ParametersContext) interface{} {
	params := [][]ast.PParameter{}
	for _, param := range ctx.AllParameterDecl() {
		params = append(params, ptVisit[[]ast.PParameter](t, param))
	}
	return params
}

// parameters visits a parameter list and flattens the parameter groups.
func (t *ParseTreeTranslator) parameters(ctx gobra.IParametersContext) []ast.PParameter {
	return ptFlatten(ptVisit[[][]ast.PParameter](t, ctx))
}

func (t *ParseTreeTranslator) VisitResult(ctx *gobra.ResultContext) interface{} {
	switch res := t.VisitChildren(ctx).(type) {
	case [][]ast.PParameter:
		return ptAt(t, &ast.PResult{Outs: ast.NewSourceResultOutsVectorFromBuilderResult(ptFlatten(res))}, ctx)
	case ast.PType:
		param := ptAtNode(t, &ast.PUnnamedParameter{Typ: res}, res)
		return ptAt(t, &ast.PResult{Outs: ast.NewSourceResultOutsVectorFromMapped([]ast.PParameter{param})}, ctx)
	default:
		panic(ptMatchError(res))
	}
}

// actualParameters translates `identifierList? parameterType`.
func (t *ParseTreeTranslator) actualParameters(res any) ([]ast.PActualParameter, bool) {
	var ids []*ast.PIdnDef
	var typ ast.PType
	if ptMatch(res, t.goIdnDef.bindList(&ids), ptBind(&typ)) {
		params := make([]ast.PActualParameter, len(ids))
		for i, id := range ids {
			params[i] = ptAtNode(t, &ast.PNamedParameter{Id: id, Typ: ptCopy(t, typ)}, id)
		}
		return params, true
	}
	if ptBind(&typ)(res) {
		return []ast.PActualParameter{ptAtNode(t, &ast.PUnnamedParameter{Typ: typ}, typ)}, true
	}
	return nil, false
}

func (t *ParseTreeTranslator) VisitActualParameterDecl(ctx *gobra.ActualParameterDeclContext) interface{} {
	res := t.VisitChildren(ctx)
	actuals, ok := t.actualParameters(res)
	if !ok {
		panic(ptMatchError(res))
	}
	params := make([]ast.PParameter, len(actuals))
	for i, actual := range actuals {
		params[i] = actual
	}
	return params
}

func (t *ParseTreeTranslator) VisitGhostParameterDecl(ctx *gobra.GhostParameterDeclContext) interface{} {
	res := t.VisitChildren(ctx)
	children, ok := res.([]any)
	if !ok || len(children) < 2 || children[0] != "ghost" {
		panic(ptMatchError(res))
	}
	var rest any = children[1:]
	if len(children) == 2 {
		rest = children[1]
	}
	actuals, ok := t.actualParameters(rest)
	if !ok {
		panic(ptMatchError(rest))
	}
	params := make([]ast.PParameter, len(actuals))
	for i, actual := range actuals {
		// The actual parameter has the position of its identifier or, if unnamed, of its type.
		params[i] = ptAtNode(t, &ast.PExplicitGhostParameter{Actual: actual}, actual)
	}
	return params
}

func (t *ParseTreeTranslator) VisitParameterType(ctx *gobra.ParameterTypeContext) interface{} {
	res := t.VisitChildren(ctx)
	var typ ast.PType
	if ptMatch(res, "...", ptBind(&typ)) {
		return ast.Init(&ast.PVariadicType{Elem: typ})
	}
	if ptBind(&typ)(res) {
		return typ
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitInterfaceType(ctx *gobra.InterfaceTypeContext) interface{} {
	methods := ptVisitList[*ast.PMethodSig](t, ctx.AllMethodSpec())
	methodDecls := ast.NewSourceInterfaceMethodSpecsVectorFromMapped(methods)
	if methodDecls.Len()!=0 { sourcebase.DupRangePos(t.pom.Positions,methods[0],methods[len(methods)-1],methodDecls) }
	// The intermediate type-name list is covariantly a PType Vector.
	names := ptVisitList[ast.PTypeName](t, ctx.AllTypeName())
	widened := make([]ast.PType,len(names))
	for i,name:=range names { widened[i]=name }
	typeNames := ast.NewSourcePredTypeArgsVectorFromMapped(widened)
	if typeNames.Len()!=0 { sourcebase.DupRangePos(t.pom.Positions,names[0],names[len(names)-1],typeNames) }
	var embedded []*ast.PInterfaceName
	for _, typ := range typeNames.Values() {
		name:=typ.(ast.PTypeName)
		switch name.(type) {
		case ast.PUnqualifiedTypeName:
			embedded = append(embedded, ptAt(t, &ast.PInterfaceName{Typ: name}, ctx))
		case *ast.PDot:
			panic(t.failure(ctx, "Imported types are not yet supported as embedded fields."))
		default:
			panic(t.failure(ctx, "Interface embeds predeclared type."))
		}
	}
	embeddedVector := ast.NewSourceInterfaceEmbeddedVectorFromMapped(embedded)
	predicates := ptVisitList[*ast.PMPredicateSig](t, ctx.AllPredicateSpec())
	predicateDecls := ast.NewSourceInterfacePredSpecsVectorFromMapped(predicates)
	if predicateDecls.Len()!=0 { sourcebase.DupRangePos(t.pom.Positions,predicates[0],predicates[len(predicates)-1],predicateDecls) }
	return ptAt(t, &ast.PInterfaceType{Embedded: embeddedVector, MethSpecs: methodDecls, PredSpecs: predicateDecls}, ctx)
}

func (t *ParseTreeTranslator) VisitMethodSpec(ctx *gobra.MethodSpecContext) interface{} {
	ghost := ctx.GHOST() != nil
	var spec *ast.PFunctionSpec
	if ctx.Specification() != nil {
		spec = ptDirect[*ast.PFunctionSpec](t, ctx.Specification())
	} else {
		spec = ptAt(t, ast.NewEmptyPFunctionSpec(), ctx)
	}
	// The name of each explicitly specified method must be unique and not blank.
	id := t.idnDef.get(ctx.IDENTIFIER())
	args := ptVisit[[][]ast.PParameter](t, ctx.Parameters())
	result := ptVisitOrElse(t, ctx.Result(), ast.Init(&ast.PResult{Outs:ast.NewSourceResultOutsVectorFromMapped(nil)}))
	return ptAt(t, &ast.PMethodSig{Id: id, Args: ast.NewSourceParameterVectorFromSignatureFlatten(ptFlatten(args)), Result: result, Spec: spec, IsGhost: ghost}, ctx)
}

func (t *ParseTreeTranslator) VisitPredicateSpec(ctx *gobra.PredicateSpecContext) interface{} {
	id := t.idnDef.get(ctx.IDENTIFIER())
	return ptAt(t, &ast.PMPredicateSig{Id: id, Args: ast.NewSourceParameterVectorFromPredicateFlatten(t.parameters(ctx.Parameters()))}, ctx)
}

func (t *ParseTreeTranslator) VisitMapType(ctx *gobra.MapTypeContext) interface{} {
	res := t.VisitChildren(ctx)
	var key, elem ast.PType
	if ptMatch(res, "map", "[", ptBind(&key), "]", ptBind(&elem)) {
		return ptAt(t, &ast.PMapType{Key: key, Elem: elem}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitChannelType(ctx *gobra.ChannelTypeContext) interface{} {
	res := t.VisitChildren(ctx)
	var typ ast.PType
	switch {
	case ptMatch(res, "chan", ptBind(&typ)):
		return ptAt(t, &ast.PBiChannelType{Elem: typ}, ctx)
	case ptMatch(res, "chan", "<-", ptBind(&typ)):
		return ptAt(t, &ast.PSendChannelType{Elem: typ}, ctx)
	case ptMatch(res, "<-", "chan", ptBind(&typ)):
		return ptAt(t, &ast.PRecvChannelType{Elem: typ}, ctx)
	}
	panic(ptMatchError(res))
}

//region Ghost types

func (t *ParseTreeTranslator) VisitSqType(ctx *gobra.SqTypeContext) interface{} {
	res := t.VisitChildren(ctx)
	var kind string
	var typ, values ast.PType
	if ptMatch(res, ptBind(&kind), "[", ptBind(&typ), "]") {
		switch kind {
		case "seq":
			return ptAt(t, &ast.PSequenceType{Elem: typ}, ctx)
		case "set":
			return ptAt(t, &ast.PSetType{Elem: typ}, ctx)
		case "mset":
			return ptAt(t, &ast.PMultisetType{Elem: typ}, ctx)
		case "option":
			return ptAt(t, &ast.POptionType{Elem: typ}, ctx)
		}
		panic(ptMatchError(kind))
	}
	if ptMatch(res, "dict", "[", ptBind(&typ), "]", ptBind(&values)) {
		return ptAt(t, &ast.PMathematicalMapType{Keys: typ, Values: values}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitGhostSliceType(ctx *gobra.GhostSliceTypeContext) interface{} {
	return ptAt(t, &ast.PGhostSliceType{Elem: ptVisit[ast.PType](t, ctx.ElementType().Type_())}, ctx)
}

func (t *ParseTreeTranslator) VisitGhostPointerType(ctx *gobra.GhostPointerTypeContext) interface{} {
	return ptAt(t, &ast.PGhostPointerType{Elem: ptVisit[ast.PType](t, ctx.ElementType().Type_())}, ctx)
}

func (t *ParseTreeTranslator) VisitGhostStructType(ctx *gobra.GhostStructTypeContext) interface{} {
	return ptAt(t, &ast.PExplicitGhostStructType{Actual: ptVisit[*ast.PStructType](t, ctx.StructType())}, ctx)
}

func (t *ParseTreeTranslator) VisitDomainType(ctx *gobra.DomainTypeContext) interface{} {
	var funcs []*ast.PDomainFunction
	var axioms []*ast.PDomainAxiom
	for _, clause := range ctx.AllDomainClause() {
		switch c := clause.Accept(t).(type) {
		case *ast.PDomainFunction:
			funcs = append(funcs, c)
		case *ast.PDomainAxiom:
			axioms = append(axioms, c)
		default:
			panic(ptMatchError(c))
		}
	}
	// partitionMap finalizes the two independent unpositioned builders.
	functionVector := ast.NewSourceDomainFunctionsVectorFromBuilderResult(funcs)
	axiomVector := ast.NewSourceDomainAxiomsVectorFromBuilderResult(axioms)
	return ptAt(t, &ast.PDomainType{Funcs: functionVector, Axioms: axiomVector}, ctx)
}

// VisitDomainClause returns a *PDomainFunction or a *PDomainAxiom, Scala's Either.
func (t *ParseTreeTranslator) VisitDomainClause(ctx *gobra.DomainClauseContext) interface{} {
	res := t.VisitChildren(ctx)
	var id *ast.PIdnDef
	var sig ptSignature
	var expr ast.PExpression
	switch {
	case ptMatch(res, "func", t.idnDef.bind(&id), ptBind(&sig)):
		return ptAt(t, &ast.PDomainFunction{Id: id, Args: sig.args, Result: sig.result}, ctx)
	case ptMatch(res, "axiom", "{", ptBind(&expr), ptAny, "}"):
		return ptAt(t, &ast.PDomainAxiom{Exp: expr}, ctx)
	}
	panic(t.failure(ctx, ""))
}

func (t *ParseTreeTranslator) VisitAdtType(ctx *gobra.AdtTypeContext) interface{} {
	return ptAt(t, &ast.PAdtType{Clauses: ast.NewSourceAdtClausesVectorFromMapped(ptDirectList[*ast.PAdtClause](t, ctx.AllAdtClause()))}, ctx)
}

func (t *ParseTreeTranslator) VisitAdtClause(ctx *gobra.AdtClauseContext) interface{} {
	id, ok := t.idnDef.unapply(ctx.IDENTIFIER())
	if !ok {
		panic("None.get")
	}
	var args []*ast.PFieldDecls
	for idx, field := range ptDirectList[ptAdtFieldDecl](t, ctx.AllAdtFieldDecl()) {
		var fields ast.SourceFieldDeclsVector
		if len(field.vars) == 0 {
			name := ptAtNode(t, &ast.PIdnDef{Name: fmt.Sprintf("_%s_%d", id.Name, idx)}, field.typ)
			fields = ast.NewSourceFieldDeclsVectorFromMapped([]*ast.PFieldDecl{ptAtNode(t, &ast.PFieldDecl{Id: name, Typ: field.typ}, field.typ)})
		} else {
			fields = t.fieldDecls(field.vars, field.typ)
		}
		args = append(args, ptAtNode(t, &ast.PFieldDecls{Fields: fields}, field.typ))
	}
	return ptAt(t, &ast.PAdtClause{Id: id, Args: ast.NewSourceAdtFieldGroupsVectorFromMapped(args)}, ctx)
}

func (t *ParseTreeTranslator) VisitAdtFieldDecl(ctx *gobra.AdtFieldDeclContext) interface{} {
	res := t.VisitChildren(ctx)
	var ids []*ast.PIdnDef
	var typ ast.PType
	if ptBind(&typ)(res) || ptMatch(res, t.goIdnDef.bindList(&ids), ptBind(&typ)) {
		return ptAdtFieldDecl{ids, typ}
	}
	panic(t.failure(ctx, ""))
}

func (t *ParseTreeTranslator) VisitMatchStmt(ctx *gobra.MatchStmtContext) interface{} {
	expr := ptVisit[ast.PExpression](t, ctx.Expression())
	cases := ast.NewSourceMatchStmtClausesVectorFromMapped(ptVisitList[*ast.PMatchStmtCase](t, ctx.AllMatchStmtClause()))
	return ptAt(t, &ast.PMatchStatement{Exp: expr, Clauses: cases, Strict: true}, ctx)
}

func (t *ParseTreeTranslator) VisitMatchStmtClause(ctx *gobra.MatchStmtClauseContext) interface{} {
	pattern := ptVisit[ast.PMatchPattern](t, ctx.MatchCase())
	return ptAt(t, &ast.PMatchStmtCase{Pattern: pattern, Stmt: t.blockStatements(ctx.StatementList())}, ctx)
}

func (t *ParseTreeTranslator) VisitMatchExpr(ctx *gobra.MatchExprContext) interface{} {
	expr := ptVisit[ast.PExpression](t, ctx.Expression())
	clauses := ast.NewSourceMatchExpClausesVectorFromMapped(ptVisitList[ast.PMatchExpClause](t, ctx.AllMatchExprClause()))
	return ptAt(t, ast.NewPMatchExp(expr, clauses), ctx)
}

func (t *ParseTreeTranslator) VisitMatchExprClause(ctx *gobra.MatchExprClauseContext) interface{} {
	pattern := ptVisit[ast.PMatchPattern](t, ctx.MatchCase())
	expr := ptVisit[ast.PExpression](t, ctx.Expression())
	if _, ok := pattern.(*ast.PMatchWildcard); ok {
		return ptAt(t, &ast.PMatchExpDefault{Exp: expr}, ctx)
	}
	return ptAt(t, &ast.PMatchExpCase{Pattern: pattern, Exp: expr}, ctx)
}

func (t *ParseTreeTranslator) VisitMatchCase(ctx *gobra.MatchCaseContext) interface{} {
	res := t.VisitChildren(ctx)
	if res == "default" {
		return ptAt(t, &ast.PMatchWildcard{}, ctx)
	}
	var pattern ast.PMatchPattern
	if ptMatch(res, "case", ptBind(&pattern)) {
		return pattern
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitMatchPatternBind(ctx *gobra.MatchPatternBindContext) interface{} {
	res := t.VisitChildren(ctx)
	var id *ast.PIdnDef
	if ptMatch(res, "?", t.idnDef.bind(&id)) {
		return ptAt(t, &ast.PMatchBindVar{Idn: id}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitMatchPatternComposite(ctx *gobra.MatchPatternCompositeContext) interface{} {
	typ := ptVisit[ast.PType](t, ctx.LiteralType())
	args := ast.NewSourceMatchPatternVectorFromMapped(nil)
	if ctx.MatchPatternList() != nil {
		args = ptVisit[ast.SourceMatchPatternVector](t, ctx.MatchPatternList())
	}
	return ptAt(t, &ast.PMatchAdt{Clause: typ, Fields: args}, ctx)
}

func (t *ParseTreeTranslator) VisitMatchPatternValue(ctx *gobra.MatchPatternValueContext) interface{} {
	expr := ptVisit[ast.PExpression](t, ctx.Expression())
	if _, ok := expr.(*ast.PBlankIdentifier); ok {
		return ptAt(t, &ast.PMatchWildcard{}, ctx)
	}
	return ptAt(t, &ast.PMatchValue{Lit: expr}, ctx)
}

func (t *ParseTreeTranslator) VisitMatchPatternList(ctx *gobra.MatchPatternListContext) interface{} {
	if ctx == nil { return ast.NewSourceMatchPatternVectorFromMapped(nil) }
	args := ast.NewSourceMatchPatternVectorFromMapped(ptVisitList[ast.PMatchPattern](t, ctx.AllMatchPattern()))
	p := t.positionable(ctx)
	t.pom.Positions.SetStart(args, p.StartPos())
	t.pom.Positions.SetFinish(args, p.EndPos())
	return args
}

func (t *ParseTreeTranslator) VisitPredType(ctx *gobra.PredTypeContext) interface{} {
	res := t.VisitChildren(ctx)
	var params ast.SourcePredTypeArgsVector
	if ptMatch(res, "pred", ptBind(&params)) {
		return ast.Init(&ast.PPredType{Args: params})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitPredTypeParams(ctx *gobra.PredTypeParamsContext) interface{} {
	return ast.NewSourcePredTypeArgsVectorFromMapped(ptVisitList[ast.PType](t, ctx.AllType_()))
}

//endregion
//endregion
//region Blocks

func (t *ParseTreeTranslator) VisitBlock(ctx *gobra.BlockContext) interface{} {
	return ptAt(t, &ast.PBlock{Stmts: t.blockStatements(ctx.StatementList())}, ctx)
}

func (t *ParseTreeTranslator) VisitBlockWithBodyParameterInfo(ctx *gobra.BlockWithBodyParameterInfoContext) interface{} {
	shareable := ast.EmptySourceShareableParametersVector()
	if ctx.SHARE() != nil {
		// Source mapped idnUseList.toVector is ordinary, not visitListNode.range.
		shareable = ast.NewSourceShareableParametersVectorFromVisited(t.idnUse.list(ptIdentifiers(ctx.IdentifierList())))
	}
	return ast.NewSourceBodyPair(ast.Init(&ast.PBodyParameterInfo{ShareableParameters: shareable}),
		ptAt(t, &ast.PBlock{Stmts: t.blockStatements(ctx.StatementList())}, ctx))
}

func (t *ParseTreeTranslator) VisitStatementList(ctx *gobra.StatementListContext) interface{} {
    return ast.NewSourceStatementVectorFromBuilderResult(ptDirectList[ast.PStatement](t, ctx.AllStatement()))
}

// The actual visitStatementList result is unpositioned and is retained
// directly by PBlock, PSeq and PCritical, without a second Vector.
func (t *ParseTreeTranslator) blockStatements(ctx gobra.IStatementListContext) ast.SourceStatementVector {
    if ctx==nil { return ast.NewSourceStatementVectorFromBuilderResult(nil) }
    return ptDirect[ast.SourceStatementVector](t,ctx)
}

// statements is the legacy slice projection of the retained statement list.
func (t *ParseTreeTranslator) statements(ctx gobra.IStatementListContext) []ast.PStatement {
    return t.blockStatements(ctx).Values()
}

//endregion
//region Declarations

func (t *ParseTreeTranslator) VisitConstDecl(ctx *gobra.ConstDeclContext) interface{} {
	visited := ptVisitList[*ast.PConstSpec](t, ctx.AllConstSpec())
	specs := ast.NewSourceConstSpecsVectorFromMapped(visited)
	if specs.Len()!=0 { specs=sourcebase.DupRangePos(t.pom.Positions,specs.At(0),specs.At(specs.Len()-1),specs) }
	expanded := make([]*ast.PConstSpec, specs.Len())
	// last is the latest constant spec, in declaration order, with a type or an init expression.
	var last *ast.PConstSpec
	for i, spec := range specs.Values() {
		// In constant declarations, whenever a type AND the init expression of a constant are not provided, the Go
		// compiler chooses the type and init expression of the previous constant which has either an initialization
		// expression or type. If an init expression cannot be found for a constant, Gobra reports an error during
		// type-checking, regardless of whether a type has been specified for it or not. This behavior mimics what
		// the Go compiler does.
		if spec.Right.Len() != 0 || spec.Typ.IsDefined() {
			last = spec
			expanded[i] = spec
			continue
		}
		// Copying both here makes it easier to evaluate constant expressions that contain `iota`, as it allows us
		// to infer from context the intended value of `iota`. Otherwise, the intended value would have to be passed
		// to the constant evaluator, which requires significant refactoring of the type checker.
		var rhs []ast.PExpression
		if last != nil {
			for _, right := range last.Right.Values() {
				rhs = append(rhs, ptCopy(t, right))
			}
		}
		right := ast.NewSourceConstRightVectorFromMapped(rhs)
		typ := ast.NewSourceAstNone[ast.PType]()
		if last != nil && last.Typ.IsDefined() {
			typ = ast.NewSourceAstSome(ptCopy(t, last.Typ.Get()))
		}
		updated := &ast.PConstSpec{Left: spec.Left, Typ: typ, Right: right}
		expanded[i] = ptAtNode(t, updated, spec)
	}
	return ast.NewSourceStatementVectorFromBuilderResult([]ast.PStatement{ptAt(t, &ast.PConstDecl{Specs: ast.NewSourceConstSpecsVectorFromMapped(expanded)}, ctx)})
}

func (t *ParseTreeTranslator) VisitConstSpec(ctx *gobra.ConstSpecContext) interface{} {
	typ := ptVisitOrdinaryOption[ast.PType](t, ctx.Type_())
	left := ast.NewSourceDefLikeIDsVectorFromMapped(t.idnDefLike.list(ptIdentifiers(ctx.IdentifierList())))
	list := ctx.ExpressionList()
	right := ast.NewSourceConstRightVectorFromMapped(t.expressions(list))
	if list != nil {
		p := t.positionable(list)
		t.pom.Positions.SetStart(right, p.StartPos())
		t.pom.Positions.SetFinish(right, p.EndPos())
	}
	return ptAt(t, &ast.PConstSpec{Typ: typ, Right: right, Left: left}, ctx)
}

func (t *ParseTreeTranslator) VisitTypeDecl(ctx *gobra.TypeDeclContext) interface{} {
	return ptVisitDeclarationVector[ast.PTypeDecl](t, ctx.AllTypeSpec())
}

func (t *ParseTreeTranslator) VisitTypeSpec(ctx *gobra.TypeSpecContext) interface{} {
	left := t.goIdnDef.get(ctx.IDENTIFIER())
	right := ptVisit[ast.PType](t, ctx.Type_())
	if ctx.ASSIGN() != nil {
		// <identifier> = <type> -> This is a type alias
		return ptAt(t, &ast.PTypeAlias{Right: right, Left: left}, ctx)
	}
	// <identifier <type> -> This is a type definition
	return ptAt(t, &ast.PTypeDef{Right: right, Left: left}, ctx)
}

func (t *ParseTreeTranslator) VisitVarDecl(ctx *gobra.VarDeclContext) interface{} {
	return ptVisitDeclarationVector[*ast.PVarDecl](t, ctx.AllVarSpec())
}

// visitListNode positions the actual nonempty declaration Vector at
// the head start and last finish. This same cell is a covariant statement
// Vector in visitStatement, and a member Vector in visitMember.
func ptVisitDeclarationVector[D ast.PDeclaration,C antlr.ParserRuleContext](t *ParseTreeTranslator,ctxs []C) ast.SourceStatementVector {
    values:=ptVisitList[D](t,ctxs)
    statements:=make([]ast.PStatement,len(values))
    for i,value:=range values { statements[i]=value }
    vector:=ast.NewSourceStatementVectorFromBuilderResult(statements)
    if vector.Len()==0 { return vector }
    return sourcebase.DupRangePos(t.pom.Positions,values[0],values[len(values)-1],vector)
}

func (t *ParseTreeTranslator) VisitVarSpec(ctx *gobra.VarSpecContext) interface{} {
	idns := ptDirect[ptAddressableIdns](t, ctx.MaybeAddressableIdentifierList())
	vars := ast.NewSourceDefLikeIDsVectorFromMapped(t.idnDefLike.list(idns.ids))
	typ := ptVisitOrdinaryOption[ast.PType](t, ctx.Type_())
	list := ctx.ExpressionList()
	right := ast.NewSourceVarDeclRightVectorFromMapped(t.expressions(list))
	if list != nil {
		p := t.positionable(list)
		t.pom.Positions.SetStart(right, p.StartPos())
		t.pom.Positions.SetFinish(right, p.EndPos())
	}
	return ptAt(t, &ast.PVarDecl{Typ: typ, Right: right, Left: vars, Addressable: idns.addressable}, ctx)
}

func (t *ParseTreeTranslator) VisitShortVarDecl(ctx *gobra.ShortVarDeclContext) interface{} {
	idns := ptDirect[ptAddressableIdns](t, ctx.MaybeAddressableIdentifierList())
	vars := ast.NewSourceUnkLikeIdVectorFromMapped(t.idnUnkLike.list(idns.ids))
	list := ctx.ExpressionList()
	right := ast.NewSourceMeasureTupleVectorFromMapped(t.expressions(list))
	if list != nil {
		p := t.positionable(list)
		t.pom.Positions.SetStart(right, p.StartPos())
		t.pom.Positions.SetFinish(right, p.EndPos())
	}
	return ptAt(t, &ast.PShortVarDecl{Right: right, Left: vars, Addressable: idns.addressable}, ctx)
}

// VisitIdentifierList returns the terminals to be matched by the appropriate identifier extractor.
func (t *ParseTreeTranslator) VisitIdentifierList(ctx *gobra.IdentifierListContext) interface{} {
	return ctx.AllIDENTIFIER()
}

func ptIdentifiers(ctx gobra.IIdentifierListContext) []antlr.TerminalNode { return ctx.AllIDENTIFIER() }

// VisitMaybeAddressableIdentifierList visits identifiers that may have the addressability modifier `@`.
func (t *ParseTreeTranslator) VisitMaybeAddressableIdentifierList(ctx *gobra.MaybeAddressableIdentifierListContext) interface{} {
	// Map the source pairs before the unzip phase.
	var mapped []ptAddressableIdn
	for _, idn := range ctx.AllMaybeAddressableIdentifier() {
		mapped=append(mapped,ptAddressableIdn{idn.IDENTIFIER(),idn.ADDR_MOD()!=nil})
	}
	var ids []antlr.TerminalNode
	var flags []bool
	for _,pair:=range mapped { ids=append(ids,pair.id); flags=append(flags,pair.addressable) }
	return ptAddressableIdns{ids:ids,addressable:ast.NewSourceAddressabilityVectorFromBuilderResult(flags)}
}

func (t *ParseTreeTranslator) VisitMaybeAddressableIdentifier(ctx *gobra.MaybeAddressableIdentifierContext) interface{} {
	return ptAddressableIdn{ctx.IDENTIFIER(), ctx.ADDR_MOD() != nil}
}

// assignees visits an optional expression list whose expressions must all be assignable.
func (t *ParseTreeTranslator) assignees(ctx gobra.IExpressionListContext) ast.SourceAssigneeVector {
	if ctx == nil {
		return ast.NewSourceAssigneeVectorFromMapped(nil)
	}
	var res []ast.PAssignee
	for _, expr := range ctx.AllExpression() {
		assignee, ok := ptVisit[ast.PExpression](t, expr).(ast.PAssignee)
		if !ok {
			panic(t.failure(expr, "not an assignee"))
		}
		res = append(res, assignee)
	}
	vector:=ast.NewSourceAssigneeVectorFromMapped(res)
	p:=t.positionable(ctx)
	t.pom.Positions.SetStart(vector,p.StartPos())
	t.pom.Positions.SetFinish(vector,p.EndPos())
	return vector
}

func (t *ParseTreeTranslator) VisitExpressionList(ctx *gobra.ExpressionListContext) interface{} {
	return ptVisitList[ast.PExpression](t, ctx.AllExpression())
}

// expressions visits an optional expression list.
func (t *ParseTreeTranslator) expressions(ctx gobra.IExpressionListContext) []ast.PExpression {
	if ctx == nil {
		return nil
	}
	return ptDirect[[]ast.PExpression](t, ctx)
}

func (t *ParseTreeTranslator) VisitSpecMember(ctx *gobra.SpecMemberContext) interface{} {
	res := t.VisitChildren(ctx)
	var spec *ast.PFunctionSpec
	var function ptFunction
	var method ptMethod
	var closure ptClosureSpecSignature
	switch {
	case ptMatch(res, ptBind(&spec), ptBind(&function)):
		return ast.Init(&ast.PFunctionDecl{Id: function.id, Args: function.args, Result: function.result, Spec: spec, Body: function.body})
	case ptMatch(res, ptBind(&spec), ptBind(&method)):
		return ast.Init(&ast.PMethodDecl{Id: method.id, Receiver: method.receiver, Args: method.args, Result: method.result, Spec: spec, Body: method.body})
	case ptMatch(res, ptBind(&spec), ptBind(&closure)):
		return ptAt(t, &ast.PClosureSpecDecl{Id: closure.id, Args: closure.args, Result: closure.result, Spec: spec}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitClosureSpecDecl(ctx *gobra.ClosureSpecDeclContext) interface{} {
	// the first identifier is the contextual keyword `spec`
	id := t.idnDef.get(ctx.IDENTIFIER(1))
	return ptClosureSpecSignature{id, ptVisit[ptSignature](t, ctx.Signature())}
}

// functionBody translates the function body if the function is not abstract or trusted, specOnly
// isn't set or the function is pure.
func (t *ParseTreeTranslator) functionBody(ctx gobra.IBlockWithBodyParameterInfoContext, trusted, pure bool) ast.SourceAstOption[ptBody] {
	if ctx != nil && !trusted && (!t.specOnly || pure) {
		return ast.NewSourceAstSome(ptVisit[ptBody](t, ctx))
	}
	return ast.NewSourceAstNone[ptBody]()
}

func (t *ParseTreeTranslator) VisitFunctionDecl(ctx *gobra.FunctionDeclContext) interface{} {
	// Go allows the blank identifier here, but PFunctionDecl doesn't.
	id := t.goIdnDef.get(ctx.IDENTIFIER())
	sig := ptVisit[ptSignature](t, ctx.Signature())
	return ptFunction{id, sig, t.functionBody(ctx.BlockWithBodyParameterInfo(), ctx.GetTrusted(), ctx.GetPure())}
}

func (t *ParseTreeTranslator) VisitMethodDecl(ctx *gobra.MethodDeclContext) interface{} {
	// Go allows the blank identifier here, but PFunctionDecl doesn't.
	id := t.goIdnDef.get(ctx.IDENTIFIER())
	recv := ptVisit[ast.PReceiver](t, ctx.Receiver())
	sig := ptVisit[ptSignature](t, ctx.Signature())
	return ptMethod{ptFunction{id, sig, t.functionBody(ctx.BlockWithBodyParameterInfo(), ctx.GetTrusted(), ctx.GetPure())}, recv}
}

func (t *ParseTreeTranslator) VisitSpecification(ctx *gobra.SpecificationContext) interface{} {
	var annotationValues []*ast.PBackendAnnotation
	// Get the backend options if available
	if backend := ctx.BackendAnnotation(); backend != nil && backend.BackendAnnotationList() != nil {
		annotationValues = ptDirectList[*ast.PBackendAnnotation](t, backend.BackendAnnotationList().AllSingleBackendAnnotation())
	}
	annotations := ast.NewSourceFunctionSpecAnnotationsVectorFromBuilderResult(annotationValues)
	// Get the clauses and termination measures in source partitionMap order.
	var clauseValues []ast.PFunctionSpecClause
	var measureValues []ast.PTerminationMeasure
	for _, s := range ctx.AllSpecStatement() {
		switch kind := s.GetKind().GetTokenType(); kind {
		case gobra.GobraParserPRE:
			clauseValues = append(clauseValues, ptAt(t, &ast.PRequires{Exp: ptVisit[ast.PExpression](t, s.Assertion().Expression())}, s))
		case gobra.GobraParserPRESERVES:
			clauseValues = append(clauseValues, ptAt(t, &ast.PPreserves{Exp: ptVisit[ast.PExpression](t, s.Assertion().Expression())}, s))
		case gobra.GobraParserPOST:
			clauseValues = append(clauseValues, ptAt(t, &ast.PEnsures{Exp: ptVisit[ast.PExpression](t, s.Assertion().Expression())}, s))
		case gobra.GobraParserDEC:
			measureValues = append(measureValues, ptDirect[ast.PTerminationMeasure](t, s.TerminationMeasure()))
		default:
			panic(ptMatchError(s.GetText()))
		}
	}
	clauses := ast.NewSourceFunctionSpecClausesVectorFromBuilderResult(clauseValues)
	measures := ast.NewSourceFunctionSpecMeasuresVectorFromBuilderResult(measureValues)
	return ptAt(t, &ast.PFunctionSpec{
		Clauses:clauses, TerminationMeasures:measures, BackendAnnotations:annotations,
		IsPure: ctx.GetPure(), IsTrusted: ctx.GetTrusted(), IsOpaque: ctx.GetOpaque(),
		IsAtomic: ctx.GetAtomic(), OpensInvs: ctx.GetOpensInv(), MayBeUsedInInit: ctx.GetMayInit(),
	}, ctx)
}

func (t *ParseTreeTranslator) VisitReceiver(ctx *gobra.ReceiverContext) interface{} {
	typ := ptVisit[ast.PType](t, ctx.Type_())
	var recvType ast.PMethodRecvType
	switch n := typ.(type) {
	case *ast.PNamedOperand:
		recvType = ptAtNode(t, &ast.PMethodReceiveName{Typ: n}, n)
	case *ast.PDeref:
		if name, ok := n.Base.(*ast.PNamedOperand); ok {
			recvType = ptAtNode(t, &ast.PMethodReceiveActualPointer{Typ: name}, name)
		}
	case *ast.PGhostPointerType:
		if name, ok := n.Elem.(*ast.PNamedOperand); ok {
			recvType = ptAtNode(t, &ast.PMethodReceiveGhostPointer{Typ: name}, name)
		}
	}
	if recvType == nil {
		panic(t.failure(ctx.Type_(), fmt.Sprintf("Expected declared type or pointer to declared type but got: %s.", typ)))
	}
	if ctx.MaybeAddressableIdentifier() != nil {
		idn := ptDirect[ptAddressableIdn](t, ctx.MaybeAddressableIdentifier())
		return ptAt(t, &ast.PNamedReceiver{Id: t.goIdnDef.get(idn.id), Typ: recvType, Addressable: idn.addressable}, ctx)
	}
	return ptAt(t, &ast.PUnnamedReceiver{Typ: recvType}, ctx)
}

//region Ghost members

// VisitGhostMember returns PMembers as an implementation proof is not a PGhostMember.
func (t *ParseTreeTranslator) VisitGhostMember(ctx *gobra.GhostMemberContext) interface{} {
	return ptMembers(t.VisitChildren(ctx))
}

// ptMembers wraps a single member.
func ptMembers(res any) []ast.PMember {
	if member, ok := res.(ast.PMember); ok {
		return []ast.PMember{member}
	}
	if declarations,ok:=res.(ast.SourceStatementVector); ok {
        // Legacy member-flattening ABI observes the same declaration nodes.
        members:=make([]ast.PMember,declarations.Len())
        for i,node:=range declarations.Values() { members[i]=node.(ast.PMember) }
        return members
    }
    members, ok := ptVector[ast.PMember](res)
	if !ok {
		panic(ptMatchError(res))
	}
	return members
}

func (t *ParseTreeTranslator) VisitExplicitGhostMember(ctx *gobra.ExplicitGhostMemberContext) interface{} {
	res := t.VisitChildren(ctx)
	var closure *ast.PClosureSpecDecl
	var decl ast.PGhostifiableMember
	var decls []ast.PGhostifiableMember
    var declarationVector ast.SourceStatementVector
	switch {
	case ptMatch(res, "ghost", ptBind(&closure)):
		// the ghost modifier of a closure spec declaration specifies that the closures implementing it are ghost,
		// i.e., it does not affect the ghostness of the declaration itself, which is always ghost code.
		return []ast.PMember{ptAt(t, &ast.PClosureSpecDecl{Id: closure.Id, Args: closure.Args, Result: closure.Result, Spec: closure.Spec, IsGhost: true}, ctx)}
	case ptMatch(res, "ghost", ptBind(&decl)):
		decls = []ast.PGhostifiableMember{decl}
	case ptMatch(res,"ghost",ptBind(&declarationVector)):
        decls=make([]ast.PGhostifiableMember,declarationVector.Len())
        for i,node:=range declarationVector.Values() { decls[i]=node.(ast.PGhostifiableMember) }
    case ptMatch(res, "ghost", ptBindVector(&decls)):
	default:
		panic(ptMatchError(res))
	}
	members := make([]ast.PMember, len(decls))
	for i, d := range decls {
		members[i] = ptAt(t, &ast.PExplicitGhostMember{Actual: d}, ctx)
	}
	return members
}

func (t *ParseTreeTranslator) VisitSingleBackendAnnotation(ctx *gobra.SingleBackendAnnotationContext) interface{} {
	key := ptString(t.Visit(ctx.BackendAnnotationEntry()))
	var values []string
	if ctx.ListOfValues() != nil {
		for _, entry := range ctx.ListOfValues().AllBackendAnnotationEntry() {
			values = append(values, ptString(t.Visit(entry)))
		}
	}
	return ptAt(t, &ast.PBackendAnnotation{Key:key, Values:ast.NewSourceBackendAnnotationValuesVectorFromMapped(values)}, ctx)
}

//region Implementation proofs

func (t *ParseTreeTranslator) VisitImplementationProof(ctx *gobra.ImplementationProofContext) interface{} {
	subT := ptVisit[ast.PType](t, ctx.Type_(0))
	superT := ptVisit[ast.PType](t, ctx.Type_(1))
	alias := ast.NewSourceImplementationProofAliasesVectorFromMapped(ptVisitList[*ast.PImplementationProofPredicateAlias](t, ctx.AllImplementationProofPredicateAlias()))
	if alias.Len()!=0 { alias=sourcebase.DupRangePos(t.pom.Positions,alias.At(0),alias.At(alias.Len()-1),alias) }
	memberProofs := ast.NewSourceMethodImplementationProofsVectorFromMapped(ptVisitList[*ast.PMethodImplementationProof](t, ctx.AllMethodImplementationProof()))
	if memberProofs.Len()!=0 { memberProofs=sourcebase.DupRangePos(t.pom.Positions,memberProofs.At(0),memberProofs.At(memberProofs.Len()-1),memberProofs) }
	return []ast.PMember{ptAt(t, &ast.PImplementationProof{SubT: subT, SuperT: superT, Alias: alias, MemberProofs: memberProofs}, ctx)}
}

func (t *ParseTreeTranslator) VisitMethodImplementationProof(ctx *gobra.MethodImplementationProofContext) interface{} {
	id := t.idnUse.get(ctx.IDENTIFIER())
	receiver := ptVisit[ast.PParameter](t, ctx.NonLocalReceiver())
	sig := ptVisit[ptSignature](t, ctx.Signature())
	body := ast.NewSourceAstNone[ptBody]()
	if ctx.Block() != nil {
		body = ptSomeForBodyRange(t, ast.NewSourceBodyPair(ptAt(t, &ast.PBodyParameterInfo{ShareableParameters: ast.EmptySourceShareableParametersVector()}, ctx), ptDirect[*ast.PBlock](t, ctx.Block())))
	}
	return ptAt(t, &ast.PMethodImplementationProof{
		Id: id, Receiver: receiver, Args: sig.args, Result: sig.result, IsPure: ctx.PURE() != nil, Body: body,
	}, ctx)
}

func (t *ParseTreeTranslator) VisitNonLocalReceiver(ctx *gobra.NonLocalReceiverContext) interface{} {
	res := t.VisitChildren(ctx)
	var name *ast.PIdnDef
	var typ ast.PTypeName
	pointer := func() ast.PType { return ptAtNode(t, &ast.PDeref{Base: typ}, typ) }
	switch {
	case ptMatch(res, "(", t.idnDef.bind(&name), "*", ptBind(&typ), ")"):
		return ptAt(t, &ast.PNamedParameter{Id: name, Typ: pointer()}, ctx)
	case ptMatch(res, "(", t.idnDef.bind(&name), ptBind(&typ), ")"):
		return ptAt(t, &ast.PNamedParameter{Id: name, Typ: typ}, ctx)
	case ptMatch(res, "(", "*", ptBind(&typ), ")"):
		return ptAt(t, &ast.PUnnamedParameter{Typ: pointer()}, ctx)
	case ptMatch(res, "(", ptBind(&typ), ")"):
		// As in Scala, VisitChildren already unwraps `( typeName )`, so this form is unexpected below.
		return ptAt(t, &ast.PUnnamedParameter{Typ: typ}, ctx)
	}
	panic(t.unexpected(ctx))
}

func (t *ParseTreeTranslator) VisitImplementationProofPredicateAlias(ctx *gobra.ImplementationProofPredicateAliasContext) interface{} {
	left := t.idnUse.get(ctx.IDENTIFIER())
	res := t.VisitChildren(ctx.Selection())
	var right ast.PNameOrDot
	var typ ast.PType
	switch n := res.(type) {
	case *ast.PNamedOperand:
		right = n
	case *ast.PDot:
		right = n
	default:
		if !ptMatch(res, ptBind(&typ), ".", ptAny) {
			panic(t.failure(ctx, "must be either a selection or a named operand"))
		}
		right = ptAt(t, ast.NewPDot(typ, t.idnUse.get(ctx.Selection().IDENTIFIER())), ctx.Selection())
	}
	return ptAt(t, &ast.PImplementationProofPredicateAlias{Left: left, Right: right}, ctx)
}

//endregion

func (t *ParseTreeTranslator) VisitMpredicateDecl(ctx *gobra.MpredicateDeclContext) interface{} {
	id := t.idnDef.get(ctx.IDENTIFIER())
	receiver := ptDirect[ast.PReceiver](t, ctx.Receiver())
	params := ptVisit[[][]ast.PParameter](t, ctx.Parameters())
	body := t.predicateBody(ctx.PredicateBody())
	return []ast.PMember{ptAt(t, &ast.PMPredicateDecl{Id: id, Receiver: receiver, Args: ast.NewSourceParameterVectorFromPredicateFlatten(ptFlatten(params)), Body: body}, ctx)}
}

func (t *ParseTreeTranslator) VisitFpredicateDecl(ctx *gobra.FpredicateDeclContext) interface{} {
	id := t.idnDef.get(ctx.IDENTIFIER())
	params := ptVisit[[][]ast.PParameter](t, ctx.Parameters())
	body := t.predicateBody(ctx.PredicateBody())
	return []ast.PMember{ptAt(t, &ast.PFPredicateDecl{Id: id, Args: ast.NewSourceParameterVectorFromPredicateFlatten(ptFlatten(params)), Body: body}, ctx)}
}

func (t *ParseTreeTranslator) predicateBody(ctx gobra.IPredicateBodyContext) ast.SourceAstOption[ast.PExpression] {
	if ctx == nil {
		return ast.NewSourceAstNone[ast.PExpression]()
	}
	return ast.NewSourceAstSome(ptVisit[ast.PExpression](t, ctx.Expression()))
}

//endregion
//endregion

//region Expressions
//region Operands

func (t *ParseTreeTranslator) VisitOperand(ctx *gobra.OperandContext) interface{} {
	res := t.VisitChildren(ctx)
	var expr ast.PExpression
	if ptBind(&expr)(res) || ptMatch(res, "(", ptBind(&expr), ")") {
		return expr
	}
	panic(t.failure(ctx, ""))
}

func (t *ParseTreeTranslator) VisitOperandName(ctx *gobra.OperandNameContext) interface{} {
	var id ast.PUseLikeId
	if t.idnUseLike.bind(&id)(t.VisitChildren(ctx)) {
		switch id := id.(type) {
		case *ast.PIdnUse:
			if id.Name == "iota" {
				return ptAtNode(t, &ast.PIota{}, id)
			}
			return ptAtNode(t, ast.NewPNamedOperand(id), id)
		case *ast.PWildcard:
			return ptAt(t, &ast.PBlankIdentifier{}, ctx)
		}
	}
	panic(t.unexpected(ctx))
}

func (t *ParseTreeTranslator) VisitBasicLit(ctx *gobra.BasicLitContext) interface{} {
	res := t.VisitChildren(ctx)
	switch res {
	case "true":
		return ptAt(t, &ast.PBoolLit{Lit: true}, ctx)
	case "false":
		return ptAt(t, &ast.PBoolLit{Lit: false}, ctx)
	case "nil":
		return ptAt(t, &ast.PNilLit{}, ctx)
	}
	if ctx.FLOAT_LIT() != nil {
		return t.visitFloat(ctx.FLOAT_LIT())
	}
	if lit, ok := res.(ast.PBasicLiteral); ok {
		return lit
	}
	panic(ptMatchError(res))
}

//endregion
//region Composite Literals

func (t *ParseTreeTranslator) VisitCompositeLit(ctx *gobra.CompositeLitContext) interface{} {
	res := t.VisitChildren(ctx)
	var typ ast.PLiteralType
	var lit *ast.PLiteralValue
	if !ptMatch(res, ptBind(&typ), ptBind(&lit)) {
		panic(ptMatchError(res))
	}
	switch typ.(type) {
	case *ast.PNamedOperand, *ast.PDot:
		// `name{...}` and `qual.name{...}` are syntactically indistinguishable from predicate
		// constructors, so we emit the ambiguous node and let the resolver in `Info` decide. All
		// other literal types (arrays, slices, maps, structs, ...) are unambiguously composite
		// literals.
		return ptAt(t, &ast.PCompositeLitOrPredConstructor{Typ: typ, Lit: lit}, ctx)
	}
	return ptAt(t, &ast.PCompositeLit{Typ: typ, Lit: lit}, ctx)
}

// VisitLiteralValue does not position its result.
func (t *ParseTreeTranslator) VisitLiteralValue(ctx *gobra.LiteralValueContext) interface{} {
	elems := ast.NewSourceLiteralElemsVectorFromMapped(nil)
	if children, ok := t.VisitChildren(ctx).([]any); ok && len(children) >= 2 {
		if list, ok := children[1].(ast.SourceLiteralElemsVector); ok {
			elems = list
		}
	}
	return ast.Init(&ast.PLiteralValue{Elems: elems})
}

func (t *ParseTreeTranslator) VisitElementList(ctx *gobra.ElementListContext) interface{} {
	values := ptVisitList[*ast.PKeyedElement](t, ctx.AllKeyedElement())
	elems := ast.NewSourceLiteralElemsVectorFromMapped(values)
	if elems.Len() == 0 { return elems }
	return sourcebase.DupRangePos(t.pom.Positions, values[0], values[len(values)-1], elems)
}

func (t *ParseTreeTranslator) VisitKeyedElement(ctx *gobra.KeyedElementContext) interface{} {
	// Scala visitNodeOrNone constructs Some(key).pos(), unlike the
	// ordinary Some in a closure-spec parameter. This targets the same
	// parser Positions owner and the actual retained Option occurrence.
	var key ast.SourceAstOption[ast.PCompositeKey]
	if keyCtx:=ctx.Key();keyCtx!=nil {
		value:=ptVisit[ast.PCompositeKey](t,keyCtx)
		key=sourcebase.DupPos(t.pom.Positions,value,ast.NewSourceAstSome(value))
	} else { key=ast.NewSourceAstNone[ast.PCompositeKey]() }
	return ptAt(t, &ast.PKeyedElement{Key: key, Exp: ptDirect[ast.PCompositeVal](t, ctx.Element())}, ctx)
}

func (t *ParseTreeTranslator) VisitKey(ctx *gobra.KeyContext) interface{} {
	res := t.VisitChildren(ctx)
	var id *ast.PIdnUse
	if t.idnUse.bind(&id)(res) {
		return ptAt(t, &ast.PIdentifierKey{Id: id}, ctx)
	}
	switch n := res.(type) {
	case *ast.PLiteralValue:
		return ptAt(t, &ast.PLitCompositeVal{Lit: n}, ctx)
	case *ast.PNamedOperand:
		return ptAtNode(t, &ast.PIdentifierKey{Id: n.Id}, n)
	case ast.PExpression:
		return ptAtNode(t, &ast.PExpCompositeVal{Exp: n}, n)
	}
	panic(t.failure(ctx, "Invalid key"))
}

func (t *ParseTreeTranslator) VisitElement(ctx *gobra.ElementContext) interface{} {
	switch n := t.VisitChildren(ctx).(type) {
	case ast.PExpression:
		return ptAtNode(t, &ast.PExpCompositeVal{Exp: n}, n)
	case *ast.PLiteralValue:
		return ptAtNode(t, &ast.PLitCompositeVal{Lit: n}, n)
	}
	panic(t.failure(ctx, ""))
}

//endregion
//region Closures

func (t *ParseTreeTranslator) VisitFunctionLit(ctx *gobra.FunctionLitContext) interface{} {
	res := t.VisitChildren(ctx)
	var spec *ast.PFunctionSpec
	var decl ptClosure
	if ptMatch(res, ptBind(&spec), ptBind(&decl)) {
		closure := ptAtNode(t, &ast.PClosureDecl{Args: decl.args, Result: decl.result, Spec: spec, Body: decl.body}, spec)
		return ptAt(t, ast.NewPFunctionLit(decl.id, closure), ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitClosureDecl(ctx *gobra.ClosureDeclContext) interface{} {
	// Scala closure-declaration tuple retains this ordinary source Option
	// unchanged when PFunctionLit captures it; it is not a positioned Some.
	var id ast.SourceAstOption[*ast.PIdnDef]
	if ctx.IDENTIFIER() == nil {
		id=ast.NewSourceAstNone[*ast.PIdnDef]()
	} else { id=ast.NewSourceAstSome(t.goIdnDef.get(ctx.IDENTIFIER())) }
	sig := ptVisit[ptSignature](t, ctx.Signature())
	return ptClosure{id, sig, t.functionBody(ctx.BlockWithBodyParameterInfo(), ctx.GetTrusted(), ctx.GetPure())}
}

func (t *ParseTreeTranslator) VisitClosureSpecInstance(ctx *gobra.ClosureSpecInstanceContext) interface{} {
	res := t.VisitChildren(ctx)
	head := res
	params := ast.NewSourceClosureSpecParamsVectorFromMapped(nil)
	if children, ok := res.([]any); ok {
		if !ptMatch(res, ptAny, "{", "}") && !ptMatch(res, ptAny, "{", ptBind(&params), "}") {
			panic(ptMatchError(res))
		}
		head = children[0]
	}
	var fn ast.PNameOrDot
	switch n := head.(type) {
	case antlr.TerminalNode:
		fn = ptAt(t, ast.NewPNamedOperand(t.idnUse.get(n)), n)
	case *ast.PDot:
		fn = n
	default:
		panic(ptMatchError(res))
	}
	return ptAt(t, ast.NewPClosureSpecInstance(fn, params), ctx)
}

func (t *ParseTreeTranslator) VisitClosureSpecParams(ctx *gobra.ClosureSpecParamsContext) interface{} {
	switch res := t.VisitChildren(ctx).(type) {
	case []any:
		var params []*ast.PKeyedElement
		for _, child := range res {
			if param, ok := child.(*ast.PKeyedElement); ok {
				params = append(params, param)
			}
		}
		return ast.NewSourceClosureSpecParamsVectorFromMapped(params)
	case *ast.PKeyedElement:
		return ast.NewSourceClosureSpecParamsVectorFromMapped([]*ast.PKeyedElement{res})
	default:
		panic(ptMatchError(res))
	}
}

func (t *ParseTreeTranslator) VisitClosureSpecParam(ctx *gobra.ClosureSpecParamContext) interface{} {
	res := t.VisitChildren(ctx)
	var expr ast.PExpression
	var name antlr.TerminalNode
	var key ast.SourceAstOption[ast.PCompositeKey]
	if ptBind(&expr)(res) {
		key=ast.NewSourceAstNone[ast.PCompositeKey]()
	} else {
		if !ptMatch(res, ptBind(&name), ":", ptBind(&expr)) {
			panic(ptMatchError(res))
		}
		key = ast.NewSourceAstSome[ast.PCompositeKey](ptAt(t, &ast.PIdentifierKey{Id: t.idnUse.get(name)}, name))
	}
	return ptAt(t, &ast.PKeyedElement{Key: key, Exp: ptAtNode(t, &ast.PExpCompositeVal{Exp: expr}, expr)}, ctx)
}

func (t *ParseTreeTranslator) VisitClosureImplSpecExpr(ctx *gobra.ClosureImplSpecExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var closure ast.PExpression
	var spec *ast.PClosureSpecInstance
	if ptMatch(res, ptBind(&closure), "implements", ptBind(&spec)) {
		return ptAt(t, &ast.PClosureImplements{Closure: closure, Spec: spec}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitClosureImplProofStmt(ctx *gobra.ClosureImplProofStmtContext) interface{} {
	res := t.VisitChildren(ctx)
	var closure ast.PExpression
	var spec *ast.PClosureSpecInstance
	var body *ast.PBlock
	if ptMatch(res, "proof", ptBind(&closure), "implements", ptBind(&spec), ptBind(&body)) {
		impl := ptAt(t, &ast.PClosureImplements{Closure: closure, Spec: spec}, ctx)
		return ptAt(t, &ast.PClosureImplProof{Impl: impl, Block: body}, ctx)
	}
	panic(ptMatchError(res))
}

//endregion
//region Primary Expressions

func (t *ParseTreeTranslator) VisitIndexPrimaryExpr(ctx *gobra.IndexPrimaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var base, index ast.PExpression
	if ptMatch(res, ptBind(&base), ptNested("[", ptBind(&index), "]")) {
		return ptAt(t, &ast.PIndexedExp{Base: base, Index: index}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitSeqUpdPrimaryExpr(ctx *gobra.SeqUpdPrimaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var col ast.PExpression
	var updates ptUpdates
	if ptMatch(res, ptBind(&col), ptBind(&updates)) {
		return ast.Init(&ast.PGhostCollectionUpdate{Col: col, Clauses: updates.upd})
	}
	panic(ptMatchError(res))
}

// dottedPredConstructor positions `recv.id` from the receiver to the identifier.
func (t *ParseTreeTranslator) dottedPredConstructor(recv ast.PExpression, id *ast.PIdnUse, args ptPredArgs, ctx antlr.ParserRuleContext) *ast.PPredConstructor {
	recvWithID := sourcebase.DupRangePos(t.pom.Positions, recv, id, ast.NewPDot(recv, id))
	base := ptAtNode(t, ast.NewPDottedBase(recvWithID), recvWithID)
	return ptAt(t, &ast.PPredConstructor{Id: base, Args: args.args}, ctx)
}

func (t *ParseTreeTranslator) VisitPredConstrPrimaryExpr(ctx *gobra.PredConstrPrimaryExprContext) interface{} {
	var recv ast.PExpression
	var id *ast.PIdnUse
	var args ptPredArgs
	if ptMatch(t.VisitChildren(ctx), ptBind(&recv), ".", t.idnUse.bind(&id), ptBind(&args)) {
		return t.dottedPredConstructor(recv, id, args, ctx)
	}
	panic(t.failure(ctx, ""))
}

func (t *ParseTreeTranslator) VisitParenthesizedPredConstrPrimaryExpr(ctx *gobra.ParenthesizedPredConstrPrimaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var recv ast.PExpression
	var id *ast.PIdnUse
	var name *ast.PNamedOperand
	var args ptPredArgs
	switch {
	case ptMatch(res, "(", ptBind(&recv), ".", t.idnUse.bind(&id), ")", ptBind(&args)):
		return t.dottedPredConstructor(recv, id, args, ctx)
	case ptMatch(res, "(", ptBind(&name), ")", ptBind(&args)):
		return ptAt(t, &ast.PPredConstructor{Id: ptAtNode(t, &ast.PFPredBase{Id: name.Id}, name.Id), Args: args.args}, ctx)
	}
	panic(t.failure(ctx, ""))
}

func (t *ParseTreeTranslator) VisitInvokePrimaryExpr(ctx *gobra.InvokePrimaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var base ast.PExpression
	var args ptInvokeArgs
	if ptMatch(res, ptBind(&base), ptBind(&args)) {
		return ptInvoke(base, args.args)
	}
	panic(ptMatchError(res))
}

// ptInvoke is an unpositioned invocation without closure spec or reveal.
func ptInvoke(base ast.PExpressionOrType, args ast.SourceInvokeArgsVector) *ast.PInvoke {
	return ast.Init(ast.NewPInvoke(base, args, ast.NewSourceAstNone[*ast.PClosureSpecInstance](), false))
}

func (t *ParseTreeTranslator) VisitRevealInvokePrimaryExpr(ctx *gobra.RevealInvokePrimaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var base ast.PExpression
	var args ptInvokeArgs
	if ptMatch(res, ptAny, ptBind(&base), ptBind(&args)) {
		return ast.Init(ast.NewPInvoke(base, args.args, ast.NewSourceAstNone[*ast.PClosureSpecInstance](), true))
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitInvokePrimaryExprWithSpec(ctx *gobra.InvokePrimaryExprWithSpecContext) interface{} {
	res := t.VisitChildren(ctx)
	var base ast.PExpression
	var args ptInvokeArgs
	var spec *ast.PClosureSpecInstance
	if ptMatch(res, ptBind(&base), ptBind(&args), "as", ptBind(&spec)) {
		return ast.Init(ast.NewPInvoke(base, args.args, ast.NewSourceAstSome(spec), false))
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitTypeAssertionPrimaryExpr(ctx *gobra.TypeAssertionPrimaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var base ast.PExpression
	var typ ast.PType
	if ptMatch(res, ptBind(&base), ptNested(".", "(", ptBind(&typ), ")")) {
		return ast.Init(&ast.PTypeAssertion{Base: base, Typ: typ})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitSelectorPrimaryExpr(ctx *gobra.SelectorPrimaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var base ast.PExpression
	var id *ast.PIdnUse
	if ptMatch(res, ptBind(&base), ".", t.idnUse.bind(&id)) {
		return ast.NewPDot(base, id)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitSlicePrimaryExpr(ctx *gobra.SlicePrimaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var base ast.PExpression
	var slice ptSlice
	if ptMatch(res, ptBind(&base), ptBind(&slice)) {
		return ptAt(t, &ast.PSliceExp{Base: base, Low: slice.low, High: slice.high, Cap: slice.cap}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitBuiltInCallExpr(ctx *gobra.BuiltInCallExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var call string
	var arg ast.PExpression
	if ptMatch(res, ptBind(&call), "(", ptBind(&arg), ")") {
		return ptAt(t, t.unaryOp(call, ctx)(arg), ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitConversion(ctx *gobra.ConversionContext) interface{} {
	res := t.VisitChildren(ctx)
	var typ ast.PType
	var expr ast.PExpression
	// The argument may be followed by a comma.
	if ptMatch(res, ptBind(&typ), "(", ptBind(&expr), ptAny) || ptMatch(res, ptBind(&typ), "(", ptBind(&expr), ptAny, ptAny) {
		return ptAt(t, ptInvoke(typ, ast.NewSourceInvokeArgsVectorFromCreated([]ast.PExpression{expr})), ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitArguments(ctx *gobra.ArgumentsContext) interface{} {
	list := ctx.ExpressionList()
	exprs := t.expressions(list)
	args := ast.NewSourceInvokeArgsVectorFromMapped(exprs)
	if list != nil {
		p := t.positionable(list)
		t.pom.Positions.SetStart(args, p.StartPos())
		t.pom.Positions.SetFinish(args, p.EndPos())
	}
	if ctx.ELLIPSIS() == nil {
		return ptInvokeArgs{args}
	}
	if args.Len() == 0 {
		// `nonNamedType...` has no expressions; Scala's Vector.init throws UnsupportedOperationException.
		panic("empty.init")
	}
	// Vector.init precedes the positioned PUnpackSlice and appended creates
	// the final unpositioned Vector, not the positioned expression-list object.
	last := args.Len() - 1
	init := ast.NewSourceInvokeArgsVectorFromCreated(args.Values()[:last])
	unpacked := ptAt(t, &ast.PUnpackSlice{Elem: args.Values()[last]}, ctx)
	return ptInvokeArgs{ast.NewSourceInvokeArgsVectorFromCreated(append(init.Values(), unpacked))}
}

func (t *ParseTreeTranslator) VisitPredConstructArgs(ctx *gobra.PredConstructArgsContext) interface{} {
	var args []ast.SourceAstOption[ast.PExpression]
	for _, expr := range t.expressions(ctx.ExpressionList()) {
		if _, ok := expr.(*ast.PBlankIdentifier); ok {
			args = append(args, ast.NewSourceAstNone[ast.PExpression]())
		} else {
			args = append(args, ast.NewSourceAstSome(expr))
		}
	}
	return ptPredArgs{args:ast.NewSourcePredArgsVectorFromMapped(args)}
}

func (t *ParseTreeTranslator) VisitMethodExpr(ctx *gobra.MethodExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var typ ast.PType
	var id *ast.PIdnUse
	if ptMatch(res, ptBind(&typ), ".", t.idnUse.bind(&id)) {
		return ast.NewPDot(typ, id)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitNew_(ctx *gobra.New_Context) interface{} {
	return ptAt(t, &ast.PNew{Typ: ptVisit[ast.PType](t, ctx.Type_())}, ctx)
}

func (t *ParseTreeTranslator) VisitMake(ctx *gobra.MakeContext) interface{} {
	typ := ptVisit[ast.PType](t, ctx.Type_())
	list := ctx.ExpressionList()
	args := ast.NewSourceMakeArgsVectorFromMapped(t.expressions(list))
	if list != nil {
		p := t.positionable(list)
		t.pom.Positions.SetStart(args, p.StartPos())
		t.pom.Positions.SetFinish(args, p.EndPos())
	}
	return ptAt(t, &ast.PMake{Typ: typ, Args: args}, ctx)
}

func (t *ParseTreeTranslator) VisitSlice_(ctx *gobra.Slice_Context) interface{} {
	slice := ptSlice{low: ast.NewSourceAstNone[ast.PExpression](), high: ast.NewSourceAstNone[ast.PExpression](), cap: ast.NewSourceAstNone[ast.PExpression]()}
	if low := ctx.LowSliceArgument(); low != nil {
		value := ptVisit[ast.PExpression](t, low.Expression())
		slice.low = sourcebase.DupPos(t.pom.Positions, value, ast.NewSourceAstSome(value))
	}
	if high := ctx.HighSliceArgument(); high != nil {
		value := ptVisit[ast.PExpression](t, high.Expression())
		slice.high = sourcebase.DupPos(t.pom.Positions, value, ast.NewSourceAstSome(value))
	}
	if capacity := ctx.CapSliceArgument(); capacity != nil {
		value := ptVisit[ast.PExpression](t, capacity.Expression())
		slice.cap = sourcebase.DupPos(t.pom.Positions, value, ast.NewSourceAstSome(value))
	}
	return slice
}

func (t *ParseTreeTranslator) VisitSeqUpdExp(ctx *gobra.SeqUpdExpContext) interface{} {
    var clauses []*ast.PGhostCollectionUpdateClause
    for _,upd:=range ctx.AllSeqUpdClause() {
        left:=ptVisit[ast.PExpression](t,upd.Expression(0))
        right:=ptVisit[ast.PExpression](t,upd.Expression(1))
        clauses=append(clauses,ptAt(t,&ast.PGhostCollectionUpdateClause{Left:left,Right:right},upd))
    }
    // Updates retains the mapped Vector; neither the wrapper nor the
    // Vector itself has a position in this source production.
    return ptUpdates{upd:ast.NewSourceGhostCollectionUpdateClausesVectorFromMapped(clauses)}
}

//region Ghost primary expressions

func (t *ParseTreeTranslator) VisitRange(ctx *gobra.RangeContext) interface{} {
	res := t.VisitChildren(ctx)
	var kind string
	var low, high ast.PExpression
	if !ptMatch(res, ptBind(&kind), "[", ptBind(&low), "..", ptBind(&high), "]") {
		panic(ptMatchError(res))
	}
	seqRange := ptAt(t, &ast.PRangeSequence{Low: low, High: high}, ctx)
	switch kind {
	case "seq":
		return seqRange
	case "set":
		return ast.Init(&ast.PSetConversion{Exp: seqRange})
	case "mset":
		return ast.Init(&ast.PMultisetConversion{Exp: seqRange})
	}
	panic(ptMatchError(kind))
}

// ptCallArgument matches `keyword ( expression )`.
func ptCallArgument(res any, keyword string) ast.PExpression {
	var expr ast.PExpression
	if !ptMatch(res, keyword, "(", ptBind(&expr), ")") {
		panic(ptMatchError(res))
	}
	return expr
}

// ptTypeArgument matches `keyword [ type ]`.
func ptTypeArgument(res any, keyword string) ast.PType {
	var typ ast.PType
	if !ptMatch(res, keyword, "[", ptBind(&typ), "]") {
		panic(ptMatchError(res))
	}
	return typ
}

func (t *ParseTreeTranslator) VisitTypeOf(ctx *gobra.TypeOfContext) interface{} {
	return ast.Init(&ast.PTypeOf{Exp: ptCallArgument(t.VisitChildren(ctx), "typeOf")})
}

func (t *ParseTreeTranslator) VisitTypeExpr(ctx *gobra.TypeExprContext) interface{} {
	return ast.Init(&ast.PTypeExpr{Typ: ptTypeArgument(t.VisitChildren(ctx), "type")})
}

func (t *ParseTreeTranslator) VisitIsComparable(ctx *gobra.IsComparableContext) interface{} {
	return ast.Init(&ast.PIsComparable{Exp: ptCallArgument(t.VisitChildren(ctx), "isComparable")})
}

func (t *ParseTreeTranslator) VisitLow(ctx *gobra.LowContext) interface{} {
	return ast.Init(&ast.PLow{Exp: ptCallArgument(t.VisitChildren(ctx), "low")})
}

func (t *ParseTreeTranslator) VisitLowc(ctx *gobra.LowcContext) interface{} {
	res := t.VisitChildren(ctx)
	if ptMatch(res, "lowContext", "(", ")") {
		return ast.Init(&ast.PLowContext{})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitHyperRelExpr(ctx *gobra.HyperRelExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var expr ast.PExpression
	var lit *ast.PIntLit
	if ptMatch(res, "rel", "(", ptBind(&expr), ",", ptBind(&lit), ")") {
		return ast.Init(&ast.PRel{Exp: expr, Lit: lit})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitQuantification(ctx *gobra.QuantificationContext) interface{} {
	res := t.VisitChildren(ctx)
	var quantifier string
	var vars ast.SourceBoundVariablesVector
	var triggers ast.SourceTriggerListVector
	var body ast.PExpression
	if !ptMatch(res, ptBind(&quantifier), ptBind(&vars), ":", ":", ptBind(&triggers), ptBind(&body)) {
		panic(ptMatchError(res))
	}
	switch quantifier {
	case "forall":
		return ast.Init(&ast.PForall{Vars: vars, Triggers: triggers, Body: body})
	case "exists":
		return ast.Init(&ast.PExists{Vars: vars, Triggers: triggers, Body: body})
	}
	panic(ptMatchError(quantifier))
}

func (t *ParseTreeTranslator) VisitSConversion(ctx *gobra.SConversionContext) interface{} {
	exp := ptVisit[ast.PExpression](t, ctx.Expression())
	switch ctx.GetKind().GetTokenType() {
	case gobra.GobraParserSEQ:
		return ast.Init(&ast.PSequenceConversion{Exp: exp})
	case gobra.GobraParserSET:
		return ast.Init(&ast.PSetConversion{Exp: exp})
	case gobra.GobraParserMSET:
		return ast.Init(&ast.PMultisetConversion{Exp: exp})
	case gobra.GobraParserDICT:
		return ast.Init(&ast.PMathMapConversion{Exp: exp})
	}
	panic(ptMatchError(ctx.GetKind().GetTokenType()))
}

func (t *ParseTreeTranslator) VisitOptionNone(ctx *gobra.OptionNoneContext) interface{} {
	return ast.Init(&ast.POptionNone{T: ptTypeArgument(t.VisitChildren(ctx), "none")})
}

func (t *ParseTreeTranslator) VisitOptionSome(ctx *gobra.OptionSomeContext) interface{} {
	return ast.Init(&ast.POptionSome{Exp: ptCallArgument(t.VisitChildren(ctx), "some")})
}

func (t *ParseTreeTranslator) VisitOptionGet(ctx *gobra.OptionGetContext) interface{} {
	return ast.Init(&ast.POptionGet{Exp: ptCallArgument(t.VisitChildren(ctx), "get")})
}

func (t *ParseTreeTranslator) VisitPermission(ctx *gobra.PermissionContext) interface{} {
	res := t.VisitChildren(ctx)
	switch res {
	case "writePerm":
		return ast.Init(&ast.PFullPerm{})
	case "noPerm":
		return ast.Init(&ast.PNoPerm{})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitOld(ctx *gobra.OldContext) interface{} {
	expr := ptVisit[ast.PExpression](t, ctx.Expression())
	if ctx.OldLabelUse() == nil {
		// old ( <expr> )
		return ptAt(t, &ast.POld{Operand: expr}, ctx)
	}
	// old [<label>] ( <expr )
	name := ast.PLabelNodeLhsLabel
	if use := ctx.OldLabelUse().LabelUse(); use != nil {
		name = use.IDENTIFIER().GetText()
	}
	return ptAt(t, &ast.PLabeledOld{Label: ptAt(t, &ast.PLabelUse{Name: name}, ctx), Operand: expr}, ctx)
}

func (t *ParseTreeTranslator) VisitBefore(ctx *gobra.BeforeContext) interface{} {
	return ast.Init(&ast.PBefore{Operand: ptCallArgument(t.VisitChildren(ctx), "before")})
}

func (t *ParseTreeTranslator) VisitBoundVariables(ctx *gobra.BoundVariablesContext) interface{} {
	lists:=ptDirectList[ast.SourceBoundVariablesVector](t,ctx.AllBoundVariableDecl())
    var flat []*ast.PBoundVariable
    for _,list:=range lists { flat=append(flat,list.Values()...) }
    return ast.NewSourceBoundVariablesVectorFromBuilderResult(flat)
}

func (t *ParseTreeTranslator) VisitBoundVariableDecl(ctx *gobra.BoundVariableDeclContext) interface{} {
	typ := ptVisit[ast.PType](t, ctx.ElementType().Type_())
	var vars []*ast.PBoundVariable
	for _, id := range t.idnDef.list(ctx.AllIDENTIFIER()) {
		vars = append(vars, ptAtNode(t, &ast.PBoundVariable{Id: id, Typ: ptCopy(t, typ)}, id))
	}
	return ast.NewSourceBoundVariablesVectorFromMapped(vars)
}

func (t *ParseTreeTranslator) VisitTriggers(ctx *gobra.TriggersContext) interface{} {
    values:=ptVisitList[*ast.PTrigger](t,ctx.AllTrigger())
    vector:=ast.NewSourceTriggerListVectorFromVisited(values)
    if vector.Len()==0 { return vector }
    return sourcebase.DupRangePos(t.pom.Positions,values[0],values[len(values)-1],vector)
}

func (t *ParseTreeTranslator) VisitTrigger(ctx *gobra.TriggerContext) interface{} {
	// Source Vector.map of the expression contexts: an ordinary, unpositioned result.
	return ast.Init(&ast.PTrigger{Exps: ast.NewSourceTriggerExpressionsVectorFromMapped(ptVisitList[ast.PExpression](t, ctx.AllExpression()))})
}

func (t *ParseTreeTranslator) VisitAccess(ctx *gobra.AccessContext) interface{} {
	res := t.VisitChildren(ctx)
	var expr, perm ast.PExpression
	switch {
	case ptMatch(res, "acc", "(", ptBind(&expr), ")"):
		perm = ptAtNode(t, &ast.PImplicitFullPerm{}, expr)
	case ptMatch(res, "acc", "(", ptBind(&expr), ",", ptBind(&perm), ")"):
		if blank, ok := perm.(*ast.PBlankIdentifier); ok {
			perm = ptAtNode(t, &ast.PWildcardPerm{}, blank)
		}
	default:
		panic(t.failure(ctx, ""))
	}
	return ptAt(t, &ast.PAccess{Exp: expr, Perm: perm}, ctx)
}

//endregion
//endregion
//region Binary and Unary Expressions

func (t *ParseTreeTranslator) visitBinaryExpr(ctx antlr.ParserRuleContext) ast.PExpression {
	res := t.VisitChildren(ctx)
	var left, right ast.PExpression
	var op string
	if !ptMatch(res, ptBind(&left), ptBind(&op), ptBind(&right)) {
		panic(ptMatchError(res))
	}
	binary, ok := BinOp["'"+op+"'"]
	if !ok {
		panic(t.failure(ctx, "invalid binary expression"))
	}
	return ptAt(t, binary(left, right), ctx)
}

func (t *ParseTreeTranslator) VisitOrExpr(ctx *gobra.OrExprContext) interface{} {
	return t.visitBinaryExpr(ctx)
}

func (t *ParseTreeTranslator) VisitP41Expr(ctx *gobra.P41ExprContext) interface{} {
	return t.visitBinaryExpr(ctx)
}

func (t *ParseTreeTranslator) VisitP42Expr(ctx *gobra.P42ExprContext) interface{} {
	return t.visitBinaryExpr(ctx)
}

func (t *ParseTreeTranslator) VisitAddExpr(ctx *gobra.AddExprContext) interface{} {
	return t.visitBinaryExpr(ctx)
}

func (t *ParseTreeTranslator) VisitMulExpr(ctx *gobra.MulExprContext) interface{} {
	return t.visitBinaryExpr(ctx)
}

func (t *ParseTreeTranslator) VisitRelExpr(ctx *gobra.RelExprContext) interface{} {
	return t.visitBinaryExpr(ctx)
}

func (t *ParseTreeTranslator) VisitAndExpr(ctx *gobra.AndExprContext) interface{} {
	return t.visitBinaryExpr(ctx)
}

func (t *ParseTreeTranslator) VisitImplication(ctx *gobra.ImplicationContext) interface{} {
	return t.visitBinaryExpr(ctx)
}

func (t *ParseTreeTranslator) VisitUnaryExpr(ctx *gobra.UnaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var op string
	var expr ast.PExpression
	if !ptMatch(res, ptBind(&op), ptBind(&expr)) {
		panic(ptMatchError(res))
	}
	zero := func() ast.PExpression {
		return ptAt(t, &ast.PIntLit{Lit: new(big.Int), Base: util.Decimal}, ctx)
	}
	switch op {
	case "+":
		return ptAt(t, &ast.PAdd{Left: zero(), Right: expr}, ctx)
	case "-":
		return ptAt(t, &ast.PSub{Left: zero(), Right: expr}, ctx)
	}
	return ptAt(t, t.unaryOp(op, ctx)(expr), ctx)
}

func (t *ParseTreeTranslator) unaryOp(op string, ctx antlr.ParserRuleContext) func(ast.PExpression) ast.PExpression {
	unary, ok := UnaryOp["'"+op+"'"]
	if !ok {
		panic(t.failure(ctx, "invalid unary expression"))
	}
	return unary
}

func (t *ParseTreeTranslator) VisitTernaryExpr(ctx *gobra.TernaryExprContext) interface{} {
	res := t.VisitChildren(ctx)
	var cond, thn, els ast.PExpression
	if ptMatch(res, ptBind(&cond), "?", ptBind(&thn), ":", ptBind(&els)) {
		return ptAt(t, &ast.PConditional{Cond: cond, Thn: thn, Els: els}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitUnfolding(ctx *gobra.UnfoldingContext) interface{} {
	pred := ptVisit[*ast.PPredicateAccess](t, ctx.PredicateAccess())
	return ptAt(t, &ast.PUnfolding{Pred: pred, Op: ptVisit[ast.PExpression](t, ctx.Expression())}, ctx)
}

func (t *ParseTreeTranslator) VisitAsserting(ctx *gobra.AssertingContext) interface{} {
	ass := ptVisit[ast.PExpression](t, ctx.Assertion())
	return ptAt(t, &ast.PAsserting{Ass: ass, Op: ptVisit[ast.PExpression](t, ctx.Expression())}, ctx)
}

func (t *ParseTreeTranslator) VisitLet(ctx *gobra.LetContext) interface{} {
	ass := ptVisit[*ast.PShortVarDecl](t, ctx.ShortVarDecl())
	return ptAt(t, &ast.PLet{Ass: ass, Op: ptVisit[ast.PExpression](t, ctx.Expression())}, ctx)
}

//endregion
//endregion
//region Statements

func (t *ParseTreeTranslator) VisitStatement(ctx *gobra.StatementContext) interface{} {
	res := t.VisitChildren(ctx)
	// Declaration statements are wrapped in sequences to constitute a statement
	if decls, ok := res.(ast.SourceStatementVector); ok {
		return ptAt(t, &ast.PSeq{Stmts: decls}, ctx)
	}
	if stmt, ok := res.(ast.PStatement); ok {
		return stmt
	}
	panic(t.unexpected(ctx))
}

func (t *ParseTreeTranslator) VisitEmptyStmt(ctx *gobra.EmptyStmtContext) interface{} {
	return ptAt(t, &ast.PEmptyStmt{}, ctx)
}

func (t *ParseTreeTranslator) VisitLabeledStmt(ctx *gobra.LabeledStmtContext) interface{} {
	label := ptAt(t, &ast.PLabelDef{Name: ptString(ctx.IDENTIFIER())}, ctx.IDENTIFIER())
	stmt := ptVisitOrElse[ast.PStatement](t, ctx.Statement(), ptAtNode(t, &ast.PEmptyStmt{}, label))
	return ptAt(t, &ast.PLabeledStmt{Label: label, Stmt: stmt}, ctx)
}

func (t *ParseTreeTranslator) visitLabelUse(node antlr.TerminalNode) *ast.PLabelUse {
	return ptAt(t, &ast.PLabelUse{Name: ptString(node)}, node)
}

func (t *ParseTreeTranslator) VisitExpressionStmt(ctx *gobra.ExpressionStmtContext) interface{} {
	return ptAt(t, &ast.PExpressionStmt{Exp: ptVisit[ast.PExpression](t, ctx.Expression())}, ctx)
}

func (t *ParseTreeTranslator) VisitSendStmt(ctx *gobra.SendStmtContext) interface{} {
	res := t.VisitChildren(ctx)
	var channel, msg ast.PExpression
	if ptMatch(res, ptBind(&channel), "<-", ptBind(&msg)) {
		return ptAt(t, &ast.PSendStmt{Channel: channel, Msg: msg}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitIncDecStmt(ctx *gobra.IncDecStmtContext) interface{} {
	assignee, ok := ptVisit[ast.PExpression](t, ctx.Expression()).(ast.PAssignee)
	if !ok {
		panic(t.failure(ctx.Expression(), "Increment/Decrement-statements must have an assignee as operand."))
	}
	var op ast.PAssOp = &ast.PAddOp{}
	term := ctx.PLUS_PLUS()
	if term == nil {
		op, term = &ast.PSubOp{}, ctx.MINUS_MINUS()
	}
	one := ptAt(t, &ast.PIntLit{Lit: big.NewInt(1), Base: util.Decimal}, term)
	return ptAt(t, &ast.PAssignmentWithOp{Right: one, Op: ptAt(t, op, term), Left: assignee}, ctx)
}

func (t *ParseTreeTranslator) VisitAssignment(ctx *gobra.AssignmentContext) interface{} {
	left := t.assignees(ctx.ExpressionList(0))
	list := ctx.ExpressionList(1)
	right := ast.NewSourceAssignmentRightVectorFromMapped(t.expressions(list))
	if list != nil {
		p := t.positionable(list)
		t.pom.Positions.SetStart(right, p.StartPos())
		t.pom.Positions.SetFinish(right, p.EndPos())
	}
	assOp := ctx.Assign_op().GetAss_op()
	if assOp == nil {
		return ptAt(t, &ast.PAssignment{Right: right, Left: left}, ctx)
	}
	var op ast.PAssOp
	switch assOp.GetTokenType() {
	case gobra.GobraParserPLUS:
		op = &ast.PAddOp{}
	case gobra.GobraParserMINUS:
		op = &ast.PSubOp{}
	case gobra.GobraParserSTAR:
		op = &ast.PMulOp{}
	case gobra.GobraParserDIV:
		op = &ast.PDivOp{}
	case gobra.GobraParserMOD:
		op = &ast.PModOp{}
	case gobra.GobraParserAMPERSAND:
		op = &ast.PBitAndOp{}
	case gobra.GobraParserOR:
		op = &ast.PBitOrOp{}
	case gobra.GobraParserCARET:
		op = &ast.PBitXorOp{}
	case gobra.GobraParserBIT_CLEAR:
		op = &ast.PBitClearOp{}
	case gobra.GobraParserLSHIFT:
		op = &ast.PShiftLeftOp{}
	case gobra.GobraParserRSHIFT:
		op = &ast.PShiftRightOp{}
	default:
		panic(ptMatchError(assOp.GetTokenType()))
	}
	if right.Len() != 1 {
		panic(t.failure(ctx.ExpressionList(0), "Assignments with operators can only have exactly one right-hand expression."))
	}
	if left.Len() != 1 {
		panic(t.failure(ctx.ExpressionList(0), "Assignments with operators can only have exactly one left-hand expression."))
	}
	return ptAt(t, &ast.PAssignmentWithOp{Right: right.At(0), Op: ast.Init(op), Left: left.At(0)}, ctx)
}

//region If and Switch statements

func (t *ParseTreeTranslator) VisitIfStmt(ctx *gobra.IfStmtContext) interface{} {
	// Capture the full if-else context chain before visiting its clauses.
	var current gobra.IIfStmtContext = ctx
	ifclauses := []gobra.IIfStmtContext{current}
	for current.IfStmt() != nil {
		current = current.IfStmt()
		ifclauses = append(ifclauses, current)
	}
	ifs := make([]*ast.PIfClause, len(ifclauses))
	for i, clause := range ifclauses {
		ifs[i] = t.visitIfClause(clause)
	}
	ifVector := ast.NewSourceIfClausesVectorFromMapped(ifs)
	var els ast.SourceAstOption[*ast.PBlock]
	if current.Block(1) != nil {
		els = ast.NewSourceAstSome(ptDirect[*ast.PBlock](t, current.Block(1)))
	} else { els=ast.NewSourceAstNone[*ast.PBlock]() }
	return ptAt(t, &ast.PIfStmt{Ifs: ifVector, Els: els}, ctx)
}

func (t *ParseTreeTranslator) visitIfClause(clause gobra.IIfStmtContext) *ast.PIfClause {
	pre := ptVisitSourceSimpleStmtOption(t, clause.SimpleStmt())
	expr := ptVisit[ast.PExpression](t, clause.Expression())
	// Emit a warning about syntax allowed by Gobra, but not by Go
	if clause.Expression().GetStop().GetTokenType() == gobra.GobraParserR_CURLY {
		t.warn(clause.Expression(), "struct literals at the end of if clauses must be surrounded by parentheses!")
	}
	block := ptDirect[*ast.PBlock](t, clause.Block(0))
	return ptAt(t, &ast.PIfClause{Pre: pre, Condition: expr, Body: block}, clause)
}

func (t *ParseTreeTranslator) VisitExprSwitchStmt(ctx *gobra.ExprSwitchStmtContext) interface{} {
	stmt := &ast.PExprSwitchStmt{Pre: ptVisitSourceSimpleStmtOption(t, ctx.SimpleStmt())}
	// if the switch has no expression, generate a bool lit
	stmt.Exp = ptVisitOrElse[ast.PExpression](t, ctx.Expression(), ptAt(t, &ast.PBoolLit{Lit: true}, ctx.SWITCH()))
	// iterate through the clauses, partitioning them into normal cases and the default case
	var dflt []*ast.PBlock
	var cases []*ast.PExprSwitchCase
	for _, clause := range ctx.AllExprCaseClause() {
		if clause.ExprSwitchCase().DEFAULT() != nil {
			dflt = append(dflt, t.visitExprDefaultClause(clause).Body)
		} else {
			cases = append(cases, ptVisit[*ast.PExprSwitchCase](t, clause))
		}
	}
	stmt.Dflt=ast.NewSourceSwitchDefaultBlocksVectorFromBuilderResult(dflt)
	stmt.Cases=ast.NewSourceExprSwitchCasesVectorFromBuilderResult(cases)
	return ptAt(t, stmt, ctx)
}

func (t *ParseTreeTranslator) visitExprDefaultClause(ctx gobra.IExprCaseClauseContext) *ast.PExprSwitchDflt {
	return ptAt(t, &ast.PExprSwitchDflt{Body: ptAt(t, &ast.PBlock{Stmts: t.blockStatements(ctx.StatementList())}, ctx)}, ctx)
}

func (t *ParseTreeTranslator) VisitExprCaseClause(ctx *gobra.ExprCaseClauseContext) interface{} {
	list := ctx.ExprSwitchCase().ExpressionList()
	left := ast.NewSourceExprSwitchCaseLeftVectorFromMapped(t.expressions(list))
	if list != nil {
		p := t.positionable(list)
		t.pom.Positions.SetStart(left, p.StartPos())
		t.pom.Positions.SetFinish(left, p.EndPos())
	}
	body := ptAt(t, &ast.PBlock{Stmts: t.blockStatements(ctx.StatementList())}, ctx)
	return ptAt(t, &ast.PExprSwitchCase{Left: left, Body: body}, ctx)
}

func (t *ParseTreeTranslator) VisitTypeSwitchStmt(ctx *gobra.TypeSwitchStmtContext) interface{} {
	stmt := &ast.PTypeSwitchStmt{Pre: ptVisitSourceSimpleStmtOption(t, ctx.SimpleStmt())}
	guard := ctx.TypeSwitchGuard()
	if guard.IDENTIFIER() != nil {
		stmt.Binder = ast.NewSourceAstSome(t.idnDef.get(guard.IDENTIFIER()))
	} else { stmt.Binder=ast.NewSourceAstNone[*ast.PIdnDef]() }
	stmt.Exp = ptVisit[ast.PExpression](t, guard.PrimaryExpr())
	// iterate through the cases and partition them into normal cases and the default case
	var dflt []*ast.PBlock
	var cases []*ast.PTypeSwitchCase
	for _, clause := range ctx.AllTypeCaseClause() {
		if clause.TypeSwitchCase().DEFAULT() != nil { // default : <statements>
			dflt = append(dflt, t.visitTypeDefaultClause(clause).Body)
		} else { // case <types> : <statements>
			cases = append(cases, ptDirect[*ast.PTypeSwitchCase](t, clause))
		}
	}
	stmt.Dflt=ast.NewSourceSwitchDefaultBlocksVectorFromBuilderResult(dflt)
	stmt.Cases=ast.NewSourceTypeSwitchCasesVectorFromBuilderResult(cases)
	return ptAt(t, stmt, ctx)
}

func (t *ParseTreeTranslator) VisitTypeList(ctx *gobra.TypeListContext) interface{} {
	visited := ptVisitList[ast.PType](t, ctx.AllType_())
	// Widen the type vector only after the type visits; nil is a
	// predeclared identifier and not itself a PType.
	types := make([]ast.PExpressionOrType, len(visited))
	for i, typ := range visited {
		types[i] = typ
	}
	// visitListNode positions the actual mapped Vector by the first/last
	// visited type; widening the static element type does not copy it.
	vector := ast.NewSourceTypeSwitchCaseLeftVectorFromBuilderResult(types)
	if vector.Len()!=0 {
		sourcebase.DupRangePos(t.pom.Positions,vector.At(0),vector.At(vector.Len()-1),vector)
	}
	// Appending the first nil literal creates a new, unpositioned vector.
	if len(ctx.AllNIL_LIT()) != 0 {
		nilLit := ptAt(t, &ast.PNilLit{}, ctx.NIL_LIT(0))
		return ast.NewSourceTypeSwitchCaseLeftVectorFromBuilderResult(append(vector.Values(), nilLit))
	}
	return vector
}

func (t *ParseTreeTranslator) VisitTypeCaseClause(ctx *gobra.TypeCaseClauseContext) interface{} {
	// Construct the block before choosing its positioning context.
	block := ast.Init(&ast.PBlock{Stmts: t.blockStatements(ctx.StatementList())})
	// If we have no statement list, we need to position at the context.
	var where antlr.ParserRuleContext = ctx
	if ctx.StatementList() != nil {
		where = ctx.StatementList()
	}
	body := ptAt(t, block, where)
	left := ptDirect[ast.SourceTypeSwitchCaseLeftVector](t, ctx.TypeSwitchCase().TypeList())
	return ptAt(t, &ast.PTypeSwitchCase{Left: left, Body: body}, ctx)
}

// visitTypeDefaultClause throws for a default clause without statements, as Scala does: it
// positions the body at the missing statement list.
func (t *ParseTreeTranslator) visitTypeDefaultClause(ctx gobra.ITypeCaseClauseContext) *ast.PTypeSwitchDflt {
	body := ptAt(t, &ast.PBlock{Stmts: t.blockStatements(ctx.StatementList())}, ctx.StatementList())
	return ptAt(t, &ast.PTypeSwitchDflt{Body: body}, ctx)
}

//endregion
//region For statements

func (t *ParseTreeTranslator) VisitSpecForStmt(specCtx *gobra.SpecForStmtContext) interface{} {
	// Visit the loop specifications
	spec := ptDirect[*ast.PLoopSpec](t, specCtx.LoopSpec())
	// Focus on the for statement now.
	ctx := specCtx.ForStmt()
	block := ptDirect[*ast.PBlock](t, ctx.Block())
	if ctx.Expression() != nil {
		// for <expression> {...}
		return ptAt(t, &ast.PForStmt{Pre: ast.NewSourceAstNone[ast.PSimpleStmt](), Cond: ptVisit[ast.PExpression](t, ctx.Expression()), Post: ast.NewSourceAstNone[ast.PSimpleStmt](), Spec: spec, Body: block}, specCtx)
	}
	if clause := ctx.ForClause(); clause != nil {
		// for (<pre> ;)? <cond>? ; <post>? {...}
		stmt := &ast.PForStmt{Spec: spec, Body: block}
		stmt.Pre = ptVisitSourceSimpleStmtOption(t, clause.GetInitStmt())
		if clause.Expression() != nil {
			stmt.Cond = ptVisit[ast.PExpression](t, clause.Expression())
		} else {
			// if there is no condition, generated a true literal
			stmt.Cond = ptAt(t, &ast.PBoolLit{Lit: true}, clause.Eos(0))
		}
		stmt.Post = ptVisitSourceSimpleStmtOption(t, clause.GetPostStmt())
		return ptAt(t, stmt, specCtx)
	}
	clause := ctx.RangeClause()
	if clause == nil {
		// for { }
		return ptAt(t, &ast.PForStmt{Pre: ast.NewSourceAstNone[ast.PSimpleStmt](), Cond: ptAt(t, &ast.PBoolLit{Lit: true}, ctx.FOR()), Post: ast.NewSourceAstNone[ast.PSimpleStmt](), Spec: spec, Body: block}, specCtx)
	}
	// for <assignees (:= | =)>? range <expr> (with enumerated)?
	expr := ptAt(t, ptVisit[ast.PExpression](t, clause.Expression()), clause)
	rng := ptAt(t, &ast.PRange{Exp: expr, Enumerated: t.enumerated(clause)}, clause)
	if clause.DECLARE_ASSIGN() != nil {
		// :=
		idns := ptDirect[ptAddressableIdns](t, clause.MaybeAddressableIdentifierList())
		vars := ast.NewSourceUnkLikeIdVectorFromMapped(t.idnUnkLike.list(idns.ids))
		return ptAt(t, &ast.PShortForRange{Range: rng, Shorts: vars, Addressable: idns.addressable, Spec: spec, Body: block}, specCtx)
	}
	// =
	assignees := t.assignees(clause.ExpressionList())
	if assignees.Len() == 0 {
		assignees = ast.NewSourceAssigneeVectorFromBuilderResult([]ast.PAssignee{ptAt(t, &ast.PBlankIdentifier{}, clause)})
	}
	return ptAt(t, &ast.PAssForRange{Range: rng, Ass: assignees, Spec: spec, Body: block}, specCtx)
}

// enumerated will be used no matter what, so we just make it a wildcard if it is not present in
// the range clause.
func (t *ParseTreeTranslator) enumerated(clause gobra.IRangeClauseContext) ast.PUnkLikeId {
	res := t.VisitChildren(clause)
	blank := func(v any) bool { return ptString(v) == "_" }
	switch {
	case ptMatch(res, ptAny, ptAny, "range", ptAny, "with", blank), ptMatch(res, "range", ptAny, "with", blank):
		return ptAt(t, &ast.PWildcard{}, clause.IDENTIFIER())
	case ptMatch(res, ptAny, ptAny, "range", ptAny), ptMatch(res, "range", ptAny):
		return ptAt(t, &ast.PWildcard{}, clause)
	}
	// As in Scala, `with` without an identifier fails on the missing terminal.
	return t.idnUnk.get(clause.IDENTIFIER())
}

func (t *ParseTreeTranslator) VisitTerminationMeasure(ctx *gobra.TerminationMeasureContext) interface{} {
	cond := ast.NewSourceAstNone[ast.PExpression]()
	if expression := ctx.Expression(); expression != nil {
		value := ptVisit[ast.PExpression](t, expression)
		cond = sourcebase.DupPos(t.pom.Positions, value, ast.NewSourceAstSome(value))
	}
	list := ctx.ExpressionList()
	exprs := t.expressions(list)
	tuple := ast.NewSourceMeasureTupleVectorFromMapped(exprs)
	if list != nil {
		p := t.positionable(list)
		t.pom.Positions.SetStart(tuple, p.StartPos())
		t.pom.Positions.SetFinish(tuple, p.EndPos())
	}
	if len(exprs) == 1 {
		if _, ok := exprs[0].(*ast.PBlankIdentifier); ok {
			return ptAt(t, &ast.PWildcardMeasure{Cond: cond}, ctx)
		}
	}
	measure := &ast.PTupleTerminationMeasure{Tuple: tuple, Cond: cond}
	if len(exprs) != 0 {
		return ptAt(t, measure, ctx)
	}
	switch parent := ctx.GetParent().(type) {
	case *gobra.SpecStatementContext:
		return ptAt(t, measure, parent.DEC())
	case *gobra.LoopSpecContext:
		return ptAt(t, measure, parent.DEC())
	default:
		panic(ptMatchError(parent))
	}
}

func (t *ParseTreeTranslator) VisitLoopSpec(ctx *gobra.LoopSpecContext) interface{} {
	spec := &ast.PLoopSpec{Invariants: ast.NewSourceLoopInvariantsVectorFromMapped(ptVisitList[ast.PExpression](t, ctx.AllExpression())), TerminationMeasure: ast.NewSourceAstNone[ast.PTerminationMeasure]()}
	if ctx.TerminationMeasure() != nil {
		measure := ptDirect[ast.PTerminationMeasure](t, ctx.TerminationMeasure())
		spec.TerminationMeasure = sourcebase.DupPos(t.pom.Positions, measure, ast.NewSourceAstSome(measure))
	}
	return ptAt(t, spec, ctx)
}

//endregion
//region Communication statements

func (t *ParseTreeTranslator) VisitGoStmt(ctx *gobra.GoStmtContext) interface{} {
	res := t.VisitChildren(ctx)
	var expr ast.PExpression
	if ptMatch(res, "go", ptBind(&expr)) {
		return ptAt(t, &ast.PGoStmt{Exp: expr}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitSelectStmt(ctx *gobra.SelectStmtContext) interface{} {
    // The source finishes mapping all communication clauses before any collect.
    // This transient list has no source position or external occurrence use.
    clauses:=ptDirectList[ast.PSelectClause](t,ctx.AllCommClause())
    var sendValues []*ast.PSelectSend
    for _,clause:=range clauses { if v,ok:=clause.(*ast.PSelectSend);ok { sendValues=append(sendValues,v) } }
    send:=ast.NewSourceSelectSendVectorFromBuilderResult(sendValues)
    var recValues []*ast.PSelectRecv
    for _,clause:=range clauses { if v,ok:=clause.(*ast.PSelectRecv);ok { recValues=append(recValues,v) } }
    rec:=ast.NewSourceSelectRecvVectorFromBuilderResult(recValues)
    var arecValues []*ast.PSelectAssRecv
    for _,clause:=range clauses { if v,ok:=clause.(*ast.PSelectAssRecv);ok { arecValues=append(arecValues,v) } }
    arec:=ast.NewSourceSelectAssRecvVectorFromBuilderResult(arecValues)
    var srecValues []*ast.PSelectShortRecv
    for _,clause:=range clauses { if v,ok:=clause.(*ast.PSelectShortRecv);ok { srecValues=append(srecValues,v) } }
    srec:=ast.NewSourceSelectShortRecvVectorFromBuilderResult(srecValues)
    var dfltValues []*ast.PSelectDflt
    for _,clause:=range clauses { if v,ok:=clause.(*ast.PSelectDflt);ok { dfltValues=append(dfltValues,v) } }
    dflt:=ast.NewSourceSelectDfltVectorFromBuilderResult(dfltValues)
    return ptAt(t,&ast.PSelectStmt{Send:send,Rec:rec,ARec:arec,SRec:srec,Dflt:dflt},ctx)
}

func (t *ParseTreeTranslator) VisitCommClause(ctx *gobra.CommClauseContext) interface{} {
	stmts := t.blockStatements(ctx.StatementList())
	var body *ast.PBlock
	if stmts.Len() == 0 {
		body = ptAt(t, &ast.PBlock{Stmts: stmts}, ctx.COLON())
	} else {
		body = ptAt(t, &ast.PBlock{Stmts: stmts}, ctx.StatementList())
	}
	if send := ctx.CommCase().SendStmt(); send != nil {
		return ast.Init(&ast.PSelectSend{Send: ptVisit[*ast.PSendStmt](t, send), Body: body})
	}
	recvStmt := ctx.CommCase().RecvStmt()
	if recvStmt == nil {
		return ptAt(t, &ast.PSelectDflt{Body: body}, ctx)
	}
	recv, ok := ptVisit[ast.PExpression](t, recvStmt.GetRecvExpr()).(*ast.PReceive)
	if !ok {
		panic(t.failure(ctx, "Receive expression required."))
	}
	switch {
	case recvStmt.ASSIGN() != nil:
		return ptAt(t, &ast.PSelectAssRecv{Recv: recv, Ass: t.assignees(recvStmt.ExpressionList()), Body: body}, ctx)
	case recvStmt.DECLARE_ASSIGN() != nil:
		shorts := ast.NewSourceIdnUnkVectorFromMapped(t.idnUnk.list(ptIdentifiers(recvStmt.IdentifierList())))
		return ptAt(t, &ast.PSelectShortRecv{Recv: recv, Shorts: shorts, Body: body}, ctx)
	}
	return ptAt(t, &ast.PSelectRecv{Recv: recv, Body: body}, ctx)
}

//endregion
//region Controlflow statements

func (t *ParseTreeTranslator) VisitReturnStmt(ctx *gobra.ReturnStmtContext) interface{} {
	res := t.VisitChildren(ctx)
	var exps []ast.PExpression
	if res == "return" {
		return ptAt(t, &ast.PReturn{Exps: ast.NewSourceMeasureTupleVectorFromMapped(nil)}, ctx)
	}
	if ptMatch(res, "return", ptBindVector(&exps)) {
		// The expression-list visitor maps and positions the retained Vector.
		retained := ast.NewSourceMeasureTupleVectorFromMapped(exps)
		if list := ctx.ExpressionList(); list != nil {
			p := t.positionable(list)
			t.pom.Positions.SetStart(retained, p.StartPos())
			t.pom.Positions.SetFinish(retained, p.EndPos())
		}
		return ptAt(t, &ast.PReturn{Exps: retained}, ctx)
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitBreakStmt(ctx *gobra.BreakStmtContext) interface{} {
	var label ast.SourceAstOption[*ast.PLabelUse]
	if ctx.IDENTIFIER()!=nil {
		label=ast.NewSourceAstSome(t.visitLabelUse(ctx.IDENTIFIER()))
	} else {
		label=ast.NewSourceAstNone[*ast.PLabelUse]()
	}
	return ptAt(t, &ast.PBreak{Label: label}, ctx)
}

func (t *ParseTreeTranslator) VisitContinueStmt(ctx *gobra.ContinueStmtContext) interface{} {
	var label ast.SourceAstOption[*ast.PLabelUse]
	if ctx.IDENTIFIER()!=nil {
		label=ast.NewSourceAstSome(t.visitLabelUse(ctx.IDENTIFIER()))
	} else {
		label=ast.NewSourceAstNone[*ast.PLabelUse]()
	}
	return ptAt(t, &ast.PContinue{Label: label}, ctx)
}

func (t *ParseTreeTranslator) VisitGotoStmt(ctx *gobra.GotoStmtContext) interface{} {
	return ptAt(t, &ast.PGoto{Label: t.visitLabelUse(ctx.IDENTIFIER())}, ctx)
}

func (t *ParseTreeTranslator) VisitCriticalStmt(ctx *gobra.CriticalStmtContext) interface{} {
	expr := ptVisit[ast.PExpression](t, ctx.Expression())
	return ptAt(t, &ast.PCritical{Expr: expr, Stmts: t.blockStatements(ctx.StatementList())}, ctx)
}

func (t *ParseTreeTranslator) VisitFallthroughStmt(ctx *gobra.FallthroughStmtContext) interface{} {
	panic(t.failure(ctx, "Fallthrough statements are not supported"))
}

func (t *ParseTreeTranslator) VisitDeferStmt(ctx *gobra.DeferStmtContext) interface{} {
	res := t.VisitChildren(ctx)
	var deferred ast.PDeferrable
	var expr ast.PExpression
	var pred *ast.PPredicateAccess
	switch {
	case ptMatch(res, "defer", ptBind(&expr)):
		deferred = expr
	case ptMatch(res, "defer", "fold", ptBind(&pred)):
		deferred = ptAt(t, &ast.PFold{Exp: pred}, ctx)
	case ptMatch(res, "defer", "unfold", ptBind(&pred)):
		deferred = ptAt(t, &ast.PUnfold{Exp: pred}, ctx)
	default:
		panic(ptMatchError(res))
	}
	return ptAt(t, &ast.PDeferStmt{Exp: deferred}, ctx)
}

//endregion
//region Ghost statements

func (t *ParseTreeTranslator) VisitExplicitGhostStatement(ctx *gobra.ExplicitGhostStatementContext) interface{} {
	res := t.VisitChildren(ctx)
	var stmt ast.PStatement
	if ptMatch(res, "ghost", ptBind(&stmt)) {
		return ast.Init(&ast.PExplicitGhostStatement{Actual: stmt})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitFoldStatement(ctx *gobra.FoldStatementContext) interface{} {
	res := t.VisitChildren(ctx)
	var pred *ast.PPredicateAccess
	switch {
	case ptMatch(res, "fold", ptBind(&pred)):
		return ast.Init(&ast.PFold{Exp: pred})
	case ptMatch(res, "unfold", ptBind(&pred)):
		return ast.Init(&ast.PUnfold{Exp: pred})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitPkgInvStatement(ctx *gobra.PkgInvStatementContext) interface{} {
	return ptAt(t, &ast.POpenDupPkgInv{}, ctx)
}

func (t *ParseTreeTranslator) VisitAssignSuchThatStatement(ctx *gobra.AssignSuchThatStatementContext) interface{} {
	left := t.idnDef.get(ctx.IDENTIFIER())
	typ := ptVisit[ast.PType](t, ctx.Type_())
	return ptAt(t, &ast.PAssignSuchThat{Left: left, Typ: typ, Cond: ptVisit[ast.PExpression](t, ctx.Expression())}, ctx)
}

func (t *ParseTreeTranslator) VisitFriendPkgDecl(ctx *gobra.FriendPkgDeclContext) interface{} {
	path := t.importPath(ctx.ImportPath())
	return ptAt(t, &ast.PFriendPkgDecl{Path: path, Assertion: ptVisit[ast.PExpression](t, ctx.Assertion())}, ctx)
}

func (t *ParseTreeTranslator) importPath(ctx gobra.IImportPathContext) string {
	return ptDirect[*ast.PStringLit](t, ctx.String_()).Lit.UTF8()
}

func (t *ParseTreeTranslator) VisitProofStatement(ctx *gobra.ProofStatementContext) interface{} {
	res := t.VisitChildren(ctx)
	var kind string
	var expr ast.PExpression
	if !ptMatch(res, ptBind(&kind), ptBind(&expr)) {
		panic(ptMatchError(res))
	}
	switch kind {
	case "refute":
		return ast.Init(&ast.PRefute{Exp: expr})
	case "assume":
		return ast.Init(&ast.PAssume{Exp: expr})
	case "inhale":
		return ast.Init(&ast.PInhale{Exp: expr})
	case "exhale":
		return ast.Init(&ast.PExhale{Exp: expr})
	}
	panic(ptMatchError(kind))
}

func (t *ParseTreeTranslator) VisitAssertStatement(ctx *gobra.AssertStatementContext) interface{} {
	res := t.VisitChildren(ctx)
	var expr ast.PExpression
	var block *ast.PBlock
	switch {
	case ptMatch(res, "assert", ptBind(&expr)):
		return ast.Init(&ast.PAssert{Exp: expr})
	case ptMatch(res, "assert", ptBind(&expr), "by", ptBind(&block)):
		return ast.Init(&ast.PAssertByProof{Exp: expr, Block: block})
	case ptMatch(res, "assert", ptBind(&expr), "by", "contra", ptBind(&block)):
		return ast.Init(&ast.PAssertByContra{Exp: expr, Block: block})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitStatementWithSpec(ctx *gobra.StatementWithSpecContext) interface{} {
	res := t.VisitChildren(ctx)
	var spec *ast.PFunctionSpec
	var body ast.PStatement
	if ptMatch(res, ptBind(&spec), ptBind(&body)) {
		return ast.Init(&ast.POutline{Body: body, Spec: spec})
	}
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitOutlineStatement(ctx *gobra.OutlineStatementContext) interface{} {
	res := t.VisitChildren(ctx)
	var stmts ast.SourceStatementVector
    if ptMatch(res, ptAny, ptAny, ptBind(&stmts), ptAny) {
        return ast.Init(&ast.PSeq{Stmts:stmts})
    }
    // an outline block with an empty body (`outline ( )`) has no statementList child
    if ptMatch(res,ptAny,ptAny,ptAny) {
        return ast.Init(&ast.PSeq{Stmts:ast.NewSourceStatementVectorFromBuilderResult(nil)})
    }
	panic(ptMatchError(res))
}

func (t *ParseTreeTranslator) VisitPredicateAccess(ctx *gobra.PredicateAccessContext) interface{} {
	switch n := t.VisitChildren(ctx).(type) {
	case *ast.PInvoke:
		return ast.Init(&ast.PPredicateAccess{Pred: n, Perm: ptAtNode(t, &ast.PImplicitFullPerm{}, n)})
	case *ast.PAccess:
		if invoke, ok := n.Exp.(*ast.PInvoke); ok {
			return ast.Init(&ast.PPredicateAccess{Pred: invoke, Perm: n.Perm})
		}
	}
	panic(t.failure(ctx, "Expected invocation"))
}

func (t *ParseTreeTranslator) VisitApplyStmt(ctx *gobra.ApplyStmtContext) interface{} {
	res := t.VisitChildren(ctx)
	var wand *ast.PMagicWand
	if ptMatch(res, "apply", ptBind(&wand)) {
		return ptAt(t, &ast.PApplyWand{Wand: wand}, ctx)
	}
	panic(t.failure(ctx, "expected a magic wand but instead got "+ptString(res)))
}

func (t *ParseTreeTranslator) VisitPackageStmt(ctx *gobra.PackageStmtContext) interface{} {
	res := t.VisitChildren(ctx)
	var wand *ast.PMagicWand
	var block *ast.PBlock
	switch {
	case ptMatch(res, "package", ptBind(&wand)):
		return ptAt(t, &ast.PPackageWand{Wand: wand, ProofScript: ast.NewSourceAstNone[*ast.PBlock]()}, ctx)
	case ptMatch(res, "package", ptBind(&wand), ptBind(&block)):
		return ptAt(t, &ast.PPackageWand{Wand: wand, ProofScript: ast.NewSourceAstSome(block)}, ctx)
	}
	if children, ok := res.([]any); ok && len(children) >= 2 {
		panic(t.failure(ctx, "expected a magic wand but instead got "+ptString(children[1])))
	}
	panic(ptMatchError(res))
}

//endregion
//endregion
//region Packages

func (t *ParseTreeTranslator) VisitSourceFile(ctx *gobra.SourceFileContext) interface{} {
	return ptAt(t, &ast.PProgram{
		PackageClause: ptVisit[*ast.PPackageClause](t, ctx.PackageClause()),
		PkgInvariants: t.pkgInvariants(ctx.AllPkgInvariant()),
		Imports:       t.programImports(ctx.AllImportDecl()),
		Friends:       t.friendPkgDecls(ctx.AllFriendPkgDecl()),
		Declarations:  t.programDeclarations(ctx.AllMember()),
	}, ctx)
}

func (t *ParseTreeTranslator) VisitPreamble(ctx *gobra.PreambleContext) interface{} {
	return ptAt(t, &ast.PPreamble{
		PackageClause: ptVisit[*ast.PPackageClause](t, ctx.PackageClause()),
		PkgInvariants: t.pkgInvariants(ctx.AllPkgInvariant()),
		Imports:       t.programImports(ctx.AllImportDecl()),
		Friends:       t.friendPkgDecls(ctx.AllFriendPkgDecl()),
		Positions:     t.pom,
	}, ctx)
}

// Source visitListNode retains the actual nonempty vector and positions
// it from its first node's start to its final node's finish. Empty Vector0
// is shared and receives no position from visitListNode.
func (t *ParseTreeTranslator) pkgInvariants(ctxs []gobra.IPkgInvariantContext) ast.SourcePkgInvariantsVector {
    values:=ptVisitList[*ast.PPkgInvariant](t,ctxs)
    vector:=ast.NewSourcePkgInvariantsVectorFromMapped(values)
    if vector.Len()==0 { return vector }
    return sourcebase.DupRangePos(t.pom.Positions,values[0],values[len(values)-1],vector)
}
func (t *ParseTreeTranslator) friendPkgDecls(ctxs []gobra.IFriendPkgDeclContext) ast.SourceFriendPkgDeclsVector {
    values:=ptVisitList[*ast.PFriendPkgDecl](t,ctxs)
    vector:=ast.NewSourceFriendPkgDeclsVectorFromMapped(values)
    if vector.Len()==0 { return vector }
    return sourcebase.DupRangePos(t.pom.Positions,values[0],values[len(values)-1],vector)
}

func (t *ParseTreeTranslator) VisitPkgInvariant(ctx *gobra.PkgInvariantContext) interface{} {
	inv := ptVisit[ast.PExpression](t, ctx.Assertion())
	return ptAt(t, &ast.PPkgInvariant{Inv: inv, Duplicable: ctx.DUPLICABLE() != nil}, ctx)
}

func (t *ParseTreeTranslator) VisitImportPre(ctx *gobra.ImportPreContext) interface{} {
	return ptVisit[ast.PExpression](t, ctx.Expression())
}

func (t *ParseTreeTranslator) VisitPackageClause(ctx *gobra.PackageClauseContext) interface{} {
	id := ptAt(t, &ast.PPkgDef{Name: ctx.GetPackageName().GetText()}, ctx)
	return ptAt(t, &ast.PPackageClause{ID: id}, ctx)
}

// Source visitListNode: map visits in order, retain the actual Vector
// once, and assign the head-start/last-finish range only when nonempty.
func ptVisitImportPres(t *ParseTreeTranslator,ctxs []gobra.IImportPreContext) ast.SourceImportPresVector {
    values:=ptVisitList[ast.PExpression](t,ctxs)
    vector:=ast.NewSourceImportPresVectorFromVisited(values)
    if vector.Len()==0 { return vector }
    return sourcebase.DupRangePos(t.pom.Positions,values[0],values[len(values)-1],vector)
}

// Source flatMap visits declarations and consumes each yielded vector in
// order; the final result is unpositioned, even if it has just one import.
func (t *ParseTreeTranslator) programImports(ctxs []gobra.IImportDeclContext) ast.SourceProgramImportsVector {
    var imports []ast.PImport
    for _,ctx:=range ctxs {
        imports=append(imports,ptDirect[ast.SourceProgramImportsVector](t,ctx).Values()...)
    }
    return ast.NewSourceProgramImportsVectorFromBuilderResult(imports)
}

func (t *ParseTreeTranslator) VisitImportDecl(ctx *gobra.ImportDeclContext) interface{} {
    values:=ptVisitList[ast.PImport](t,ctx.AllImportSpec())
    imports:=ast.NewSourceProgramImportsVectorFromMapped(values)
    if imports.Len()!=0 {
        imports=sourcebase.DupRangePos(t.pom.Positions,values[0],values[len(values)-1],imports)
    }
	importPres := ptVisitImportPres(t, ctx.AllImportPre())
	if importPres.Len() == 0 {
		return imports
	}
	if imports.Len() != 1 {
		/* The following is rejected:
		 *   importRequires P
		 *   import (
		 *      "pkg1"
		 *      "pkg2"
		 *   )
		 */
		panic(t.failure(ctx, "An import declaration can have import preconditions only when it lists a single package"))
	}
	if imports.At(0).ImportPres().Len() != 0 {
		/* The following is rejected:
		 *   importRequires P
		 *   import (
		 *       importRequires Q
		 *       "pkg1"
		 *   )
		 */
		panic(t.failure(ctx, "An import declaration can have import preconditions only when the single package that is listed does not have import preconditions"))
	}
	/* if there is only a single importSpec and the importDecl has specification,
	 * then update the specification of the importSpec with the one from the importDecl.
	 * In other words, the following
	 *   importRequires P
	 *   import (
	 *       "pkg1"
	 *   )
	 * is transformed into
	 *   import (
	 *       importRequires P
	 *       pkg1"
	 *   )
	 * This makes it easier to find the import precondition of a PImport later on (in particular, we do not need to find
	 * the parent of the PImport to find its import preconditions)
	 */
	var updated ast.PImport
	switch i := imports.At(0).(type) {
	case *ast.PUnqualifiedImport:
		updated = &ast.PUnqualifiedImport{Path: i.Path, Pres: importPres}
	case *ast.PExplicitQualifiedImport:
		updated = &ast.PExplicitQualifiedImport{Qualifier: i.Qualifier, Path: i.Path, Pres: importPres}
	case *ast.PImplicitQualifiedImport:
		updated = &ast.PImplicitQualifiedImport{Path: i.Path, Pres: importPres}
	default:
		panic(ptViolation("Found unexpected import clause " + i.String()))
	}
	return ast.NewSourceProgramImportsVectorFromMapped([]ast.PImport{ptAtNode(t, updated, imports.At(0))})
}

func (t *ParseTreeTranslator) VisitImportSpec(ctx *gobra.ImportSpecContext) interface{} {
	// Get the actual path
	path := t.importPath(ctx.ImportPath())
	importPres := ptVisitImportPres(t, ctx.AllImportPre())
	if ctx.DOT() != nil {
		// . "<path>"
		return ptAt(t, &ast.PUnqualifiedImport{Path: path, Pres: importPres}, ctx)
	}
	if ctx.IDENTIFIER() != nil {
		// (<identifier> | _) "<path>"
		return ptAt(t, &ast.PExplicitQualifiedImport{Qualifier: t.idnDefLike.get(ctx.IDENTIFIER()), Path: path, Pres: importPres}, ctx)
	}
	return ptAt(t, &ast.PImplicitQualifiedImport{Path: path, Pres: importPres}, ctx)
}

// Source visitSourceFile: evaluate each visitMember and append its existing
// declaration-as-member ABI projection in flatMap order, then publish the
// final unpositioned Vector builder result.
func (t *ParseTreeTranslator) programDeclarations(ctxs []gobra.IMemberContext) ast.SourceProgramDeclarationsVector {
    var members []ast.PMember
    for _,ctx:=range ctxs {
        members=append(members,ptDirect[[]ast.PMember](t,ctx)...)
    }
    return ast.NewSourceProgramDeclarationsVectorFromBuilderResult(members)
}

func (t *ParseTreeTranslator) VisitMember(ctx *gobra.MemberContext) interface{} {
	return ptMembers(t.VisitChildren(ctx))
}

//endregion
//region Rules without a translation of their own

func (t *ParseTreeTranslator) VisitMatchStmt_(ctx *gobra.MatchStmt_Context) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitAuxiliaryStatement(ctx *gobra.AuxiliaryStatementContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitGhostPrimaryExpr(ctx *gobra.GhostPrimaryExprContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitOldLabelUse(ctx *gobra.OldLabelUseContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitLabelUse(ctx *gobra.LabelUseContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitSeqUpdClause(ctx *gobra.SeqUpdClauseContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitGhostTypeLit(ctx *gobra.GhostTypeLitContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitBackendAnnotationEntry(ctx *gobra.BackendAnnotationEntryContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitListOfValues(ctx *gobra.ListOfValuesContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitBackendAnnotationList(ctx *gobra.BackendAnnotationListContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitBackendAnnotation(ctx *gobra.BackendAnnotationContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitSpecStatement(ctx *gobra.SpecStatementContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitAssertion(ctx *gobra.AssertionContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitSelection(ctx *gobra.SelectionContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitPredicateBody(ctx *gobra.PredicateBodyContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitParameterDecl(ctx *gobra.ParameterDeclContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitPrimaryExpr_(ctx *gobra.PrimaryExpr_Context) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitNewExpr(ctx *gobra.NewExprContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitMakeExpr(ctx *gobra.MakeExprContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitGhostPrimaryExpr_(ctx *gobra.GhostPrimaryExpr_Context) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitMethodPrimaryExpr(ctx *gobra.MethodPrimaryExprContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitOperandPrimaryExpr(ctx *gobra.OperandPrimaryExprContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitConversionPrimaryExpr(ctx *gobra.ConversionPrimaryExprContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitType_(ctx *gobra.Type_Context) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitTypeLit(ctx *gobra.TypeLitContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitLiteralType(ctx *gobra.LiteralTypeContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitLowSliceArgument(ctx *gobra.LowSliceArgumentContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitHighSliceArgument(ctx *gobra.HighSliceArgumentContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitCapSliceArgument(ctx *gobra.CapSliceArgumentContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitAssign_op(ctx *gobra.Assign_opContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitRangeClause(ctx *gobra.RangeClauseContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitImportPath(ctx *gobra.ImportPathContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitDeclaration(ctx *gobra.DeclarationContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitSimpleStmt(ctx *gobra.SimpleStmtContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitSwitchStmt(ctx *gobra.SwitchStmtContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitExprSwitchCase(ctx *gobra.ExprSwitchCaseContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitTypeSwitchGuard(ctx *gobra.TypeSwitchGuardContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitTypeSwitchCase(ctx *gobra.TypeSwitchCaseContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitCommCase(ctx *gobra.CommCaseContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitRecvStmt(ctx *gobra.RecvStmtContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitForStmt(ctx *gobra.ForStmtContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitForClause(ctx *gobra.ForClauseContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitArrayLength(ctx *gobra.ArrayLengthContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitElementType(ctx *gobra.ElementTypeContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitNonNamedType(ctx *gobra.NonNamedTypeContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitLiteral(ctx *gobra.LiteralContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitIndex(ctx *gobra.IndexContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitTypeAssertion(ctx *gobra.TypeAssertionContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitReceiverType(ctx *gobra.ReceiverTypeContext) interface{} { return t.VisitChildren(ctx) }
func (t *ParseTreeTranslator) VisitEos(ctx *gobra.EosContext) interface{} { return t.VisitChildren(ctx) }

//endregion
//region Visitor overrides

// VisitTerminal passes identifiers up so they can be handled by the invoking rule.
func (t *ParseTreeTranslator) VisitTerminal(node antlr.TerminalNode) interface{} {
	if node.GetSymbol().GetTokenType() == gobra.GobraParserIDENTIFIER {
		return node
	}
	return node.GetText()
}

func (t *ParseTreeTranslator) VisitErrorNode(antlr.ErrorNode) interface{} { return nil }

// VisitChildren returns the results of all children, or the only result unwrapped.
func (t *ParseTreeTranslator) VisitChildren(node antlr.RuleNode) interface{} {
	ctx, ok := node.(antlr.ParserRuleContext)
	if !ok {
		panic(ptViolation("Expected ParserRuleContext, but got " + ptString(node)))
	}
	results := make([]any, 0, ctx.GetChildCount())
	for _, child := range ctx.GetChildren() {
		results = append(results, t.Visit(child.(antlr.ParseTree)))
	}
	// make sure to avoid nested vectors of single items
	if len(results) == 1 {
		return results[0]
	}
	if len(results) == 3 && results[0] == "(" && results[2] == ")" {
		return results[1]
	}
	return results
}

// Visit positions the result at the visited tree, if the result can be positioned.
func (t *ParseTreeTranslator) Visit(tree antlr.ParseTree) interface{} {
	res := tree.Accept(t)
	if node, ok := res.(ast.PNode); ok {
		ptAt(t, node, tree)
	}
	return res
}

//endregion
//region Visitor helpers

// ptVisit visits a node, positions the result and casts it.
func ptVisit[T any](t *ParseTreeTranslator, ctx antlr.ParserRuleContext) T { return t.Visit(ctx).(T) }

// ptDirect calls the visitor method of ctx itself, which does not position the result.
func ptDirect[T any](t *ParseTreeTranslator, ctx antlr.ParserRuleContext) T {
	return ctx.Accept(t).(T)
}

// ptVisitOrdinaryOption marks the source unpositioned Some/None in
// ConstSpec and VarSpec (Scala 752, 808).
func ptVisitOrdinaryOption[T ast.PNode](t *ParseTreeTranslator, ctx antlr.ParserRuleContext) ast.SourceAstOption[T] {
	if ctx == nil {
		return ast.NewSourceAstNone[T]()
	}
	return ast.NewSourceAstSome(ptVisit[T](t, ctx))
}

// Source visitNodeOrNone for the actual optional simple statements. The
// freshly constructed Some receives the positioned child span in the same
// retained parser Positions owner; None is the shared source object.
func ptVisitSourceSimpleStmtOption(t *ParseTreeTranslator, ctx antlr.ParserRuleContext) ast.SourceAstOption[ast.PSimpleStmt] {
	if ctx==nil { return ast.NewSourceAstNone[ast.PSimpleStmt]() }
	value:=ptVisit[ast.PSimpleStmt](t,ctx)
	return sourcebase.DupPos(t.pom.Positions,value,ast.NewSourceAstSome(value))
}

// ptVisitOption mirrors the distinct source visitNodeOrNone (2605–2608).
func ptVisitOption[T ast.PNode](t *ParseTreeTranslator, ctx antlr.ParserRuleContext) ast.AstOption[T] {
	if ctx == nil {
		return ast.NewAstNone[T]()
	}
	return ptSomeForPosition(t, ptVisit[T](t, ctx))
}

func ptVisitOrElse[T ast.PNode](t *ParseTreeTranslator, ctx antlr.ParserRuleContext, otherwise T) T {
	value := ptVisitOption[T](t, ctx)
	if value.Defined {
		return value.Value
	}
	return otherwise
}

// Source Some(value).pos(): distinguish this construction from plain Some.
// Actual occurrence identity and position duplication remain pending;
// the current value-only carrier has no independently addressable key.
func ptSomeForPosition[T ast.PNode](_ *ParseTreeTranslator, value T) ast.AstOption[T] {
	return ast.NewAstSome(value)
}

// Source MethodImplementationProof 1051–1053 assigns the body Some its
// constituent pair's range, not the position of the pair object. The
// fresh retained Some itself receives those two source entries.
func ptSomeForBodyRange(t *ParseTreeTranslator, value ptBody) ast.SourceAstOption[ptBody] {
	return sourcebase.DupRangePos(t.pom.Positions,value.First(),value.Second(),ast.NewSourceAstSome(value))
}

func ptVisitList[T any, C antlr.ParserRuleContext](t *ParseTreeTranslator, ctxs []C) []T {
	nodes := make([]T, len(ctxs))
	for i, ctx := range ctxs {
		nodes[i] = ptVisit[T](t, ctx)
	}
	return nodes
}

func ptDirectList[T any, C antlr.ParserRuleContext](t *ParseTreeTranslator, ctxs []C) []T {
	nodes := make([]T, len(ctxs))
	for i, ctx := range ctxs {
		nodes[i] = ptDirect[T](t, ctx)
	}
	return nodes
}

func ptFlatten[T any](lists [][]T) []T {
	var flat []T
	for _, list := range lists {
		flat = append(flat, list...)
	}
	return flat
}

//endregion
//region Pattern matching

// ptMatch matches the results of VisitChildren against one pattern per child. A string matches
// itself; a func(any) bool decides, and may bind the child. Bindings of a failed match are
// meaningless.
func ptMatch(res any, patterns ...any) bool {
	children, ok := res.([]any)
	if !ok || len(children) != len(patterns) {
		return false
	}
	for i, pattern := range patterns {
		if matches, ok := pattern.(func(any) bool); ok {
			if !matches(children[i]) {
				return false
			}
		} else if children[i] != pattern {
			return false
		}
	}
	return true
}

// ptNested matches a child that is itself a vector of children.
func ptNested(patterns ...any) func(any) bool {
	return func(v any) bool { return ptMatch(v, patterns...) }
}

func ptAny(any) bool { return true }

// ptBind matches and binds a value of type T.
func ptBind[T any](target *T) func(any) bool {
	return func(v any) bool {
		value, ok := v.(T)
		if ok {
			*target = value
		}
		return ok
	}
}

// ptBindVector matches and binds any vector.
func ptBindVector[T any](target *[]T) func(any) bool {
	return func(v any) bool {
		vector, ok := ptVector[T](v)
		if ok {
			*target = vector
		}
		return ok
	}
}

// ptVector views any slice as a []T. As with Scala's erased vectors, only the slice itself is
// tested; an element of another type is a failed cast.
func ptVector[T any](v any) ([]T, bool) {
	if vector, ok := v.([]T); ok {
		return vector, true
	}
	slice := reflect.ValueOf(v)
	if slice.Kind() != reflect.Slice {
		return nil, false
	}
	vector := make([]T, slice.Len())
	for i := range vector {
		vector[i] = slice.Index(i).Interface().(T)
	}
	return vector, true
}

// ptString is Scala's toString of a visitor result.
func ptString(v any) string {
	if v == nil {
		return "null"
	}
	if s, ok := v.(string); ok {
		return s
	}
	if slice := reflect.ValueOf(v); slice.Kind() == reflect.Slice {
		elems := make([]string, slice.Len())
		for i := range elems {
			elems[i] = ptString(slice.Index(i).Interface())
		}
		return "Vector(" + strings.Join(elems, ", ") + ")"
	}
	return fmt.Sprint(v) // AST nodes and terminals are Stringers
}

//endregion
//region Error reporting and positioning

// parseTreeMatchError is the scala.MatchError of a visitor result that no case covers.
type parseTreeMatchError struct{ value any }

func ptMatchError(value any) *parseTreeMatchError { return &parseTreeMatchError{value} }

func (e *parseTreeMatchError) Error() string { return ptString(e.value) }

func ptViolation(msg string) *util.LogicException {
	return util.NewLogicException("Logic error: " + msg)
}

func (t *ParseTreeTranslator) failure(cause any, msg string) *TranslationFailure {
	return &TranslationFailure{Cause: t.positionable(cause), Msg: msg}
}

func (t *ParseTreeTranslator) unexpected(ctx antlr.ParserRuleContext) *util.LogicException {
	return ptViolation(fmt.Sprintf("could not translate '%s', got unexpected production '%s'", ctx.GetText(), ptString(t.VisitChildren(ctx))))
}

func (t *ParseTreeTranslator) warn(cause any, msg string) {
	t.Warnings = append(t.Warnings, &TranslationWarning{Cause: t.positionable(cause), Msg: msg})
}

// The source positionable implicit classes hold four eager vals, not deferred
// queries on the ANTLR tree or token. Retain their values in declaration order.
type ptPositionable struct {
	start, end sourcebase.Position
	name, text string
}
func (p ptPositionable) StartPos() sourcebase.Position { return p.start }
func (p ptPositionable) EndPos() sourcebase.Position { return p.end }
func (p ptPositionable) Name() string { return p.name }
func (p ptPositionable) Text() string { return p.text }

// ptRule positions a rule from its first to its last token.
type ptRule struct { ptPositionable }
func newPTRule(t *ParseTreeTranslator, ctx antlr.ParserRuleContext) ptRule {
	start := newPTToken(t, ctx.GetStart()).StartPos()
	var end sourcebase.Position
	if ctx.GetStop() == nil {
		end = newPTToken(t, ctx.GetStart()).StartPos()
	} else {
		end = newPTToken(t, ctx.GetStop()).EndPos()
	}
	gobra.GobraParserInit()
	name := gobra.GobraParserParserStaticData.RuleNames[ctx.GetRuleIndex()]
	text := ctx.GetText()
	return ptRule{ptPositionable{start: start, end: end, name: name, text: text}}
}

// offsetToPosition is Source.offsetToPosition on the cached line starts.
func (t *ParseTreeTranslator) offsetToPosition(offset int) sourcebase.Position {
	line := sort.SearchInts(t.lineStarts, offset+1)
	if line == 0 {
		return sourcebase.Position{Source: t.source}
	}
	return sourcebase.Position{Line: line, Column: offset - t.lineStarts[line-1] + 1, Source: t.source}
}

type ptToken struct { ptPositionable }
func newPTToken(t *ParseTreeTranslator, tok antlr.Token) ptToken {
	start := t.offsetToPosition(tok.GetStart())
	end := t.offsetToPosition(tok.GetStop() + 1)
	name := ptTokenName(tok)
	text := tok.GetText()
	return ptToken{ptPositionable{start: start, end: end, name: name, text: text}}
}

// Name is Vocabulary.getDisplayName.
func ptTokenName(tok antlr.Token) string {
	gobra.GobraParserInit()
	typ := tok.GetTokenType()
	if typ == antlr.TokenEOF {
		return "EOF"
	}
	for _, names := range [][]string{gobra.GobraParserParserStaticData.LiteralNames, gobra.GobraParserParserStaticData.SymbolicNames} {
		if typ >= 0 && typ < len(names) && names[typ] != "" {
			return names[typ]
		}
	}
	return strconv.Itoa(typ)
}

// positionable accepts rules, terminals and tokens. Terminals are simply positioned at their symbol.
func (t *ParseTreeTranslator) positionable(where any) NamedPositionable {
	switch w := where.(type) {
	case antlr.ParserRuleContext:
		return newPTRule(t, w)
	case antlr.TerminalNode:
		return newPTToken(t, w.GetSymbol())
	case antlr.Token:
		return newPTToken(t, w)
	}
	panic("java.lang.NullPointerException") // an optional rule or terminal that is absent
}

// ptAt initializes node and positions it at a rule, terminal or token, unless it already has a position.
func ptAt[N ast.PNode](t *ParseTreeTranslator, node N, where any) N {
	p := t.positionable(where)
	ast.Init(node)
	t.pom.Positions.SetStart(node, p.StartPos())
	t.pom.Positions.SetFinish(node, p.EndPos())
	return node
}

// ptAtNode initializes node and gives it the position of other.
func ptAtNode[N ast.PNode](t *ParseTreeTranslator, node N, other ast.PNode) N {
	return sourcebase.DupPos(t.pom.Positions, other, ast.Init(node))
}

// ptCopy clones a node that occurs more than once in the AST.
func ptCopy[N ast.PNode](t *ParseTreeTranslator, node N) N { return t.rewriter.DeepClone(node).(N) }

// Named describes the cause of an error message.
type Named interface {
	Name() string
	Text() string
}

// Positionable is any object that can be assigned a start and end in a source.
type Positionable interface {
	StartPos() sourcebase.Position
	EndPos() sourcebase.Position
}

// NamedPositionable is used for error messages, here we need both a position and a name.
type NamedPositionable interface {
	Named
	Positionable
}

func ptErrorSuffix(msg string) string {
	if msg == "" {
		return "."
	}
	return ": " + msg
}

// TranslationFailure aborts a translation. It is thrown by panicking with a pointer.
type TranslationFailure struct {
	Cause NamedPositionable
	Msg   string
}

func (e *TranslationFailure) Error() string {
	return "Translation of " + e.Cause.Name() + " " + e.Cause.Text() + " failed" + ptErrorSuffix(e.Msg)
}

// TranslationWarning is collected in ParseTreeTranslator.Warnings.
type TranslationWarning struct {
	Cause NamedPositionable
	Msg   string
}

func (e *TranslationWarning) Error() string {
	return "Warning in " + e.Cause.Name() + " " + e.Cause.Text() + ptErrorSuffix(e.Msg)
}

// String is Throwable.toString, which Scala's case class inherits.
func (e *TranslationWarning) String() string {
	return "viper.gobra.frontend.TranslationWarning: " + e.Error()
}

// UnsupportedOperatorException reports an operator that Gobra does not support.
type UnsupportedOperatorException struct {
	Cause NamedPositionable
	Typ   string
	Msg   string
}

func (e *UnsupportedOperatorException) Error() string {
	return "Unsupported " + e.Typ + " operation: " + e.Cause.Text() + "."
}

//endregion
