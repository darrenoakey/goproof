package front

import (
	"bytes"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"io/fs"
	"strings"
)

// LoadGobraFile lowers one immutable Gobra v26.09 .gobra snapshot. It accepts
// a restricted scalar fragment: ordinary functions, named bool inputs and
// outputs, Boolean expressions, local assignments, if/else, returns, and
// direct local calls as the sole assignment or return value.
// Direct requires, ensures and assert clauses are single-line expressions;
// old(x) is confined to ensures with a Boolean input parameter as its operand.
// Package constants and compile-time Boolean assertions can use shared
// integer bitwise operations. Straight-line unchecked bitwise assignments
// and assertions are modeled separately with uninterpreted results, not
// a general unchecked machine model. Homogeneous raw pointer packages may
// use the verified heap fragment and Boolean conditional postconditions.
// Imports, other specification constructs, and Go comment annotations are not
// supported. The name is a diagnostic label, never a path opened by this API.
func LoadGobraFile(name string, src []byte) (*Program, error) {
	return LoadGobraSnapshot(name, src, RawOptions{})
}

// RawOptions describes the reference Gobra integer-checking mode. Dynamic
// machine integers are currently supported only with --overflow.
type RawOptions struct {
	Overflow bool
	Int32    bool
}

// LoadGobraSnapshot adds checked scalar integers to the raw Boolean subset.
// Without Overflow integers are unbounded, as in Gobra; each lane that reads them
// says so, and refuses what it cannot decide exactly.
func LoadGobraSnapshot(name string, src []byte, options RawOptions) (*Program, error) {
	if options.Int32 && !options.Overflow {
		return nil, fmt.Errorf("native front: raw --int32 requires --overflow")
	}
	width, arch := 64, "amd64"
	if options.Int32 {
		width, arch = 32, "386"
	}

	if !fs.ValidPath(name) || !strings.HasSuffix(name, ".gobra") {
		return nil, fmt.Errorf("native front: invalid Gobra snapshot name %q", name)
	}
	ts, err := lexGobra(name, src)
	if err != nil {
		return nil, err
	}
	if at, required := rawMainRequires(ts); required {
		return nil, fmt.Errorf("%s: %w", at, ErrMainRequires)
	}
	if !options.Overflow && rawSliceStart(ts) {
		return loadRawSlices(name, src, ts, arch)
	}
	if !options.Overflow && rawJumpStart(ts) {
		if !rawJumps(ts) {
			// Code without a jump or a measure stays with an earlier lane if one
			// accepts it, so that what it decides does not change.
			p, err := loadGobraTokens(name, src, ts, options, width, arch)
			var typed *RawTypeErrors
			if err == nil || errors.As(err, &typed) {
				return p, err
			}
		}
		return loadRawJumps(name, src, ts, arch)
	}
	return loadGobraTokens(name, src, ts, options, width, arch)
}

// loadGobraTokens selects among the lanes that read neither slices nor jumps.
func loadGobraTokens(name string, src []byte, ts []rawToken, options RawOptions, width int, arch string) (*Program, error) {
	if !options.Overflow && rawPermStart(ts) {
		return loadRawPerm(name, src, ts, options)
	}
	if !options.Overflow && rawSharedRecordStart(ts) {
		return loadRawSharedRecords(name, src, ts, options, width, arch)
	}
	if rawSharingStart(ts) {
		return loadRawArrayLocals(name, src, ts, options, width, arch)
	}
	if !options.Overflow && hasRawArrayType(ts) && rawArrayLocalStart(ts) && !arrayInitializerStart(ts) && !rawArraySearchStart(ts) {
		return loadRawArrayLocals(name, src, ts, options, width, arch)
	}
	if hasRawArrayType(ts) && rawArraySearchStart(ts) {
		return loadRawArraySearch(name, src, ts, options)
	}
	if hasRawArrayType(ts) && arrayInitializerStart(ts) {
		return loadRawArrayInitializer(name, src, ts, options)
	}
	if at, ok := rawQuantifiedRecordStart(ts); ok {
		return loadRawQuantifiedRecords(name, src, ts, options, at)
	}
	ghostLoop := false
	for i := range ts {
		if rawGhostLoopKeyword(ts, i) {
			ghostLoop = true
			break
		}
	}
	if rawGhostSnapshot(ts) && !ghostLoop {
		return nil, checkRawGhost(name, src, ts)
	}
	var mode rawScanMode
	body, specs, assertions, err := scanGobra(name, src, ts, options.Overflow, &mode)
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	if mode.ghostLoop.active {
		return loadRawGhostLoop(fset, file, specs, assertions, &mode, options, width)
	}
	if mode.fieldPerm && !options.Overflow {
		return loadRawFieldPerm(fset, file, specs, assertions, nil, options, width, arch)
	}
	if mode.heap {
		return loadRawHeap(fset, file, specs, assertions, options, width, arch)
	}
	if mode.opaque {
		return loadOpaqueRaw(fset, file, specs, assertions, width)
	}
	hasConst, constOnly := rawConstScope(file)
	pure := make(map[int]bool)
	if err := validateRawPure(fset, file, specs, pure, options.Overflow); err != nil {
		return nil, err
	}
	marks := make(map[*ast.EmptyStmt]specification)
	if err := validateGobraAST(fset, file, assertions, marks, options.Overflow || mode.mathArray); err != nil {
		return nil, err
	}
	info := typeInfo()
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", arch)}
	restore, err := markRawAssertionReads(fset, file, marks)
	if err != nil {
		return nil, err
	}
	undoArrayReads := func() {}
	if mode.mathArray {
		undo, checkErr := prepareRawArrayMath(fset, file)
		if checkErr != nil {
			restore()
			return nil, checkErr
		}
		undoArrayReads = undo
	}
	pkg, err := rawConstTypecheck(fset, file, info, cfg, constOnly)
	undoArrayReads()
	restore()
	if err != nil {
		return nil, err
	}
	asserts := make(map[*ast.EmptyStmt]clause, len(marks))
	// Traverse in source order, so unsupported diagnostics are deterministic.
	var assertErr error
	ast.Inspect(file, func(n ast.Node) bool {
		if assertErr != nil {
			return false
		}
		if stmt, ok := n.(*ast.EmptyStmt); ok {
			spec := marks[stmt]
			var c clause
			c, assertErr = parseClauseMode(fset, pkg, stmt.Pos(), spec.pos, spec.arg, nil, !options.Overflow && !mode.mathArray && !hasConst)
			if assertErr == nil && hasConst && !options.Overflow && c.info.Types[c.expr].Value == nil {
				assertErr = unsupported(spec.pos, "raw constant snapshot assertion must have a compile-time Boolean value")
			}
			asserts[stmt] = c
		}
		return true
	})
	if assertErr != nil {
		return nil, assertErr
	}
	calls := newCallCatalog(fset, pkg)
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok {
			continue
		}
		pos := fset.PositionFor(fn.Pos(), false)
		if fn.Body == nil {
			delete(specs, pos.Offset)
			continue // abstract pure declaration: no function, no proof
		}
		calls.add(info, fn, &rawFunctionSpec{clauses: specs[pos.Offset], checkedInteger: options.Overflow, mathematical: mode.mathArray, pureBoolean: pure[pos.Offset] && !options.Overflow, pure: pure[pos.Offset]})
		delete(specs, pos.Offset)
	}
	p := &Program{Package: pkg.Name(), Files: []string{name}}
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok {
			continue
		}
		if fn.Body == nil {
			continue
		}
		f, err := lowerFunction(calls, info, fn, asserts, nil, width)
		if err != nil {
			return nil, err
		}
		if f.HasModularMethods {
			calls.withoutEnsures = true
			strict, err := lowerFunction(calls, info, fn, asserts, nil, width)
			calls.withoutEnsures = false
			if err != nil {
				return nil, err
			}
			f.WithoutEnsures = &strict
		}
		p.Functions = append(p.Functions, f)
	}
	if len(specs) != 0 || len(p.Functions) == 0 {
		return nil, fmt.Errorf("%s: native front: Gobra snapshot has a detached contract or no functions", name)
	}
	if err := p.validateCallDAG(); err != nil {
		return nil, err
	}
	return p, nil
}

type rawFunctionSpec struct {
	clauses        []specification
	checkedInteger bool
	pureBoolean    bool
	pure           bool
	mathematical   bool // Gobra default unchecked int: exact Viper Int.
}

type rawToken struct {
	pos token.Position
	tok token.Token
	lit string
}

// lexGobra applies the raw snapshot limits shared by every native fragment
// and returns Go tokens with exact source positions. Specification comments
// and line directives are never silently ignored.
func lexGobra(name string, src []byte) ([]rawToken, error) {
	if len(src) > 1<<20 {
		return nil, fmt.Errorf("%s: native front: Gobra snapshot exceeds size limit", name)
	}
	lex := token.NewFileSet().AddFile(name, -1, len(src))
	lex.SetLinesForContent(src)
	if bytes.HasPrefix(src, []byte("\uFEFF")) {
		return nil, unsupported(lex.PositionFor(lex.Pos(0), false), "UTF-8 byte order mark is unsupported")
	}
	for i, b := range src {
		if b == '\r' && (i+1 == len(src) || src[i+1] != '\n') {
			return nil, unsupported(lex.PositionFor(lex.Pos(i), false), "only LF and CRLF line endings are supported")
		}
	}
	var s scanner.Scanner
	var lexErr error
	s.Init(lex, src, func(p token.Position, message string) {
		// '?' is a Gobra token but not a Go token. Keep its exact
		// offset and admit it narrowly during contract token validation.
		if p.Offset >= 0 && p.Offset < len(src) && src[p.Offset] == '?' && message == "illegal character U+003F '?'" {
			return
		}
		// '@' marks a shared variable. Only the array local lane reads it;
		// the loader sends every file that contains it there.
		if p.Offset >= 0 && p.Offset < len(src) && src[p.Offset] == '@' && message == "illegal character U+0040 '@'" {
			return
		}
		if lexErr == nil {
			lexErr = unsupported(lex.PositionFor(lex.Pos(p.Offset), false), "%s", message)
		}
	}, scanner.ScanComments)
	var ts []rawToken
	for {
		pos, tok, lit := s.Scan()
		if lexErr != nil {
			return nil, lexErr
		}
		p := lex.PositionFor(pos, false)
		if tok == token.COMMENT {
			_, annotation := specText(lit)
			if annotation || strings.HasPrefix(lit, "/*line ") ||
				strings.HasPrefix(strings.TrimSpace(strings.TrimPrefix(lit, "/*")), "@") || strings.HasPrefix(lit, "//line ") || strings.HasPrefix(lit, "//go:") {
				return nil, unsupported(p, "unsupported comment or directive in raw Gobra")
			}
			continue
		}
		ts = append(ts, rawToken{p, tok, lit})
		if tok == token.EOF {
			break
		}
	}
	return ts, nil
}

// Keep the exact source offsets while delegating the shared executable syntax
// to Go's parser. Contracts are blanked only when followed by a top-level func;
// each assertion becomes a single marker that must parse as a block statement.
// No unrecognized text is erased, and the markers must all be consumed.
func scanGobra(name string, src []byte, ts []rawToken, checkedInteger bool, mode *rawScanMode) ([]byte, map[int][]specification, map[int]specification, error) {
	hasConst := false
	for i, t := range ts {
		hasConst = hasConst || t.tok == token.CONST
		mode.heap = mode.heap || t.tok == token.IDENT && t.lit == "acc" || rawQuestion(t)
		// Record-field lane dispatch: field selectors, address-of inside
		// acc(...), and fresh record allocations never occur in the scalar
		// heap or bitwise fragments, so they select the field loader. A
		// bare & (bitwise and) deliberately does not.
		mode.fieldPerm = mode.fieldPerm || t.tok == token.PERIOD ||
			(t.tok == token.AND && i > 1 && ts[i-2].tok == token.IDENT && ts[i-2].lit == "acc" && ts[i-1].tok == token.LPAREN) ||
			(t.tok == token.AND && i+2 < len(ts) && ts[i+1].tok == token.IDENT && ts[i+2].tok == token.LBRACE)
		if rawGhostLoopKeyword(ts, i) && !mode.ghostLoop.active {
			mode.ghostLoop = rawGhostLoopScan{active: true, first: t.pos, decls: make(map[int]token.Position), invariants: make(map[int][]specification)}
		}
	}

	mode.mathArray = !checkedInteger && !mode.heap && !mode.fieldPerm && !mode.ghostLoop.active && hasRawArrayType(ts)
	if !checkedInteger && !hasConst && !mode.heap && !mode.mathArray {
		for _, t := range ts {
			if opaqueOperator(t.tok) != token.ILLEGAL || rawConstOp(t.tok) {
				mode.opaque = true
				break
			}
		}
	}

	body := bytes.Clone(src)
	specs := make(map[int][]specification)
	assertions := make(map[int]specification)
	var pending []specification
	depth := 0
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		if next, handled, err := rawGhostLoopToken(ts, i, src, body, depth, &mode.ghostLoop); err != nil {
			return nil, nil, nil, err
		} else if handled {
			i = next
			continue
		}
		if t.tok == token.IDENT && (t.lit == "requires" || t.lit == "ensures" || t.lit == "assert") {
			isAssert := t.lit == "assert"
			if (isAssert && depth < 1) || (!isAssert && (depth != 0 || i == 0 || ts[i-1].tok != token.SEMICOLON)) {
				return nil, nil, nil, unsupported(t.pos, "misplaced %s clause", t.lit)
			}
			start := t.pos.Offset + len(t.lit)
			end := start
			j := i + 1
			for ; ts[j].tok != token.SEMICOLON && ts[j].tok != token.RBRACE && ts[j].tok != token.EOF; j++ {
				x := ts[j]
				allowed := gobraTermToken(x, checkedInteger || mode.mathArray, hasConst || mode.opaque)
				if mode.mathArray && x.tok == token.IDENT && x.lit == "len" {
					allowed = true
				}
				if mode.heap && !isAssert {
					allowed = rawHeapContractToken(x, t.lit)
				}
				if mode.fieldPerm && (x.tok == token.AND || x.tok == token.PERIOD || x.tok == token.INT) {
					allowed = true
				}
				if mode.fieldPerm && isAssert && (x.tok == token.COMMA || x.tok == token.QUO || x.tok == token.IDENT && x.lit == "acc") {
					allowed = true
				}
				// `_` is a wildcard amount; the record loader accepts it nowhere else.
				if mode.fieldPerm && !isAssert && x.tok == token.IDENT && x.lit == "_" {
					allowed = true
				}
				if x.pos.Line != t.pos.Line || !allowed {
					return nil, nil, nil, unsupported(x.pos, "unsupported token in raw %s clause", t.lit)
				}
				end = x.pos.Offset + len(x.tok.String())
				if x.tok == token.IDENT || x.tok == token.INT || rawQuestion(x) {
					end = x.pos.Offset + len(x.lit)
				}
			}
			if end == start {
				return nil, nil, nil, unsupported(t.pos, "%s requires a Boolean expression", t.lit)
			}
			q := specification{t.lit, strings.TrimSpace(string(src[start:end])), t.pos}
			if isAssert {
				assertions[t.pos.Offset] = q
			} else {
				if ts[j].tok != token.SEMICOLON {
					return nil, nil, nil, unsupported(t.pos, "raw contract must end in a statement separator")
				}
				pending = append(pending, q)
				if ts[j].lit == ";" {
					end = ts[j].pos.Offset + 1
				}
			}
			for k := t.pos.Offset; k < end; k++ {
				body[k] = ' '
			}
			if isAssert {
				body[t.pos.Offset] = '0'
			}
			i = j - 1 // Process the separator or closing brace on the next iteration.
			continue
		}
		if t.tok == token.IDENT && t.lit == "pure" {
			if depth != 0 || i == 0 || ts[i-1].tok != token.SEMICOLON || i+1 >= len(ts) || ts[i+1].tok != token.FUNC || ts[i+1].pos.Line != t.pos.Line {
				return nil, nil, nil, unsupported(t.pos, "raw pure modifier must directly precede a top-level function")
			}
			pending = append(pending, specification{kind: "pure", pos: t.pos})
			copy(body[t.pos.Offset:t.pos.Offset+len(t.lit)], "    ")
			continue
		}

		if len(pending) > 0 && t.tok != token.SEMICOLON {
			if depth != 0 || t.tok != token.FUNC {
				return nil, nil, nil, unsupported(pending[0].pos, "raw contract must immediately precede an ordinary function")
			}
			specs[t.pos.Offset] = pending
			pending = nil
		}
		if mode.fieldPerm {
			switch t.tok {
			case token.TYPE, token.STRUCT, token.PERIOD, token.AND:
				continue
			}
		}
		switch t.tok {
		case token.LBRACE:
			depth++
		case token.RBRACE:
			depth--
		case token.PACKAGE, token.FUNC, token.RETURN, token.DEFER, token.IF, token.ELSE, token.LPAREN, token.RPAREN,
			token.ASSIGN, token.DEFINE, token.COMMA, token.SEMICOLON, token.NOT, token.EQL, token.NEQ,
			token.LAND, token.LOR, token.EOF:
		case token.IDENT:
			heapNil := mode.heap && t.lit == "nil"
			if mode.mathArray && t.lit == "len" {
				continue
			}
			if t.lit != "true" && t.lit != "false" && !gobraIdentifier(t.lit) && !heapNil {
				return nil, nil, nil, unsupported(t.pos, "unsupported Gobra identifier %q", t.lit)
			}
		default:
			if !checkedInteger && !mode.heap && !mode.ghostLoop.active && !mode.opaque && (t.tok == token.FOR || t.tok == token.BREAK || t.tok == token.CONTINUE) {
				continue
			}
			if mode.ghostLoop.active && rawGhostLoopExecutableToken(t) {
				continue
			}
			allowedInteger := (checkedInteger || mode.heap || mode.fieldPerm || mode.mathArray) && gobraIntToken(t)
			if mode.heap && t.tok == token.VAR {
				continue
			}
			allowedConstant := hasConst && rawConstantToken(t)
			if mode.opaque && (rawConstantToken(t) || opaqueOperator(t.tok) != token.ILLEGAL) {
				continue
			}
			if (checkedInteger || mode.mathArray) && (t.tok == token.LBRACK || t.tok == token.RBRACK) {
				continue
			}
			if checkedInteger && !mode.heap && rawRecordToken(t, depth) {
				continue
			}
			if !allowedInteger && !allowedConstant {
				return nil, nil, nil, unsupported(t.pos, "unsupported token %s in raw scalar code", t.tok)
			}
		}
	}
	if len(pending) != 0 {
		return nil, nil, nil, unsupported(pending[0].pos, "detached raw contract")
	}
	if len(mode.ghostLoop.pending) != 0 {
		return nil, nil, nil, unsupported(mode.ghostLoop.pending[0].pos, "raw loop invariant must directly precede a for statement")
	}
	return body, specs, assertions, nil
}

func rawConstantToken(t rawToken) bool {
	if t.tok == token.INT {
		return rawConstantLiteral(t.lit)
	}
	return t.tok == token.CONST || rawConstOp(t.tok) || (gobraIntToken(t) && !checkedCompoundToken(t.tok))
}

func gobraTermToken(t rawToken, checkedInteger, hasConst bool) bool {
	if hasConst && t.tok != token.CONST && rawConstantToken(t) {
		return true
	}
	if checkedInteger && gobraIntToken(t) && !checkedCompoundToken(t.tok) {
		return true
	}
	switch t.tok {
	case token.IDENT:
		return t.lit == "old" || t.lit == "true" || t.lit == "false" || gobraIdentifier(t.lit)
	case token.LPAREN, token.RPAREN, token.NOT, token.EQL, token.NEQ, token.LAND, token.LOR, token.GTR:
		return true // Go scans Gobra's ==> as adjacent == and > tokens.
	}
	return false
}

func checkedCompoundToken(t token.Token) bool {
	switch t {
	case token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN, token.QUO_ASSIGN, token.REM_ASSIGN:
		return true
	}
	return false
}

func gobraIntToken(t rawToken) bool {
	switch t.tok {
	case token.INT:
		for _, ch := range t.lit {
			if ch < '0' || ch > '9' {
				return false
			}
		}
		return len(t.lit) == 1 || t.lit[0] != '0'
	case token.ADD, token.SUB, token.MUL, token.QUO, token.REM, token.LSS, token.LEQ, token.GTR, token.GEQ,
		token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN, token.QUO_ASSIGN, token.REM_ASSIGN:
		return true
	}
	return false
}

func gobraScalarType(name string, checkedInteger bool) bool {
	if name == "bool" {
		return true
	}
	if !checkedInteger {
		return false
	}
	switch name {
	case "int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64":
		return true
	}
	return false
}

func gobraIdentifier(s string) bool {
	switch s {
	// v26.09 Gobra lexer keywords outside the supported fragment, plus
	// unsupported predeclared names. Do not treat them as ordinary Go names.
	case "assert", "refute", "assume", "inhale", "exhale", "contra", "by", "requires", "preserves",
		"ensures", "invariant", "decreases", "pure", "implements", "as", "old", "before", "forall", "exists",
		"acc", "fold", "unfold", "unfolding", "asserting", "let", "in", "ghost", "elem", "subset", "union",
		"intersection", "setminus", "apply", "seq", "set", "mset", "dict", "option", "gpointer", "len", "new",
		"make", "cap", "some", "get", "domain", "axiom", "adt", "match", "none", "pred", "typeOf", "isComparable",
		"low", "lowContext", "share", "shared", "exclusive", "predicate", "writePerm", "noPerm", "trusted",
		"outline", "dup", "pkgInvariant", "openDupPkgInv", "importRequires", "proof", "with", "opaque", "mayInit",
		"atomic", "reveal", "critical", "opensInvariants", "friendPkg", "rel", "nil", "_", "integer", "perm",
		"any", "comparable", "iota":
		return false
	}
	for _, r := range s {
		if r == '_' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' {
			continue
		}
		return false
	}
	return true
}

func validateGobraAST(fset *token.FileSet, file *ast.File, assertions map[int]specification, marks map[*ast.EmptyStmt]specification, checkedInteger bool) error {
	var invalid error
	fail := func(n ast.Node, message string) {
		invalid = unsupported(fset.PositionFor(n.Pos(), false), "%s", message)
	}
	ast.Inspect(file, func(n ast.Node) bool {
		if invalid != nil {
			return false
		}
		switch x := n.(type) {
		case *ast.File:
			if x.Name.Name == "true" || x.Name.Name == "false" || x.Name.Name == "bool" {
				fail(x.Name, "reserved name in raw Boolean scalar code")
			}
		case *ast.GenDecl:
			if rawRecordDecl(x) {
				return false
			}
			if err := rawConstDecl(x); err != nil {
				fail(x, err.Error())
			}
			return false
		case *ast.FuncDecl:
			if x.Body == nil {
				if !checkedInteger || x.Recv != nil || len(x.Type.Results.List) != 1 {
					fail(x, "raw Gobra requires an ordinary body-bearing function")
				}
				break // a declared abstract pure function; validateRawPure admits it
			}
			if x.Type.TypeParams != nil {
				fail(x, "raw Gobra requires an ordinary body-bearing function")
			} else if x.Recv != nil && !rawReceiver(x.Recv) {
				fail(x.Recv, "raw Gobra requires an ordinary value receiver of a declared record")
			} else if gobraScalarType(x.Name.Name, true) || x.Name.Name == "true" || x.Name.Name == "false" {
				fail(x.Name, "reserved name in raw Boolean scalar code")
			}
		case *ast.Field:
			if a, ok := x.Type.(*ast.ArrayType); ok && checkedInteger && len(x.Names) > 0 && rawArraySyntax(a) {
				return true
			}
			id, ok := x.Type.(*ast.Ident)
			if !ok || !gobraScalarType(id.Name, checkedInteger) {
				if checkedInteger && rawRecordField(x) {
					return true
				}
				fail(x, "unsupported raw Gobra scalar parameter or result type")
			}
			for _, name := range x.Names {
				if name.Name == "true" || name.Name == "false" || gobraScalarType(name.Name, true) {
					fail(name, "reserved name in raw Boolean scalar code")
				}
			}
		case *ast.BlockStmt:
			for i, stmt := range x.List {
				ex, ok := stmt.(*ast.ExprStmt)
				if !ok {
					continue
				}
				lit, ok := ex.X.(*ast.BasicLit)
				p := fset.PositionFor(ex.Pos(), false)
				q, marked := assertions[p.Offset]
				if ok && lit.Value == "0" && marked {
					replace := &ast.EmptyStmt{Semicolon: ex.Pos(), Implicit: true}
					x.List[i] = replace
					marks[replace] = q
					delete(assertions, p.Offset)
				}
			}
		case *ast.DeferStmt:
		case *ast.ExprStmt:
			if _, ok := ast.Unparen(x.X).(*ast.CallExpr); !ok {
				fail(x, "unsupported raw expression statement")
			}
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				if sel, ok := lhs.(*ast.SelectorExpr); ok && checkedInteger {
					if _, named := ast.Unparen(sel.X).(*ast.Ident); named && gobraIdentifier(sel.Sel.Name) {
						continue // field targets are refused later by the lowerer
					}
					fail(sel, "unsupported raw record assignment target")
				}
				id, ok := lhs.(*ast.Ident)
				if !ok || gobraScalarType(id.Name, true) || id.Name == "true" || id.Name == "false" {
					fail(lhs, "raw Gobra assignment requires a nonreserved scalar name")
				}
			}
		case *ast.IfStmt:
			if x.Init != nil {
				fail(x.Init, "raw Gobra if initializer is unsupported")
			}
		case *ast.EmptyStmt:
			if _, ok := marks[x]; !ok {
				fail(x, "raw Gobra empty statement is unsupported")
			}
		case *ast.BasicLit:
			if !checkedInteger || !gobraIntToken(rawToken{tok: x.Kind, lit: x.Value}) {
				fail(x, "unsupported raw literal")
			}
		case *ast.CallExpr:
			// Only checked integer mode previously allowed conversions. A
			// non-type name must still resolve to a supported local function.
			name, ok := x.Fun.(*ast.Ident)
			if !ok {
				// A method call on a named record value or a record literal.
				// It is accepted here only syntactically; the lowerer must
				// resolve it to a declared method on a bound record.
				if sel, selOK := x.Fun.(*ast.SelectorExpr); selOK && checkedInteger && gobraIdentifier(sel.Sel.Name) {
					if _, named := ast.Unparen(sel.X).(*ast.Ident); named {
						return invalid == nil
					}
					if _, lit := ast.Unparen(sel.X).(*ast.CompositeLit); lit {
						return invalid == nil
					}
				}
				fail(x, "unsupported raw Gobra call")
				return false
			}
			if name.Name == "true" || name.Name == "false" || (!checkedInteger && gobraScalarType(name.Name, true)) {
				fail(x, "unsupported raw Gobra call")
			}
		case *ast.ForStmt:
			if !checkedInteger && rawStatelessTransfer(x) == token.ILLEGAL {
				fail(x, "raw Boolean loop requires one unlabeled break or continue and no initializer or post statement")
			}
		case *ast.BranchStmt:
			if checkedInteger || x.Label != nil || (x.Tok != token.BREAK && x.Tok != token.CONTINUE) {
				fail(x, "unsupported raw control transfer")
			}
		case *ast.CompositeLit, *ast.SelectorExpr, *ast.KeyValueExpr:
			if !checkedInteger {
				fail(x, "record literals, field selection and for statements require checked raw source")
			}
		case *ast.ArrayType:
			if !checkedInteger || !rawArraySyntax(x) {
				fail(x, "only fixed-size scalar array values are supported in checked raw source")
			}
		case *ast.IndexExpr:
			if !checkedInteger {
				fail(x, "indexed expressions require checked raw source")
			}
		case nil, *ast.Ident, *ast.BinaryExpr, *ast.UnaryExpr, *ast.ParenExpr, *ast.ReturnStmt, *ast.FuncType, *ast.FieldList:
		default:
			fail(n, fmt.Sprintf("unsupported raw Gobra syntax %T", n))
		}
		return invalid == nil
	})
	if invalid != nil {
		return invalid
	}
	var first specification
	for _, q := range assertions {
		if !first.pos.IsValid() || q.pos.Offset < first.pos.Offset {
			first = q
		}
	}
	if first.pos.IsValid() {
		return unsupported(first.pos, "raw assertion is not a block statement")
	}
	return nil
}
