package front

import (
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// This lane admits functions over at most one []int parameter, int parameters
// and shared fixed arrays, with whole-slice permission, quantified value
// clauses and simple loops. docs/parity-permissions/SHARED_INDEX.md states the
// semantics. It executes a function symbolically and records one obligation for
// each program point that can fail, in the order Gobra's backend meets them.

func rawSliceStart(ts []rawToken) bool {
	for i := 0; i+2 < len(ts); i++ {
		if ts[i].tok == token.LBRACK && ts[i+1].tok == token.RBRACK && ts[i+2].tok == token.IDENT {
			return true
		}
	}
	// `a[1:]` of a shared array: a colon directly inside an index bracket.
	var open []token.Token
	for _, t := range ts {
		switch t.tok {
		case token.LBRACK, token.LPAREN, token.LBRACE:
			open = append(open, t.tok)
		case token.RBRACK, token.RPAREN, token.RBRACE:
			if len(open) > 0 {
				open = open[:len(open)-1]
			}
		case token.COLON:
			if len(open) > 0 && open[len(open)-1] == token.LBRACK {
				return slices.ContainsFunc(ts, rawSharedMark)
			}
		}
	}
	return false
}

// checkUnusedAllowed type-checks a file. Gobra accepts an unused variable, as
// its own regression files show; every other Go error stands.
func checkUnusedAllowed(cfg types.Config, path string, fset *token.FileSet, file *ast.File, info *types.Info) error {
	var first error
	cfg.Error = func(err error) {
		var e types.Error
		if first == nil && !(errors.As(err, &e) && e.Soft && strings.HasPrefix(e.Msg, "declared and not used")) {
			first = err
		}
	}
	_, _ = cfg.Check(path, fset, []*ast.File{file}, info)
	return first
}

// sliceClause is one requires, ensures, invariant or assert.
type sliceClause struct {
	kind        string
	pos         token.Position
	bound       string   // the quantified variable, if any
	guard, body ast.Expr // guard is nil without a quantifier
}

type sliceLane struct {
	fset       *token.FileSet
	shared     map[int]token.Position // `x@`, by the offset of x
	used       map[int]bool           // marks and assertions that were lowered
	asserts    map[int]sliceClause
	invariants map[int][]sliceClause // by the offset of `for`
	contracts  map[*ast.FuncDecl][]sliceClause
	functions  map[string]*ast.FuncDecl
}

func (l *sliceLane) at(p token.Pos) token.Position { return l.fset.PositionFor(p, false) }

func (l *sliceLane) fail(p token.Pos, format string, a ...any) error {
	return unsupported(l.at(p), format, a...)
}

func loadRawSlices(name string, src []byte, ts []rawToken, arch string) (*Program, error) {
	l := &sliceLane{fset: token.NewFileSet(), shared: map[int]token.Position{}, used: map[int]bool{}, asserts: map[int]sliceClause{},
		invariants: map[int][]sliceClause{}, contracts: map[*ast.FuncDecl][]sliceClause{}, functions: map[string]*ast.FuncDecl{}}
	body, before, err := l.scan(src, ts)
	if err != nil {
		return nil, err
	}
	file, err := parser.ParseFile(l.fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", arch)}
	if err := checkUnusedAllowed(cfg, "nativegobra/"+file.Name.Name, l.fset, file, nil); err != nil {
		return nil, err
	}
	if len(file.Decls) == 0 || len(file.Decls) > 32 {
		return nil, l.fail(file.Pos(), "function count outside admitted range")
	}
	for _, d := range file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Body == nil || fn.Type.TypeParams != nil || fn.Type.Results != nil || !stableLocalName(fn.Name.Name) {
			return nil, l.fail(d.Pos(), "slices need ordinary functions without results")
		}
		at := l.at(fn.Pos()).Offset
		l.functions[fn.Name.Name], l.contracts[fn] = fn, before[at]
		delete(before, at)
	}
	for _, qs := range before {
		return nil, unsupported(qs[0].pos, "%s clause has no function", qs[0].kind)
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	for _, d := range file.Decls {
		f, err := l.lower(d.(*ast.FuncDecl))
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
	}
	for at, pos := range l.shared {
		if !l.used[at] {
			return nil, unsupported(pos, "@ does not mark a supported array declaration")
		}
	}
	for at, q := range l.asserts {
		if !l.used[at] {
			return nil, unsupported(q.pos, "assertion is not a statement in a supported function")
		}
	}
	for at, qs := range l.invariants {
		if !l.used[at] {
			return nil, unsupported(qs[0].pos, "invariant does not belong to a supported loop")
		}
	}
	return p, p.validateCallDAG()
}

// scan takes clauses and `@` out of the Go text. Contracts are returned by the
// offset of the token that follows them.
func (l *sliceLane) scan(src []byte, ts []rawToken) ([]byte, map[int][]sliceClause, error) {
	body := slices.Clone(src)
	before := map[int][]sliceClause{}
	var pending []sliceClause
	depth := 0
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		if rawSharedMark(t) {
			if i == 0 || ts[i-1].tok != token.IDENT {
				return nil, nil, unsupported(t.pos, "@ must follow a declared name")
			}
			l.shared[ts[i-1].pos.Offset] = t.pos
			blank(body, t)
			continue
		}
		starts := i == 0 || ts[i-1].tok == token.SEMICOLON || ts[i-1].tok == token.LBRACE || ts[i-1].tok == token.RBRACE
		contract := t.lit == "requires" || t.lit == "ensures"
		if t.tok != token.IDENT || !contract && t.lit != "invariant" && t.lit != "assert" {
			switch t.tok {
			case token.LBRACE:
				depth++
			case token.RBRACE:
				depth--
			}
			if len(pending) != 0 && t.tok != token.SEMICOLON {
				if want := map[bool]token.Token{true: token.FOR, false: token.FUNC}[pending[0].kind == "invariant"]; t.tok != want {
					return nil, nil, unsupported(pending[0].pos, "%s clause must directly precede %s", pending[0].kind, want)
				}
				if t.tok == token.FOR {
					l.invariants[t.pos.Offset] = pending
				} else {
					before[t.pos.Offset] = pending
				}
				pending = nil
			}
			continue
		}
		if !starts || contract != (depth == 0) || t.lit == "assert" && len(pending) != 0 {
			return nil, nil, unsupported(t.pos, "misplaced %s", t.lit)
		}
		j, braces := i+1, 0
		for ; ts[j].tok != token.EOF && ts[j].tok != token.SEMICOLON && (ts[j].tok != token.RBRACE || braces > 0); j++ {
			if ts[j].pos.Line != t.pos.Line {
				return nil, nil, unsupported(ts[j].pos, "%s must be on one line", t.lit)
			}
			switch ts[j].tok {
			case token.LBRACE:
				braces++
			case token.RBRACE:
				braces--
			}
		}
		q, err := parseSliceClause(src, t, ts[i+1:j], ts[j].pos.Offset)
		if err != nil {
			return nil, nil, err
		}
		for k := t.pos.Offset; k < ts[j].pos.Offset; k++ {
			if body[k] != '\n' && body[k] != '\r' {
				body[k] = ' '
			}
		}
		if t.lit == "assert" {
			copy(body[t.pos.Offset:], "_ = 0")
			l.asserts[t.pos.Offset] = q
		} else {
			if ts[j].tok != token.SEMICOLON {
				return nil, nil, unsupported(t.pos, "%s must end in a statement separator", t.lit)
			}
			blankSeparator(body, ts[j])
			pending = append(pending, q)
		}
		i = j - 1
	}
	if len(pending) != 0 {
		return nil, nil, unsupported(pending[0].pos, "detached %s clause", pending[0].kind)
	}
	return body, before, nil
}

func identName(id *ast.Ident) string {
	if id == nil {
		return ""
	}
	return id.Name
}

func blankSeparator(body []byte, t rawToken) {
	if t.lit == ";" {
		body[t.pos.Offset] = ' '
	}
}

// parseSliceClause reads `e` or `forall k int :: guard ==> body`.
func parseSliceClause(src []byte, t rawToken, ts []rawToken, end int) (sliceClause, error) {
	q := sliceClause{kind: t.lit, pos: t.pos}
	bad := func(what string) (sliceClause, error) {
		return q, unsupported(t.pos, "%s: %s", t.lit, what)
	}
	if len(ts) == 0 {
		return bad("an expression is needed")
	}
	from := ts[0].pos.Offset
	if ts[0].lit == "forall" {
		if len(ts) < 6 || ts[1].tok != token.IDENT || ts[2].lit != "int" || ts[3].tok != token.COLON || ts[4].tok != token.COLON || !stableLocalName(ts[1].lit) {
			return bad("only `forall k int :: guard ==> body` is supported")
		}
		q.bound = ts[1].lit
		depth, arrow := 0, -1
		for i := 5; i+1 < len(ts); i++ {
			switch ts[i].tok {
			case token.LPAREN, token.LBRACK, token.LBRACE:
				depth++
			case token.RPAREN, token.RBRACK, token.RBRACE:
				depth--
			case token.EQL:
				if ts[i+1].tok == token.GTR && ts[i+1].pos.Offset == ts[i].pos.Offset+2 {
					if arrow >= 0 || depth != 0 {
						return bad("only one top-level ==> is supported")
					}
					arrow = i
				}
			}
		}
		if arrow < 0 {
			return bad("a quantifier needs a guard")
		}
		guard, err := parser.ParseExpr(string(src[ts[5].pos.Offset:ts[arrow].pos.Offset]))
		if err != nil {
			return bad(err.Error())
		}
		q.guard, from = guard, ts[arrow+1].pos.Offset+1
	}
	e, err := parser.ParseExpr(string(src[from:end]))
	if err != nil {
		return bad(err.Error())
	}
	q.body = e
	return q, nil
}
