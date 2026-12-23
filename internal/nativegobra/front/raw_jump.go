package front

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"math/big"
	"slices"
	"strings"
)

// This lane admits functions over int and bool with if, for, break, continue,
// labels, invariants and loop measures. docs/parity-loops/README.md states the
// semantics. raw_jump_exec.go executes them.

var jumpTokens = map[token.Token]bool{
	token.IDENT: true, token.INT: true, token.LPAREN: true, token.RPAREN: true, token.LBRACE: true, token.RBRACE: true, token.COMMA: true,
	token.SEMICOLON: true, token.COLON: true, token.ASSIGN: true, token.DEFINE: true, token.INC: true, token.DEC: true, token.ADD_ASSIGN: true,
	token.SUB_ASSIGN: true, token.ADD: true, token.SUB: true, token.MUL: true, token.QUO: true, token.REM: true, token.EQL: true, token.NEQ: true,
	token.LSS: true, token.LEQ: true, token.GTR: true, token.GEQ: true, token.LAND: true, token.LOR: true, token.NOT: true, token.PACKAGE: true,
	token.FUNC: true, token.VAR: true, token.IF: true, token.ELSE: true, token.FOR: true, token.BREAK: true, token.CONTINUE: true, token.RETURN: true,
	token.EOF: true,
}

var jumpClauses = map[string]bool{"requires": true, "ensures": true, "invariant": true, "decreases": true, "assert": true}

// rawJumpStart selects files of this shape alone, also those without a loop.
// Boolean loops that use none of it stay with the lane that already decides them.
func rawJumpStart(ts []rawToken) bool {
	loops, jumps, own := false, false, false
	for i, t := range ts {
		if !jumpTokens[t.tok] || t.tok == token.IDENT && !jumpClauses[t.lit] && t.lit != "true" && t.lit != "false" && !gobraIdentifier(t.lit) {
			return false
		}
		switch t.tok {
		case token.FOR:
			loops = true
		case token.BREAK, token.CONTINUE:
			jumps = true
			own = own || ts[i+1].tok == token.IDENT
		case token.COLON, token.INT:
			own = true
		case token.IDENT:
			own = own || t.lit == "invariant" || t.lit == "int"
		}
	}
	return own || jumps && !loops
}

// rawJumps reports what no earlier lane gives its full meaning: a jump, a label
// or a loop measure.
func rawJumps(ts []rawToken) bool {
	return slices.ContainsFunc(ts, func(t rawToken) bool {
		return t.tok == token.BREAK || t.tok == token.CONTINUE || t.tok == token.COLON || t.tok == token.IDENT && t.lit == "decreases"
	})
}

// jumpClause is e1 ==> e2 ==> .. ==> en, or a measure. A bare decreases has
// no parts.
type jumpClause struct {
	kind  string
	pos   token.Position
	parts []ast.Expr
}

type jumpLane struct {
	fset    *token.FileSet
	several bool // see key; only the shared path sets it
	asserts map[int]jumpClause
	loops   map[int][]jumpClause // by the offset of `for`
	specs   map[int][]jumpClause // by the offset of `func`
	issues  []RawTypeDiagnostic
	// names is set by the package lane only: it gives the kind of a constant
	// of a package, and of a call, which the jump lane never meets.
	names pkgKinds
	// exact is set by the package lane only: clause expressions are then
	// parsed into this file set, so that a name in a clause has the position
	// it has in the source.
	exact *token.FileSet
}

// pkgKinds types what only the package lane has: package constants and calls.
type pkgKinds interface {
	constantKind(e ast.Expr) (string, bool)
	callKind(x *ast.CallExpr) (string, bool)
}

func (l *jumpLane) at(p token.Pos) token.Position { return l.fset.PositionFor(p, false) }

// key is where asserts, loops and specs have the clauses of a node: its offset in
// the one file of the lane, or its position in the file set if the lane has several.
func (l *jumpLane) key(p token.Pos) int {
	if l.several {
		return int(p)
	}
	return l.at(p).Offset
}

func (l *jumpLane) fail(p token.Pos, format string, a ...any) error {
	return unsupported(l.at(p), format, a...)
}

func loadRawJumps(name string, src []byte, ts []rawToken, arch string) (*Program, error) {
	l := &jumpLane{fset: token.NewFileSet(), asserts: map[int]jumpClause{}, loops: map[int][]jumpClause{}, specs: map[int][]jumpClause{}}
	body, err := l.scan(src, ts)
	if err != nil {
		return nil, err
	}
	file, err := parser.ParseFile(l.fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	if len(file.Decls) == 0 || len(file.Decls) > 32 {
		return nil, l.fail(file.Pos(), "function count outside admitted range")
	}
	// Everything is checked, also code that no path reaches: Gobra types it too.
	for _, d := range file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Body == nil || fn.Type.TypeParams != nil || !stableLocalName(fn.Name.Name) {
			return nil, l.fail(d.Pos(), "loops with jumps need ordinary functions")
		}
		if err := l.checkFunction(fn); err != nil {
			return nil, err
		}
	}
	// Go checks the constants of the code below, but not those of the clauses.
	if err := l.inRange(nil, func(ast.Expr) *big.Int { return nil }); err != nil {
		return nil, err
	}
	// Go's own complaints about jumps repeat the issues found above. An unused
	// variable is accepted by Gobra, and so is falling off the end of a function
	// whose results are named, as all are here. Anything else is refused.
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", arch)}
	var other error
	cfg.Error = func(err error) {
		msg := err.Error()
		jump := strings.Contains(msg, "label") || strings.Contains(msg, "not in for")
		if other == nil && !strings.Contains(msg, "declared and not used: ") && !strings.HasSuffix(msg, ": missing return") && !(jump && len(l.issues) != 0) {
			other = err
		}
	}
	_, _ = cfg.Check("nativegobra/"+file.Name.Name, l.fset, []*ast.File{file}, nil)
	if other != nil {
		return nil, other
	}
	if len(l.issues) != 0 {
		slices.SortStableFunc(l.issues, func(a, b RawTypeDiagnostic) int { return a.Position.Offset - b.Position.Offset })
		return nil, &RawTypeErrors{issues: l.issues}
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	for _, d := range file.Decls {
		f, err := l.lower(d.(*ast.FuncDecl))
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
	}
	return p, nil
}

// scan takes the clauses out of the Go text and files them by what follows.
func (l *jumpLane) scan(src []byte, ts []rawToken) ([]byte, error) {
	body := slices.Clone(src)
	var pending []jumpClause
	depth := 0
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		if t.tok != token.IDENT || !jumpClauses[t.lit] {
			if len(pending) != 0 && t.tok != token.SEMICOLON {
				switch {
				case t.tok == token.FUNC && depth == 0:
					l.specs[t.pos.Offset] = pending
				case t.tok == token.FOR && depth > 0:
					l.loops[t.pos.Offset] = pending
				default:
					return nil, unsupported(pending[0].pos, "detached %s clause", pending[0].kind)
				}
				pending = nil
			}
			switch t.tok {
			case token.LBRACE:
				depth++
			case token.RBRACE:
				depth--
			}
			continue
		}
		starts := i > 0 && slices.Contains([]token.Token{token.SEMICOLON, token.LBRACE, token.RBRACE, token.COLON}, ts[i-1].tok)
		contract := t.lit == "requires" || t.lit == "ensures"
		if !starts || t.lit != "decreases" && contract != (depth == 0) || t.lit == "assert" && len(pending) != 0 {
			return nil, unsupported(t.pos, "misplaced %s", t.lit)
		}
		j := i + 1
		for ; ts[j].tok != token.EOF && ts[j].tok != token.SEMICOLON && ts[j].tok != token.RBRACE; j++ {
			if ts[j].pos.Line != t.pos.Line {
				return nil, unsupported(ts[j].pos, "%s must be on one line", t.lit)
			}
		}
		q, err := parseJumpClause(l.exact, src, t, ts[i+1:j], ts[j].pos.Offset)
		if err != nil {
			return nil, err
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
				return nil, unsupported(t.pos, "%s must end in a statement separator", t.lit)
			}
			blankSeparator(body, ts[j])
			pending = append(pending, q)
		}
		i = j - 1
	}
	if len(pending) != 0 {
		return nil, unsupported(pending[0].pos, "detached %s clause", pending[0].kind)
	}
	return body, nil
}

// parseJumpClause reads one clause. With exact, the file set of the lane, the
// expressions have the positions they have in the source; the package lane
// needs that to report a name in a clause at its site.
func parseJumpClause(exact *token.FileSet, src []byte, t rawToken, ts []rawToken, end int) (jumpClause, error) {
	q := jumpClause{kind: t.lit, pos: t.pos}
	if len(ts) == 0 {
		if t.lit != "decreases" {
			return q, unsupported(t.pos, "%s needs an expression", t.lit)
		}
		return q, nil
	}
	from, depth := ts[0].pos.Offset, 0
	add := func(to int) error {
		var e ast.Expr
		var err error
		if exact != nil {
			e, err = parser.ParseExprFrom(exact, t.pos.Filename, src[from:to], 0)
		} else {
			e, err = parser.ParseExpr(string(src[from:to]))
		}
		if err != nil {
			return unsupported(t.pos, "%s: %v", t.lit, err)
		}
		q.parts = append(q.parts, e)
		return nil
	}
	for i, x := range ts {
		switch x.tok {
		case token.LPAREN:
			depth++
		case token.RPAREN:
			depth--
		case token.EQL:
			if i+1 < len(ts) && ts[i+1].tok == token.GTR && ts[i+1].pos.Offset == x.pos.Offset+2 {
				if depth != 0 || t.lit == "decreases" {
					return q, unsupported(x.pos, "==> is supported only at the top of a clause")
				}
				if err := add(x.pos.Offset); err != nil {
					return q, err
				}
				from = x.pos.Offset + 3
			}
		}
	}
	return q, add(end)
}

// ---- static checks over all code

// jumpScope is the kind, int or bool, of each variable in scope.
type jumpScope map[string]string

type jumpLoop struct{ label string }

func jumpFields(l *jumpLane, list *ast.FieldList, into jumpScope) ([]string, error) {
	var names []string
	if list == nil {
		return nil, nil
	}
	for _, f := range list.List {
		if !identNamed(f.Type, "int") && !identNamed(f.Type, "bool") || len(f.Names) == 0 {
			return nil, l.fail(f.Pos(), "parameters and results must be named int or bool values")
		}
		for _, id := range f.Names {
			if !stableLocalName(id.Name) || into[id.Name] != "" {
				return nil, l.fail(id.Pos(), "parameters and results need distinct stable names")
			}
			into[id.Name] = f.Type.(*ast.Ident).Name
			names = append(names, id.Name)
		}
	}
	return names, nil
}

func (l *jumpLane) checkFunction(fn *ast.FuncDecl) error {
	scope := jumpScope{}
	if _, err := jumpFields(l, fn.Type.Params, scope); err != nil {
		return err
	}
	entry := maps.Clone(scope)
	if _, err := jumpFields(l, fn.Type.Results, scope); err != nil {
		return err
	}
	total := false
	for _, q := range l.specs[l.key(fn.Pos())] {
		switch {
		case q.kind == "decreases" && len(q.parts) == 0 && !total:
			total = true
			continue
		case q.kind == "decreases":
			return unsupported(q.pos, "only one bare decreases is supported on a function")
		}
		over := scope
		if q.kind == "requires" {
			over = entry
		}
		if err := l.checkClause(q, over); err != nil {
			return err
		}
	}
	labels := map[string][]token.Pos{}
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		if x, ok := n.(*ast.LabeledStmt); ok {
			labels[x.Label.Name] = append(labels[x.Label.Name], x.Pos())
		}
		return true
	})
	for name, places := range labels {
		if len(places) > 1 {
			for _, p := range places {
				l.issues = append(l.issues, RawTypeDiagnostic{l.at(p), "label " + name + " is declared more than once"})
			}
		}
	}
	list := fn.Body.List
	if n := len(list); n > 0 {
		if r, ok := list[n-1].(*ast.ReturnStmt); ok {
			if err := l.checkReturn(fn, r, list[:n-1], scope); err != nil {
				return err
			}
			list = list[:n-1]
		}
	}
	return l.checkBlock(list, maps.Clone(scope), nil, total)
}

// checkReturn admits a return as the last statement of the function only.
func (l *jumpLane) checkReturn(fn *ast.FuncDecl, r *ast.ReturnStmt, before []ast.Stmt, scope jumpScope) error {
	if len(r.Results) != 0 && len(r.Results) != fn.Type.Results.NumFields() {
		return l.fail(r.Pos(), "return arity mismatch")
	}
	scope = maps.Clone(scope)
	for _, st := range before { // names declared at the top level are visible
		if name, kind, ok := l.declared(st, scope); ok {
			scope[name] = kind
		}
	}
	for _, e := range r.Results {
		if _, err := l.kind(e, scope); err != nil {
			return err
		}
	}
	return nil
}

func (l *jumpLane) checkClause(q jumpClause, scope jumpScope) error {
	want := "bool"
	if q.kind == "decreases" {
		want = "int"
	}
	for _, e := range q.parts {
		kind, err := l.kind(e, scope)
		if err != nil || kind != want {
			return unsupported(q.pos, "%s needs a supported %s expression", q.kind, want)
		}
	}
	return nil
}

// kind types an expression, or refuses it.
func (l *jumpLane) kind(e ast.Expr, scope jumpScope) (string, error) {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return l.kind(x.X, scope)
	case *ast.BasicLit:
		if x.Kind == token.INT && rawConstantLiteral(x.Value) && len(x.Value) <= 9 {
			return "int", nil
		}
	case *ast.Ident:
		if k := scope[x.Name]; k != "" {
			return k, nil
		}
		if x.Name == "true" || x.Name == "false" {
			return "bool", nil
		}
		if l.names != nil {
			if k, ok := l.names.constantKind(x); ok {
				return k, nil
			}
		}
	case *ast.SelectorExpr:
		if l.names != nil {
			if k, ok := l.names.constantKind(x); ok {
				return k, nil
			}
		}
	case *ast.CallExpr:
		if l.names != nil {
			if k, ok := l.names.callKind(x); ok {
				return k, nil
			}
		}
	case *ast.UnaryExpr:
		k, err := l.kind(x.X, scope)
		if err == nil && (x.Op == token.SUB && k == "int" || x.Op == token.NOT && k == "bool") {
			return k, nil
		}
	case *ast.BinaryExpr:
		a, err := l.kind(x.X, scope)
		if err != nil {
			return "", err
		}
		b, err := l.kind(x.Y, scope)
		if err != nil {
			return "", err
		}
		if a != b {
			break
		}
		switch x.Op {
		case token.LAND, token.LOR:
			if a == "bool" {
				return a, nil
			}
		case token.EQL, token.NEQ:
			return "bool", nil
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if a == "int" {
				return "bool", nil
			}
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM:
			if a == "int" {
				return a, nil
			}
		}
	}
	return "", fmt.Errorf("unsupported expression %T", e)
}

// declared returns the variable that a statement brings into scope.
func (l *jumpLane) declared(st ast.Stmt, scope jumpScope) (name, kind string, ok bool) {
	switch x := st.(type) {
	case *ast.AssignStmt:
		if x.Tok == token.DEFINE && len(x.Lhs) == 1 && len(x.Rhs) == 1 {
			id, isName := x.Lhs[0].(*ast.Ident)
			kind, err := l.kind(x.Rhs[0], scope)
			return identName(id), kind, isName && err == nil
		}
	case *ast.DeclStmt:
		d, isVar := x.Decl.(*ast.GenDecl)
		if !isVar || d.Tok != token.VAR || len(d.Specs) != 1 {
			return
		}
		v := d.Specs[0].(*ast.ValueSpec)
		if len(v.Names) != 1 || len(v.Values) > 1 || v.Type == nil && len(v.Values) == 0 {
			return
		}
		if v.Type != nil {
			if !identNamed(v.Type, "int") && !identNamed(v.Type, "bool") {
				return
			}
			kind = v.Type.(*ast.Ident).Name
		}
		if len(v.Values) == 1 {
			got, err := l.kind(v.Values[0], scope)
			if err != nil || kind != "" && kind != got {
				return
			}
			kind = got
		}
		return v.Names[0].Name, kind, true
	}
	return
}

func (l *jumpLane) checkBlock(list []ast.Stmt, scope jumpScope, loops []jumpLoop, total bool) error {
	for _, st := range list {
		if err := l.checkStatement(st, scope, loops, total, ""); err != nil {
			return err
		}
	}
	return nil
}

func (l *jumpLane) checkStatement(st ast.Stmt, scope jumpScope, loops []jumpLoop, total bool, label string) error {
	refuse := func() error { return l.fail(st.Pos(), "unsupported statement in a function with loops") }
	name, kind, declares := l.declared(st, scope)
	if declares {
		// A name in scope is never hidden, so a name always means one variable.
		if !stableLocalName(name) || scope[name] != "" {
			return l.fail(st.Pos(), "locals need new stable names")
		}
		scope[name] = kind
		return nil
	}
	switch x := st.(type) {
	case *ast.EmptyStmt:
		return nil
	case *ast.BlockStmt:
		return l.checkBlock(x.List, maps.Clone(scope), loops, total)
	case *ast.LabeledStmt:
		if x.Label.Name == "_" || !gobraIdentifier(x.Label.Name) {
			return refuse()
		}
		return l.checkStatement(x.Stmt, scope, loops, total, x.Label.Name)
	case *ast.BranchStmt:
		if x.Tok != token.BREAK && x.Tok != token.CONTINUE {
			return refuse()
		}
		switch {
		case len(loops) == 0:
			l.issues = append(l.issues, RawTypeDiagnostic{l.at(st.Pos()), x.Tok.String() + " is not in a loop"})
		case x.Label != nil && !slices.ContainsFunc(loops, func(o jumpLoop) bool { return o.label == x.Label.Name }):
			l.issues = append(l.issues, RawTypeDiagnostic{l.at(st.Pos()), "label " + x.Label.Name + " does not name an enclosing loop"})
		}
		return nil
	case *ast.ExprStmt:
		if call, ok := x.X.(*ast.CallExpr); ok && l.names != nil { // package lane only
			if _, ok := l.names.callKind(call); ok {
				return nil
			}
		}
		return refuse()
	case *ast.IncDecStmt:
		id, ok := x.X.(*ast.Ident)
		if !ok || scope[id.Name] != "int" {
			return refuse()
		}
		return nil
	case *ast.AssignStmt:
		if q, ok := l.asserts[l.key(st.Pos())]; ok {
			return l.checkClause(q, scope)
		}
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			return refuse()
		}
		id, ok := x.Lhs[0].(*ast.Ident)
		kind, err := l.kind(x.Rhs[0], scope)
		if !ok || err != nil || kind == "" || scope[id.Name] != kind {
			return refuse()
		}
		if x.Tok != token.ASSIGN && (kind != "int" || x.Tok != token.ADD_ASSIGN && x.Tok != token.SUB_ASSIGN) {
			return refuse()
		}
		return nil
	case *ast.IfStmt:
		if kind, err := l.kind(x.Cond, scope); x.Init != nil || err != nil || kind != "bool" {
			return refuse()
		}
		if err := l.checkBlock(x.Body.List, maps.Clone(scope), loops, total); err != nil || x.Else == nil {
			return err
		}
		return l.checkStatement(x.Else, maps.Clone(scope), loops, total, "")
	case *ast.ForStmt:
		scope = maps.Clone(scope)
		if x.Init != nil {
			if err := l.checkStatement(x.Init, scope, nil, total, ""); err != nil {
				return err
			}
		}
		if x.Cond != nil {
			if kind, err := l.kind(x.Cond, scope); err != nil || kind != "bool" {
				return refuse()
			}
		}
		measures := 0
		for _, q := range l.loops[l.key(x.Pos())] {
			if q.kind == "decreases" {
				if measures++; measures > 1 || len(q.parts) != 1 {
					return unsupported(q.pos, "a loop can have one measure of one int")
				}
			}
			if err := l.checkClause(q, scope); err != nil {
				return err
			}
		}
		if total && measures == 0 {
			return l.fail(x.Pos(), "in a function with decreases every loop needs a measure")
		}
		if x.Post != nil {
			if _, _, declares := l.declared(x.Post, scope); declares {
				return refuse()
			}
			if err := l.checkStatement(x.Post, scope, nil, total, ""); err != nil {
				return err
			}
		}
		return l.checkBlock(x.Body.List, maps.Clone(scope), append(slices.Clip(loops), jumpLoop{label}), total)
	}
	return refuse()
}
