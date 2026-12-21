package front

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strings"
)

// A closed universal in requires is checked by a separate solver query;
// a universal assertion is checked by refuting it with arbitrary parameters
// and bound variables. These rules need neither finite sampling nor guessing
// trigger instantiations. Refuse open/nested precondition quantifiers.
func rawQuantifiedRecordStart(ts []rawToken) (token.Position, bool) {
	for i := 1; i < len(ts); i++ {
		if ts[i].tok == token.IDENT && ts[i].lit == "forall" && ts[i-1].tok == token.IDENT &&
			(ts[i-1].lit == "requires" || ts[i-1].lit == "assert") {
			return ts[i-1].pos, true
		}
	}
	return token.Position{}, false
}

type recordQuantClauses struct {
	requires map[int][]specification
	asserts  map[int]specification
}

func extractRecordQuantifiers(src []byte, ts []rawToken) ([]byte, recordQuantClauses, error) {
	out := recordQuantClauses{requires: make(map[int][]specification), asserts: make(map[int]specification)}
	body := bytes.Clone(src)
	var pending []specification
	depth := 0
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		if t.tok == token.IDENT && (t.lit == "requires" || t.lit == "assert") {
			pre := t.lit == "requires"
			startsClause := i > 0 && (ts[i-1].tok == token.SEMICOLON || (!pre && ts[i-1].tok == token.LBRACE))
			if (pre && depth != 0) || (!pre && depth != 1) || !startsClause {
				return nil, out, unsupported(t.pos, "misplaced raw record universal clause")
			}
			j := i + 1
			for j < len(ts) && ts[j].tok != token.SEMICOLON && ts[j].tok != token.EOF {
				if ts[j].pos.Line != t.pos.Line {
					return nil, out, unsupported(t.pos, "raw record universal must occupy one line")
				}
				j++
			}
			if j == i+1 || j == len(ts) || ts[j].tok != token.SEMICOLON {
				return nil, out, unsupported(t.pos, "raw record universal requires a statement separator")
			}
			end := ts[j].pos.Offset
			q := specification{kind: t.lit, arg: strings.TrimSpace(string(src[t.pos.Offset+len(t.lit) : end])), pos: t.pos}
			if ts[j].lit == ";" {
				end++
			}
			for k := t.pos.Offset; k < end; k++ {
				body[k] = ' '
			}
			if pre {
				pending = append(pending, q)
			} else {
				body[t.pos.Offset] = ';'
				out.asserts[t.pos.Offset] = q
			}
			i = j
			continue
		}
		if len(pending) != 0 && t.tok != token.SEMICOLON {
			if depth != 0 || t.tok != token.FUNC {
				return nil, out, unsupported(t.pos, "raw record requires must precede an ordinary function")
			}
			out.requires[t.pos.Offset] = pending
			pending = nil
		}
		switch t.tok {
		case token.LBRACE:
			depth++
		case token.RBRACE:
			depth--
		}
	}
	if len(pending) != 0 {
		return nil, out, unsupported(pending[0].pos, "detached raw record requires")
	}
	return body, out, nil
}

type recordQuantTypes map[string][]string

func loadRawQuantifiedRecords(name string, src []byte, ts []rawToken, opts RawOptions, at token.Position) (*Program, error) {
	if opts.Overflow || opts.Int32 {
		return nil, unsupported(at, "raw record universal mode requires default mathematical integers")
	}
	body, specs, err := extractRecordQuantifiers(src, ts)
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	if len(file.Decls) > 32 {
		return nil, unsupported(at, "raw record universal declaration budget exceeded")
	}
	rs := make(recordQuantTypes)
	for _, decl := range file.Decls {
		switch d := decl.(type) {
		case *ast.GenDecl:
			if d.Tok != token.TYPE || len(d.Specs) != 1 {
				return nil, unsupported(pos(d.Pos()), "raw record universal requires a single record type per declaration")
			}
			s := d.Specs[0].(*ast.TypeSpec)
			r, ok := s.Type.(*ast.StructType)
			if !ok || s.TypeParams != nil || s.Assign.IsValid() || !validQuantName(s.Name.Name) || len(r.Fields.List) == 0 || len(r.Fields.List) > 8 {
				return nil, unsupported(pos(s.Pos()), "only finite record products with scalar int fields are supported")
			}
			for _, f := range r.Fields.List {
				id, ok := f.Type.(*ast.Ident)
				if !ok || id.Name != "int" || len(f.Names) == 0 || f.Tag != nil {
					return nil, unsupported(pos(f.Pos()), "raw quantified records require named int fields")
				}
				for _, n := range f.Names {
					if !validQuantName(n.Name) || len(rs[s.Name.Name]) >= 8 {
						return nil, unsupported(pos(n.Pos()), "unsupported raw quantified record field")
					}
					rs[s.Name.Name] = append(rs[s.Name.Name], n.Name)
				}
			}
		case *ast.FuncDecl:
			if d.Body == nil || d.Recv != nil || d.Type.TypeParams != nil || d.Type.Results != nil || !validQuantName(d.Name.Name) {
				return nil, unsupported(pos(d.Pos()), "raw record universal functions require an ordinary void body")
			}
		default:
			return nil, unsupported(pos(decl.Pos()), "unsupported declaration in raw record universal source")
		}
	}
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", "amd64")}
	if _, err := cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, nil); err != nil {
		return nil, err
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	for _, decl := range file.Decls {
		if f, ok := decl.(*ast.FuncDecl); ok {
			fn, err := rs.lowerFunction(f, pos, specs)
			if err != nil {
				return nil, err
			}
			p.Functions = append(p.Functions, fn)
		}
	}
	if len(p.Functions) == 0 || len(specs.asserts) != 0 || len(specs.requires) != 0 {
		return nil, unsupported(at, "unattached raw record universal or missing verification body")
	}
	return p, nil
}

func validQuantName(name string) bool {
	return token.IsIdentifier(name) && gobraIdentifier(name) && !gobraScalarType(name, true) && name != "true" && name != "false" && name != "init" && name != "main"
}

func (rs recordQuantTypes) lowerFunction(f *ast.FuncDecl, pos func(token.Pos) token.Position, specs recordQuantClauses) (Function, error) {
	result := Function{Name: f.Name.Name, Position: pos(f.Pos()), Mathematical: true}
	params := make(map[string]*Expr)
	for _, field := range f.Type.Params.List {
		id, ok := field.Type.(*ast.Ident)
		if !ok || len(field.Names) == 0 {
			return Function{}, unsupported(pos(field.Pos()), "raw record universal inputs must be named record or int values")
		}
		for _, name := range field.Names {
			if !validQuantName(name.Name) {
				return Function{}, unsupported(pos(name.Pos()), "unsupported raw record universal parameter name")
			}
			if !rs.bind(name.Name, id.Name, name.Name, params, &result.Inputs) {
				return Function{}, unsupported(pos(field.Pos()), "unsupported raw record universal input type %q", id.Name)
			}
		}
	}
	for _, q := range specs.requires[result.Position.Offset] {
		// A requires clause must not depend on the runtime inputs in this
		// slice: negating an open universal in requires is not equivalent.
		pre := Function{Name: result.Name, Position: q.pos, Mathematical: true}
		goal, err := rs.universal(q, nil, &pre.Inputs, "$forall.")
		if err != nil {
			return Function{}, err
		}
		pre.Goals = []Goal{goal}
		result.EntryUniversals = append(result.EntryUniversals, pre)
	}
	delete(specs.requires, result.Position.Offset)
	for _, stmt := range f.Body.List {
		site := pos(stmt.Pos())
		q, found := specs.asserts[site.Offset]
		if _, ok := stmt.(*ast.EmptyStmt); !ok || !found {
			return Function{}, unsupported(site, "only top-level universal assertions are supported in a raw record body")
		}
		delete(specs.asserts, site.Offset)
		goal, err := rs.universal(q, params, &result.Inputs, "$forall."+q.pos.String()+".")
		if err != nil {
			return Function{}, err
		}
		result.Goals = append(result.Goals, goal)
	}
	if len(result.Goals) == 0 {
		if len(result.EntryUniversals) == 0 {
			return Function{}, unsupported(result.Position, "raw record body contains no verification conditions")
		}
		result.Goals = []Goal{{Condition: truth(true), Position: result.Position, Reason: "empty body after validated universal requires"}}
	}
	return result, nil
}

func (rs recordQuantTypes) bind(name, typ, label string, env map[string]*Expr, inputs *[]*Expr) bool {
	fieldNames := rs[typ]
	if typ == "int" {
		fieldNames = []string{""}
	}
	if len(fieldNames) == 0 || len(*inputs)+len(fieldNames) > 16 {
		return false
	}
	for _, field := range fieldNames {
		key, modelName := name, label
		if field != "" {
			key += "." + field
			modelName += "." + field
		}
		x := &Expr{Op: "var", Width: 64, Signed: true, Name: modelName, MathInt: true}
		env[key] = x
		*inputs = append(*inputs, x)
	}
	return true
}

func (rs recordQuantTypes) universal(q specification, params map[string]*Expr, inputs *[]*Expr, label string) (Goal, error) {
	fail := func(message string) (Goal, error) { return Goal{}, unsupported(q.pos, "%s", message) }
	if len(q.arg) > 4096 {
		return fail("raw universal clause exceeds size limit")
	}
	sig, body, ok := strings.Cut(q.arg, "::")
	args := strings.Fields(sig)
	if !ok || len(args) != 3 || args[0] != "forall" || !validQuantName(args[1]) {
		return fail("expected a single named universal binder followed by ::")
	}
	env := make(map[string]*Expr)
	for key, v := range params {
		if key == args[1] || strings.HasPrefix(key, args[1]+".") {
			return fail("shadowed parameter in raw record quantifier is unsupported")
		}
		env[key] = v
	}
	if !rs.bind(args[1], args[2], label+args[1], env, inputs) {
		return fail("unsupported universal binder type or size")
	}
	body = strings.TrimSpace(body)
	// Supported triggers are a nonempty tuple of distinct fields of the
	// bound record. They cover the binder and affect solver search only.
	if strings.HasPrefix(body, "{") {
		trigger, rest, close := strings.Cut(body[1:], "}")
		seen := map[string]bool{}
		if !close || len(rs[args[2]]) == 0 {
			return fail("raw universal triggers require a record binder and a field tuple")
		}
		for _, item := range strings.Split(trigger, ",") {
			item = strings.TrimSpace(item)
			if !strings.HasPrefix(item, args[1]+".") || env[item] == nil || seen[item] {
				return fail("unsupported raw universal trigger: expected distinct bound record fields")
			}
			seen[item] = true
		}
		body = strings.TrimSpace(rest)
	}
	text, err := goContract(body)
	if err != nil {
		return fail(err.Error())
	}
	x, err := parser.ParseExpr(text)
	if err != nil {
		return fail("invalid raw universal expression")
	}
	e := lowerRecordQuantExpr(x, env, 0)
	if e == nil || e.Width != 0 {
		return fail("unsupported universal expression: expected Boolean linear integer terms with resolved fields")
	}
	return Goal{Condition: e, Position: q.pos, Reason: "universal " + q.kind}, nil
}
