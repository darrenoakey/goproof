package front

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"strconv"
	"strings"
)

func arrayInitializerStart(ts []rawToken) bool {
	for i := 1; i < len(ts); i++ {
		if ts[i-1].lit == "ensures" && ts[i].lit == "forall" {
			return true
		}
	}
	return false
}

type initializerSpec struct {
	post       specification
	share      specification
	invariants []specification
}

// Lexically consume only supported raw clauses. Keep byte offsets of every
// executable token and require exact association to the owning function.
func extractArrayInit(src []byte, ts []rawToken) ([]byte, map[int]*initializerSpec, error) {
	body := bytes.Clone(src)
	specs := map[int]*initializerSpec{}
	var active *initializerSpec
	var post specification
	depth := 0
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		if t.tok == token.IDENT && (t.lit == "ensures" || t.lit == "share" || t.lit == "invariant") {
			j := i + 1
			for j < len(ts) && ts[j].tok != token.SEMICOLON && ts[j].tok != token.EOF {
				if ts[j].pos.Line != t.pos.Line {
					return nil, nil, unsupported(t.pos, "array initializer annotation must occupy one source line")
				}
				j++
			}
			if j == i+1 || j == len(ts) || ts[j].tok != token.SEMICOLON || ts[j].lit != "\n" {
				return nil, nil, unsupported(t.pos, "array initializer annotation must end with a newline")
			}
			q := specification{kind: t.lit, arg: strings.TrimSpace(string(src[t.pos.Offset+len(t.lit) : ts[j].pos.Offset])), pos: t.pos}
			if len(q.arg) > 1024 || strings.Contains(q.arg, "//") || strings.Contains(q.arg, "/*") {
				return nil, nil, unsupported(q.pos, "array initializer annotation has unsupported text or exceeds size limit")
			}
			switch t.lit {
			case "ensures":
				if depth != 0 || post.kind != "" {
					return nil, nil, unsupported(q.pos, "expected exactly one initializer postcondition before a function")
				}
				post = q
			case "share":
				if depth != 1 || active == nil || active.share.kind != "" || len(active.invariants) != 0 || i == 0 || ts[i-1].tok != token.LBRACE {
					return nil, nil, unsupported(q.pos, "share is supported only at a fresh initializer body's entry")
				}
				active.share = q
			case "invariant":
				if depth != 1 || active == nil || len(active.invariants) >= 3 {
					return nil, nil, unsupported(q.pos, "unsupported initializer invariant position or count")
				}
				active.invariants = append(active.invariants, q)
			}
			for k := t.pos.Offset; k < ts[j].pos.Offset; k++ {
				body[k] = ' '
			}
			i = j
			continue
		}
		if depth == 0 && t.tok == token.FUNC {
			if post.kind == "" {
				return nil, nil, unsupported(t.pos, "initializer requires a supported postcondition")
			}
			active = &initializerSpec{post: post}
			specs[t.pos.Offset] = active
			post = specification{}
		} else if post.kind != "" && t.tok != token.SEMICOLON {
			return nil, nil, unsupported(t.pos, "detached initializer postcondition")
		}
		switch t.tok {
		case token.LBRACE:
			depth++
		case token.RBRACE:
			depth--
			if depth == 0 {
				active = nil
			}
		}
	}
	if post.kind != "" {
		return nil, nil, unsupported(post.pos, "detached initializer postcondition")
	}
	return body, specs, nil
}

func loadRawArrayInitializer(name string, src []byte, ts []rawToken, opts RawOptions) (*Program, error) {
	if opts.Overflow || opts.Int32 {
		return nil, unsupported(ts[0].pos, "raw array initializer requires default mathematical mode")
	}
	body, specs, err := extractArrayInit(src, ts)
	if err != nil {
		return nil, err
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	if len(file.Decls) == 0 || len(file.Decls) > 12 {
		return nil, unsupported(fset.PositionFor(file.Pos(), false), "initializer function count unsupported")
	}
	info := typeInfo()
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", "amd64")}
	// Gobra's named-result method may fall through the body. Go's
	// executable type checker needs the equivalent bare normal return.
	restored := map[*ast.BlockStmt][]ast.Stmt{}
	for _, d := range file.Decls {
		if f, ok := d.(*ast.FuncDecl); ok && f.Body != nil {
			restored[f.Body] = f.Body.List
			f.Body.List = append(append([]ast.Stmt{}, f.Body.List...), &ast.ReturnStmt{Return: f.Body.Rbrace})
		}
	}
	_, err = cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	for b, list := range restored {
		b.List = list
	}
	if err != nil {
		return nil, err
	}
	p := &Program{Package: file.Name.Name, Files: []string{name}}
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		pos := fset.PositionFor(decl.Pos(), false)
		if !ok || specs[pos.Offset] == nil {
			return nil, unsupported(pos, "only fully specified initializer functions are supported")
		}
		f, err := checkArrayInitializer(fn, specs[pos.Offset], info, fset)
		if err != nil {
			return nil, err
		}
		p.Functions = append(p.Functions, f)
		delete(specs, pos.Offset)
	}
	if len(specs) > 0 {
		return nil, unsupported(fset.PositionFor(file.Pos(), false), "unconsumed initializer contracts")
	}
	return p, nil
}

func initName(x ast.Expr, name string) bool {
	id, ok := ast.Unparen(x).(*ast.Ident)
	return ok && id.Name == name
}

func initLen(x ast.Expr, name string) bool {
	c, ok := ast.Unparen(x).(*ast.CallExpr)
	return ok && initName(c.Fun, "len") && !c.Ellipsis.IsValid() && len(c.Args) == 1 && initName(c.Args[0], name)
}

func initializerIntLiteral(x ast.Expr) (int64, bool) {
	a := ast.Unparen(x)
	negative := false
	if u, ok := a.(*ast.UnaryExpr); ok && u.Op == token.SUB {
		negative = true
		a = ast.Unparen(u.X)
	}
	lit, ok := a.(*ast.BasicLit)
	if !ok || lit.Kind != token.INT || !rawConstantLiteral(lit.Value) {
		return 0, false
	}
	text := lit.Value
	if negative {
		text = "-" + text
	}
	n, err := strconv.ParseInt(text, 0, 64)
	return n, err == nil
}

type initializerShape struct {
	array, index string
	length       int64
	params       map[string]*Expr
	function     Function
}

func checkArrayInitializer(fn *ast.FuncDecl, spec *initializerSpec, info *types.Info, fset *token.FileSet) (Function, error) {
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	fail := func(p token.Pos, msg string) (Function, error) { return Function{}, unsupported(pos(p), "%s", msg) }
	shape := initializerShape{params: map[string]*Expr{}, function: Function{Name: fn.Name.Name, Position: pos(fn.Pos()), Mathematical: true, IndependentLinearGoals: true}}
	if fn.Recv != nil || fn.Type.TypeParams != nil || fn.Body == nil || len(fn.Body.List) != 1 || fn.Name.Name == "init" || fn.Name.Name == "_" {
		return fail(fn.Pos(), "initializer requires an ordinary single-loop body")
	}
	sig, ok := info.Defs[fn.Name].Type().(*types.Signature)
	if !ok || sig.Variadic() || sig.Params().Len() > 6 || sig.Results().Len() != 1 {
		return fail(fn.Pos(), "initializer requires a single named array result and scalar arguments")
	}
	result := sig.Results().At(0)
	array, ok := result.Type().(*types.Array)
	if !ok || array.Elem() != types.Typ[types.Int] || array.Len() < 1 || array.Len() > 1024 || !validQuantName(result.Name()) {
		return fail(fn.Type.Results.Pos(), "initializer requires a fixed int array result of length 1 to 1024")
	}
	shape.array, shape.length = result.Name(), array.Len()
	for i := 0; i < sig.Params().Len(); i++ {
		p := sig.Params().At(i)
		if p.Type() != types.Typ[types.Int] || !validQuantName(p.Name()) {
			return fail(fn.Pos(), "initializer inputs must be named int values")
		}
		x := initializerVariable(p.Name())
		shape.params[p.Name()] = x
		shape.function.Inputs = append(shape.function.Inputs, x)
	}
	loop, ok := fn.Body.List[0].(*ast.ForStmt)
	if !ok || len(loop.Body.List) != 1 {
		return fail(fn.Body.Pos(), "initializer requires one store in its for body")
	}
	init, ok := loop.Init.(*ast.AssignStmt)
	if !ok || init.Tok != token.DEFINE || len(init.Lhs) != 1 || len(init.Rhs) != 1 {
		return fail(loop.For, "initializer requires an explicit index declaration")
	}
	id, ok := init.Lhs[0].(*ast.Ident)
	zero, zeroOK := initializerIntLiteral(init.Rhs[0])
	if !ok || !validQuantName(id.Name) || id.Name == shape.array || shape.params[id.Name] != nil || !zeroOK || zero != 0 {
		return fail(init.Pos(), "initializer loop must begin at a fresh index zero")
	}
	shape.index = id.Name
	for _, q := range spec.invariants {
		if q.pos.Offset >= pos(loop.For).Offset {
			return Function{}, unsupported(q.pos, "initializer invariants must precede the loop")
		}
	}
	guard, ok := loop.Cond.(*ast.BinaryExpr)
	post, postOK := loop.Post.(*ast.IncDecStmt)
	if !ok || guard.Op != token.LSS || !initName(guard.X, id.Name) || !initLen(guard.Y, shape.array) || !postOK || post.Tok != token.INC || !initName(post.X, id.Name) {
		return fail(loop.For, "initializer requires index < len(result) and a unit increment")
	}
	length := ast.Unparen(guard.Y).(*ast.CallExpr).Fun.(*ast.Ident)
	if info.Uses[length] != types.Universe.Lookup("len") {
		return fail(length.Pos(), "initializer requires builtin len")
	}
	store, ok := loop.Body.List[0].(*ast.AssignStmt)
	if !ok || store.Tok != token.ASSIGN || len(store.Lhs) != 1 || len(store.Rhs) != 1 {
		return fail(loop.Body.Pos(), "initializer requires one plain array assignment")
	}
	indexed, ok := ast.Unparen(store.Lhs[0]).(*ast.IndexExpr)
	if !ok || !initName(indexed.X, shape.array) || !initName(indexed.Index, shape.index) {
		return fail(store.Pos(), "initializer store must select the current result cell")
	}
	value := shape.scalar(store.Rhs[0])
	if value == nil {
		return fail(store.Pos(), "initializer store value must be an admitted constant or immutable input")
	}
	postValue, err := shape.valueClause(spec.post, true)
	if err != nil {
		return Function{}, err
	}
	shared := spec.share.kind != ""
	if (shared && spec.share.arg != shape.array) || len(spec.invariants) != 2+initializerBool(shared) {
		return fail(loop.For, "initializer requires numeric bounds, exact prefix invariant and a full shared footprint when addressable")
	}
	first := spec.invariants[0]
	x, err := parser.ParseExpr(first.arg)
	if err != nil || !initializerRange(x, shape.index, shape.array, true, true) {
		return Function{}, unsupported(first.pos, "expected 0 <= index && index <= len(result) cut")
	}
	if shared {
		if err := shape.ownershipClause(spec.invariants[1]); err != nil {
			return Function{}, err
		}
	}
	prefix := spec.invariants[len(spec.invariants)-1]
	inv, err := shape.valueClause(prefix, false)
	if err != nil {
		return Function{}, err
	}
	shape.conditions(value, inv, postValue, shared, first.pos, prefix.pos, spec.post.pos, pos(store.Pos()))
	return shape.function, nil
}

func initializerBool(b bool) int {
	if b {
		return 1
	}
	return 0
}

func initializerVariable(name string) *Expr {
	return &Expr{Op: "var", Width: 64, Signed: true, Name: name, MathInt: true}
}
func initializerNumber(n int64) *Expr {
	return &Expr{Op: "const", Width: 64, Signed: true, Bits: uint64(n)}
}

func (s initializerShape) scalar(e ast.Expr) *Expr {
	if n, ok := initializerIntLiteral(e); ok {
		return initializerNumber(n)
	}
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		return s.params[id.Name]
	}
	return nil
}

func initializerRange(x ast.Expr, bound, upper string, useLen, inclusive bool) bool {
	both, ok := ast.Unparen(x).(*ast.BinaryExpr)
	if !ok || both.Op != token.LAND {
		return false
	}
	lo, ok := ast.Unparen(both.X).(*ast.BinaryExpr)
	if !ok || lo.Op != token.LEQ || !initName(lo.Y, bound) {
		return false
	}
	zero, ok := initializerIntLiteral(lo.X)
	if !ok || zero != 0 {
		return false
	}
	hi, ok := ast.Unparen(both.Y).(*ast.BinaryExpr)
	if !ok || !initName(hi.X, bound) {
		return false
	}
	op := token.LSS
	if inclusive {
		op = token.LEQ
	}
	if hi.Op != op {
		return false
	}
	if useLen {
		return initLen(hi.Y, upper)
	}
	return initName(hi.Y, upper)
}

func (s initializerShape) universal(q specification, full bool) (string, ast.Expr, error) {
	sig, text, ok := strings.Cut(q.arg, "::")
	args := strings.Fields(sig)
	if !ok || len(args) != 3 || args[0] != "forall" || args[2] != "int" || !validQuantName(args[1]) || args[1] == s.array || (!full && args[1] == s.index) || s.params[args[1]] != nil {
		return "", nil, unsupported(q.pos, "initializer requires one unshadowed universal integer binder")
	}
	a, b, ok := strings.Cut(text, "==>")
	if !ok || strings.Contains(b, "==>") {
		return "", nil, unsupported(q.pos, "initializer universal requires a single guarded implication")
	}
	x, err := parser.ParseExpr(a)
	upper := s.index
	if full {
		upper = s.array
	}
	if err != nil || !initializerRange(x, args[1], upper, full, false) {
		return "", nil, unsupported(q.pos, "initializer universal does not guard the exact expected range")
	}
	y, err := parser.ParseExpr(b)
	if err != nil {
		return "", nil, unsupported(q.pos, "bad initializer universal body")
	}
	return args[1], y, nil
}

func (s initializerShape) valueClause(q specification, full bool) (*Expr, error) {
	binder, expr, err := s.universal(q, full)
	if err != nil {
		return nil, err
	}
	eq, ok := ast.Unparen(expr).(*ast.BinaryExpr)
	if !ok || eq.Op != token.EQL {
		return nil, unsupported(q.pos, "initializer values must be checked by equality")
	}
	idx, ok := ast.Unparen(eq.X).(*ast.IndexExpr)
	value := s.scalar(eq.Y)
	if !ok || !initName(idx.X, s.array) || !initName(idx.Index, binder) || value == nil {
		return nil, unsupported(q.pos, "initializer equality must describe the quantified cell and an admitted scalar")
	}
	return value, nil
}

func (s initializerShape) ownershipClause(q specification) error {
	binder, expr, err := s.universal(q, true)
	if err != nil {
		return err
	}
	call, ok := ast.Unparen(expr).(*ast.CallExpr)
	if !ok || !initName(call.Fun, "acc") || len(call.Args) != 1 || call.Ellipsis.IsValid() {
		return unsupported(q.pos, "shared initializer requires full ownership of each cell")
	}
	addr, ok := ast.Unparen(call.Args[0]).(*ast.UnaryExpr)
	if !ok || addr.Op != token.AND {
		return unsupported(q.pos, "shared initializer footprint must refer to a cell address")
	}
	idx, ok := ast.Unparen(addr.X).(*ast.IndexExpr)
	if !ok || !initName(idx.X, s.array) || !initName(idx.Index, binder) {
		return unsupported(q.pos, "shared initializer footprint must cover the exact result array")
	}
	return nil
}

// The result is modeled by one universally chosen cell, not a sample. At
// the cut, a second independent integer is its old content. The supported
// store changes that cell iff its index equals i; induction checks both
// cases before the exit can use the prefix invariant. A non-matching
// annotation is never substituted with the stored value.
func (s *initializerShape) conditions(stored, inv, post *Expr, shared bool, boundsSite, invSite, postSite, storeSite token.Position) {
	f := &s.function
	k, i, old := initializerVariable("$cell-index"), initializerVariable("$index#cut"), initializerVariable("$cell-value#cut")
	f.Inputs = append(f.Inputs, k, i, old)
	zero, one, n := initializerNumber(0), initializerNumber(1), initializerNumber(s.length)
	ge := func(x, y *Expr) *Expr { return boolean("ge", x, y) }
	lt := func(x, y *Expr) *Expr { return boolean("lt", x, y) }
	le := func(x, y *Expr) *Expr { return boolean("le", x, y) }
	eq := func(x, y *Expr) *Expr { return boolean("eq", x, y) }
	addGoal := func(condition *Expr, reason string, pos token.Position, abstract bool) {
		f.Goals = append(f.Goals, Goal{Condition: condition, Reason: reason, Position: pos, Abstract: abstract})
	}
	inRange := and(ge(k, zero), lt(k, n))
	cutBounds := and(ge(i, zero), le(i, n))
	cutPrefix := implies(and(inRange, lt(k, i)), eq(old, inv))
	cut := and(cutBounds, cutPrefix)
	// Fresh named result has zero cells, and no cell is initialized by a
	// completed iteration before the initial index zero.
	addGoal(and(ge(zero, zero), le(zero, n)), "initializer bounds establishment", boundsSite, false)
	addGoal(implies(and(inRange, lt(k, zero)), eq(zero, inv)), "initializer prefix establishment", invSite, false)
	if shared {
		// Named result initialization supplies its fresh full pointwise
		// footprint. The accepted body has no transfer/alias operation;
		// storing its value preserves the same resource.
		held := &Expr{Op: "var", Name: "$full-cell-permission#cut"}
		f.Inputs = append(f.Inputs, held)
		cut = and(cut, implies(inRange, held))
		addGoal(implies(and(and(cut, lt(i, n)), eq(k, i)), held), "initializer full write permission", storeSite, true)
		addGoal(implies(and(and(cut, lt(i, n)), inRange), held), "initializer footprint preserved by store", invSite, true)
	}
	body := and(cut, lt(i, n))
	addGoal(implies(body, and(ge(i, zero), lt(i, n))), "initializer index bounds", storeSite, true)
	next := &Expr{Op: "add", Width: 64, Signed: true, Exact: true, Args: []*Expr{i, one}}
	addGoal(implies(body, and(ge(next, zero), le(next, n))), "initializer bounds preservation", boundsSite, true)
	region := and(and(body, inRange), lt(k, next))
	addGoal(implies(and(region, eq(k, i)), eq(stored, inv)), "initializer prefix preservation at written cell", invSite, true)
	addGoal(implies(and(region, not(eq(k, i))), eq(old, inv)), "initializer prefix preservation at untouched cells", invSite, true)
	end := and(and(cut, not(lt(i, n))), inRange)
	addGoal(implies(end, eq(old, post)), "initializer quantified postcondition", postSite, true)
}
