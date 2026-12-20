package front

import (
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/euf"
)

// OpaqueVerification is a straight-line raw Gobra proof over the equality
// fragment of mathematical Int. Dynamic bitwise results are uninterpreted,
// as in Gobra v26.09 IntEncoding; they are never replaced by Go bit patterns.
// Distinct concrete numerals have different classes. Any finite consistent
// interpretation embeds into the unbounded integer domain by giving unnamed
// classes distinct integer values outside the set of named numerals.
type OpaqueVerification struct {
	Formula euf.Formula
	Goals   []OpaqueGoal
	Updates int // checked deterministic bindings in the symbolic post-state
}

type OpaqueGoal struct {
	Literal  solver.Literal
	Position token.Position
	Reason   string
	Abstract bool
}

func opaqueOperator(t token.Token) token.Token {
	switch t {
	case token.AND_ASSIGN:
		return token.AND
	case token.OR_ASSIGN:
		return token.OR
	case token.XOR_ASSIGN:
		return token.XOR
	case token.AND_NOT_ASSIGN:
		return token.AND_NOT
	case token.SHL_ASSIGN:
		return token.SHL
	case token.SHR_ASSIGN:
		return token.SHR
	}
	return token.ILLEGAL
}

func loadOpaqueRaw(fset *token.FileSet, file *ast.File, specs map[int][]specification, assertions map[int]specification, width int) (*Program, error) {
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	if len(specs) != 0 {
		return nil, unsupported(pos(file.Pos()), "raw uninterpreted bitwise functions cannot carry contracts")
	}
	marks := make(map[ast.Stmt]specification)
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Body == nil || fn.Type.TypeParams != nil || fn.Type.Results != nil || !gobraIdentifier(fn.Name.Name) || fn.Name.Name == "init" || gobraScalarType(fn.Name.Name, true) || fn.Name.Name == "true" || fn.Name.Name == "false" {
			return nil, unsupported(pos(decl.Pos()), "raw uninterpreted bitwise requires straight-line procedures with no results")
		}
		if len(fn.Body.List) > 128 {
			return nil, unsupported(pos(fn.Pos()), "raw uninterpreted bitwise statement limit")
		}
		for _, param := range fn.Type.Params.List {
			if !rawIntegerType(param.Type) || len(param.Names) == 0 {
				return nil, unsupported(pos(param.Pos()), "raw uninterpreted bitwise requires named integer parameters")
			}
		}
		for i, st := range fn.Body.List {
			switch x := st.(type) {
			case *ast.AssignStmt:
				if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
					return nil, unsupported(pos(st.Pos()), "raw uninterpreted bitwise requires single-target assignment")
				}
			case *ast.ExprStmt:
				off := pos(x.Pos()).Offset
				spec, ok := assertions[off]
				if !ok {
					return nil, unsupported(pos(x.Pos()), "unsupported raw expression statement")
				}
				marker, err := opaqueAssertMarker(spec, x.Pos())
				if err != nil {
					return nil, err
				}
				fn.Body.List[i] = marker
				marks[marker] = spec
				delete(assertions, off)
			default:
				return nil, unsupported(pos(st.Pos()), "raw uninterpreted bitwise requires a straight-line body")
			}
		}
	}
	info := typeInfo()
	arch := "amd64"
	if width == 32 {
		arch = "386"
	}
	cfg := types.Config{GoVersion: "go1.23", Sizes: types.SizesFor("gc", arch)}
	pkg, err := cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	if err != nil {
		return nil, err
	}
	p := &Program{Package: pkg.Name(), Files: []string{pos(file.Pos()).Filename}}
	for _, decl := range file.Decls {
		fn := decl.(*ast.FuncDecl)
		b := opaqueBuilder{fset: fset, pkg: pkg, info: info, locals: map[types.Object]opaqueValue{}, symbols: map[opaqueOp]int{}, numbers: map[string]euf.Term{}, comparisons: map[[2]euf.Term]solver.Literal{}}
		b.ver.Formula.Sorts = 1
		b.ver.Formula.Boolean = solver.CNF{Variables: 1, Clauses: [][]solver.Literal{{1}}}
		for _, st := range fn.Body.List {
			if spec, found := marks[st]; found {
				if err := b.assertion(spec, st.Pos()); err != nil {
					return nil, err
				}
				continue
			}
			switch x := st.(type) {
			case *ast.AssignStmt:
				if err := b.assign(x); err != nil {
					return nil, err
				}
			}
		}
		if len(b.ver.Goals) == 0 && b.ver.Updates == 0 {
			return nil, unsupported(pos(fn.Pos()), "raw uninterpreted bitwise body has no checked transitions or obligations")
		}
		p.Functions = append(p.Functions, Function{Name: fn.Name.Name, Position: pos(fn.Pos()), Opaque: &b.ver})
	}
	if len(assertions) != 0 || len(p.Functions) == 0 {
		return nil, unsupported(pos(file.Pos()), "raw uninterpreted bitwise contains detached assertion or no checked body")
	}
	return p, nil
}

// The Go type-checker must see local uses that occur only in raw assertions.
// Mark them as read at the original source location. The marker is never a
// state update or a proof; assertion() type-checks and lowers the actual term.
func opaqueAssertMarker(spec specification, at token.Pos) (ast.Stmt, error) {
	e, err := parser.ParseExpr(spec.arg)
	if err != nil {
		return nil, unsupported(spec.pos, "invalid raw uninterpreted assertion: %v", err)
	}
	var lhs, rhs []ast.Expr
	seen := make(map[string]bool)
	ast.Inspect(e, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && !seen[id.Name] && !gobraScalarType(id.Name, true) && id.Name != "true" && id.Name != "false" {
			seen[id.Name] = true
			lhs = append(lhs, &ast.Ident{NamePos: at, Name: "_"})
			// Compare the scalar to itself: assigning an untyped large
			// integer directly to _ would force default machine int.
			lhsName := &ast.Ident{NamePos: at, Name: id.Name}
			rhsName := &ast.Ident{NamePos: at, Name: id.Name}
			rhs = append(rhs, &ast.BinaryExpr{X: lhsName, OpPos: at, Op: token.EQL, Y: rhsName})
		}
		return true
	})
	if len(lhs) == 0 {
		return &ast.EmptyStmt{Semicolon: at, Implicit: true}, nil
	}
	return &ast.AssignStmt{Lhs: lhs, TokPos: at, Tok: token.ASSIGN, Rhs: rhs}, nil
}

type opaqueOp struct {
	tok   token.Token
	arity int
}

type opaqueValue struct {
	term   euf.Term
	number constant.Value // nil for an uninterpreted value
}

type opaqueBuilder struct {
	fset         *token.FileSet
	pkg          *types.Package
	info         *types.Info
	ver          OpaqueVerification
	locals       map[types.Object]opaqueValue
	symbols      map[opaqueOp]int
	numbers      map[string]euf.Term
	numeralOrder []euf.Term
	comparisons  map[[2]euf.Term]solver.Literal
}

func (b *opaqueBuilder) term(symbol int, args ...euf.Term) euf.Term {
	f := &b.ver.Formula
	term := euf.Term(len(f.Terms))
	f.Terms = append(f.Terms, euf.Application{Symbol: symbol, Args: args})
	return term
}

func (b *opaqueBuilder) fresh(arity int) int {
	f := &b.ver.Formula
	idx := len(f.Symbols)
	f.Symbols = append(f.Symbols, euf.Signature{Inputs: make([]int, arity)})
	return idx
}

func (b *opaqueBuilder) atom(x, y euf.Term) solver.Literal {
	if x == y {
		return 1
	}
	if x > y {
		x, y = y, x
	}
	key := [2]euf.Term{x, y}
	if v := b.comparisons[key]; v != 0 {
		return v
	}
	f := &b.ver.Formula
	f.Boolean.Variables++
	v := solver.Literal(f.Boolean.Variables)
	f.Atoms = append(f.Atoms, euf.Atom{Variable: v, Left: x, Right: y})
	b.comparisons[key] = v
	return v
}

func (b *opaqueBuilder) assume(v solver.Literal) {
	b.ver.Formula.Boolean.Clauses = append(b.ver.Formula.Boolean.Clauses, []solver.Literal{v})
}

func (b *opaqueBuilder) numeral(c constant.Value, p token.Position) (opaqueValue, error) {
	s := c.ExactString()
	if t, ok := b.numbers[s]; ok {
		return opaqueValue{t, c}, nil
	}
	if len(b.numbers) >= 48 {
		return opaqueValue{}, unsupported(p, "raw uninterpreted numeral limit")
	}
	t := b.term(b.fresh(0))
	for _, other := range b.numeralOrder {
		b.assume(-b.atom(t, other))
	}
	b.numbers[s] = t
	b.numeralOrder = append(b.numeralOrder, t)
	return opaqueValue{t, c}, nil
}

func (b *opaqueBuilder) operator(op token.Token, args []opaqueValue, p token.Position) (opaqueValue, error) {
	if op == token.SHL || op == token.SHR {
		count := args[1].number
		if count == nil {
			return opaqueValue{}, unsupported(p, "raw uninterpreted shift requires a known count")
		}
		v := solver.Literal(1)
		if constant.Sign(count) < 0 {
			v = -v
		}
		b.ver.Goals = append(b.ver.Goals, OpaqueGoal{v, p, "shift count may be negative", false})
	}
	k := opaqueOp{op, len(args)}
	sym, ok := b.symbols[k]
	if !ok {
		sym = b.fresh(k.arity)
		b.symbols[k] = sym
	}
	terms := make([]euf.Term, len(args))
	for i, a := range args {
		terms[i] = a.term
	}
	return opaqueValue{term: b.term(sym, terms...)}, nil
}

func (b *opaqueBuilder) value(expr ast.Expr, info *types.Info, p token.Position) (opaqueValue, error) {
	if c := info.Types[expr].Value; c != nil && c.Kind() == constant.Int && rawConstExpression(expr, 0, newConstBudget()) {
		return b.numeral(c, p)
	}
	switch x := ast.Unparen(expr).(type) {
	case *ast.Ident:
		if v, ok := b.locals[info.Uses[x]]; ok {
			return v, nil
		}
	case *ast.BinaryExpr:
		if rawConstOp(x.Op) {
			a, err := b.value(x.X, info, p)
			if err != nil {
				return opaqueValue{}, err
			}
			z, err := b.value(x.Y, info, p)
			if err != nil {
				return opaqueValue{}, err
			}
			return b.operator(x.Op, []opaqueValue{a, z}, p)
		}
	case *ast.UnaryExpr:
		if x.Op == token.XOR {
			a, err := b.value(x.X, info, p)
			if err != nil {
				return opaqueValue{}, err
			}
			return b.operator(x.Op, []opaqueValue{a}, p)
		}
	}
	return opaqueValue{}, unsupported(p, "unsupported raw uninterpreted bitwise operand, arithmetic, or parameter use")
}

func newConstBudget() *int { n := 4096; return &n }

func (b *opaqueBuilder) assign(x *ast.AssignStmt) error {
	p := b.fset.PositionFor(x.Pos(), false)
	id, ok := x.Lhs[0].(*ast.Ident)
	if !ok || id.Name == "_" || gobraScalarType(id.Name, true) || id.Name == "true" || id.Name == "false" {
		return unsupported(p, "raw uninterpreted bitwise requires a nonreserved integer local target")
	}
	obj := b.info.ObjectOf(id)
	if s, ok := scalar(obj.Type()); !ok || s.width == 0 {
		return unsupported(p, "raw uninterpreted bitwise requires integer locals")
	}
	rhs, err := b.value(x.Rhs[0], b.info, p)
	if err != nil {
		return err
	}
	left, present := b.locals[obj]
	switch x.Tok {
	case token.DEFINE:
		if present || b.info.Defs[id] != obj {
			return unsupported(p, "raw uninterpreted definition must create one local")
		}
	case token.ASSIGN:
		if !present {
			return unsupported(p, "raw uninterpreted assignment must target a declared local")
		}
	default:
		op := opaqueOperator(x.Tok)
		if !present || op == token.ILLEGAL {
			return unsupported(p, "unsupported raw uninterpreted compound assignment")
		}
		rhs, err = b.operator(op, []opaqueValue{left, rhs}, p)
		if err != nil {
			return err
		}
	}
	newTerm := b.term(b.fresh(0))
	b.assume(b.atom(newTerm, rhs.term))
	b.locals[obj] = opaqueValue{newTerm, rhs.number}
	b.ver.Updates++
	return nil
}

func (b *opaqueBuilder) assertion(spec specification, at token.Pos) error {
	e, err := parser.ParseExpr(spec.arg)
	if err != nil {
		return unsupported(spec.pos, "invalid raw uninterpreted assertion: %v", err)
	}
	i := typeInfo()
	if err := types.CheckExpr(b.fset, b.pkg, at, e, i); err != nil {
		return unsupported(spec.pos, "invalid raw uninterpreted assertion: %v", err)
	}
	if c := i.Types[e].Value; c != nil && c.Kind() == constant.Bool {
		if err := validateConst(i, e); err != nil {
			return unsupported(spec.pos, "unsupported raw constant assertion: %v", err)
		}
		v := solver.Literal(-1)
		if constant.BoolVal(c) {
			v = 1
		}
		b.ver.Goals = append(b.ver.Goals, OpaqueGoal{v, spec.pos, "assertion", false})
		return nil
	}
	cmp, ok := ast.Unparen(e).(*ast.BinaryExpr)
	if !ok || (cmp.Op != token.EQL && cmp.Op != token.NEQ) {
		return unsupported(spec.pos, "raw uninterpreted assertions require equality or disequality")
	}
	x, err := b.value(cmp.X, i, spec.pos)
	if err != nil {
		return err
	}
	y, err := b.value(cmp.Y, i, spec.pos)
	if err != nil {
		return err
	}
	v := b.atom(x.term, y.term)
	if cmp.Op == token.NEQ {
		v = -v
	}
	b.ver.Goals = append(b.ver.Goals, OpaqueGoal{v, spec.pos, "assertion", x.number == nil || y.number == nil})
	return nil
}
