package front

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

type shape struct {
	width  int
	signed bool
}

func scalar(t types.Type) (shape, bool) { return scalarWidth(t, 64) }

func scalarWidth(t types.Type, intWidth int) (shape, bool) {
	if t == nil {
		return shape{}, false
	}
	b, ok := t.Underlying().(*types.Basic)
	if !ok {
		return shape{}, false
	}
	switch b.Kind() {
	case types.Bool, types.UntypedBool:
		return shape{}, true
	case types.Int8:
		return shape{8, true}, true
	case types.Uint8:
		return shape{8, false}, true
	case types.Int16:
		return shape{16, true}, true
	case types.Uint16:
		return shape{16, false}, true
	case types.Int32, types.UntypedRune:
		return shape{32, true}, true
	case types.Uint32:
		return shape{32, false}, true
	case types.Int, types.UntypedInt:
		return shape{intWidth, true}, true
	case types.Int64:
		return shape{64, true}, true
	case types.Uint:
		return shape{intWidth, false}, true
	case types.Uint64:
		return shape{64, false}, true
	default:
		return shape{}, false
	}
}

func term(op string, s shape, args ...*Expr) *Expr {
	return &Expr{Op: op, Width: s.width, Signed: s.signed, Args: args}
}

func (e *Expr) shape() shape { return shape{e.Width, e.Signed} }

func truth(value bool) *Expr {
	e := term("const", shape{})
	if value {
		e.Bits = 1
	}
	return e
}

func boolean(op string, xs ...*Expr) *Expr { return term(op, shape{}, xs...) }

func and(a, b *Expr) *Expr {
	if a.Op == "const" {
		if a.Bits == 1 {
			return b
		}
		return a
	}
	if b.Op == "const" {
		return and(b, a)
	}
	return boolean("and", a, b)
}

func not(e *Expr) *Expr {
	if e.Op == "const" {
		return truth(e.Bits == 0)
	}
	if e.Op == "not" {
		return e.Args[0]
	}
	return boolean("not", e)
}

func implies(a, b *Expr) *Expr { return not(and(a, not(b))) }

func lowerConst(s shape, v constant.Value) (*Expr, error) {
	if s.width == 0 {
		if v.Kind() != constant.Bool {
			return nil, fmt.Errorf("non-Boolean constant %s", v)
		}
		return truth(constant.BoolVal(v)), nil
	}
	if v.Kind() != constant.Int {
		return nil, fmt.Errorf("non-integer constant %s", v)
	}
	e := term("const", s)
	var ok bool
	if s.signed {
		var val int64
		val, ok = constant.Int64Val(v)
		if s.width < 64 {
			bound := int64(1) << (s.width - 1)
			ok = ok && val >= -bound && val < bound
		}
		e.Bits = uint64(val)
	} else {
		e.Bits, ok = constant.Uint64Val(v)
		ok = ok && (s.width == 64 || e.Bits < uint64(1)<<s.width)
	}
	if !ok {
		return nil, fmt.Errorf("constant %s does not fit %v", v, s)
	}
	if s.width < 64 {
		e.Bits &= (uint64(1) << s.width) - 1
	}
	return e, nil
}

var binaryOps = map[token.Token]string{
	token.ADD: "add", token.SUB: "sub", token.MUL: "mul", token.QUO: "div", token.REM: "mod",
	token.LAND: "and", token.LOR: "or",
	token.EQL: "eq", token.NEQ: "ne", token.LSS: "lt", token.LEQ: "le", token.GTR: "gt", token.GEQ: "ge",
}

// Ensure Go constant folding doesn't hide unsupported syntax. Untyped constant
// intermediates legitimately use arbitrary precision until their final value.
func validateConst(info *types.Info, e ast.Expr) error {
	return validateConstWith(info, e, nil)
}

func validateConstWith(info *types.Info, e ast.Expr, staticCall func(*ast.CallExpr) bool) error {
	switch x := e.(type) {
	case *ast.BasicLit:
		if x.Kind == token.INT || x.Kind == token.CHAR {
			return nil
		}
	case *ast.Ident:
		if _, ok := info.Uses[x].(*types.Const); ok {
			return nil
		}
	case *ast.SelectorExpr:
		if _, ok := info.Uses[x.Sel].(*types.Const); ok {
			return nil
		}
	case *ast.ParenExpr:
		return validateConstWith(info, x.X, staticCall)
	case *ast.UnaryExpr:
		if x.Op == token.ADD || x.Op == token.SUB || x.Op == token.NOT || x.Op == token.XOR {
			return validateConstWith(info, x.X, staticCall)
		}
	case *ast.BinaryExpr:
		if binaryOps[x.Op] != "" || constantBitwise(x.Op) {
			if err := validateConstWith(info, x.X, staticCall); err != nil {
				return err
			}
			return validateConstWith(info, x.Y, staticCall)
		}
	case *ast.CallExpr:
		if staticCall != nil && staticCall(x) {
			return nil
		}
		if len(x.Args) == 1 && !x.Ellipsis.IsValid() && info.Types[x.Fun].IsType() {
			if _, ok := scalar(info.Types[x.Fun].Type); ok {
				return validateConstWith(info, x.Args[0], staticCall)
			}
		}
	}
	return fmt.Errorf("unsupported constant syntax %T", e)
}

// Only Go-folded integer bitwise expressions reach this helper. Dynamic
// bitwise and shifts are deliberately separate: the upstream Viper encoding
// does not interpret those as a general fixed-width bitwise calculus.
func constantBitwise(op token.Token) bool {
	switch op {
	case token.AND, token.OR, token.XOR, token.AND_NOT:
		return true
	}
	return false
}

type evaluation struct {
	rawChecked      bool
	assignmentIndex bool
	arrays          map[types.Object][]*Expr
	// records maps a bound record variable to its per-field terms.
	records map[types.Object]map[types.Object]*Expr
	// methodCall, when set, lowers an embedded x.m(...) with the lowerer so
	// its obligations are recorded in source order before the enclosing
	// expression. It is never set for specification clauses.
	methodCall func(*ast.CallExpr, *Expr) (*Expr, error)
	// assumed collects the instantiated ensures of modular method calls
	// lowered inside one expression evaluation, in source order. The
	// recorder conjuncts what has accumulated so far into each later goal,
	// so a premise is never offered to an obligation that precedes it.
	assumed  *[]*Expr
	path     *Expr
	intWidth int
	info     *types.Info
	values   map[types.Object]*Expr
	position func(token.Pos) token.Position
	// A nil recorder is used for exact preconditions, which have no earlier
	// premises on which to justify a finite arithmetic representation.
	record  func(path *Expr, goal Goal) error
	logical bool
	// mathematical evaluates executable integers exactly (Gobra's default
	// unchecked mode): + - * and negation have no overflow obligation.
	mathematical bool
}

func (ev evaluation) check(path *Expr, op string, p token.Pos, args ...*Expr) error {
	if ev.mathematical {
		switch op {
		case "add", "sub", "mul", "neg":
			return nil
		}
		return unsupported(ev.position(p), "unchecked mathematical %s is unsupported", op)
	}
	if ev.record == nil {
		if ev.logical && op != "conv" && op != "div" {
			return nil
		}
		return unsupported(ev.position(p), "dynamic checked operation %s in requires", op)
	}
	reason := "integer overflow: " + op
	if ev.logical {
		reason = "outside finite specification arithmetic: " + op
	}
	return ev.record(ev.premises(path), Goal{
		Condition: boolean(op+"fits", args...), Reason: reason, Position: ev.position(p), ModelBoundary: ev.logical,
	})
}

// checkBinary records the same partial-operation and overflow obligations
// for a binary expression and its compound-assignment equivalent.
// premises extends a path with every call-site postcondition established so
// far in this expression evaluation. Nothing is added to a clause or
// precondition evaluation, which never sets assumed.
func (ev evaluation) premises(path *Expr) *Expr {
	if ev.assumed == nil {
		return path
	}
	for _, c := range *ev.assumed {
		path = and(path, c)
	}
	return path
}

func (ev evaluation) checkBinary(path *Expr, op string, loc token.Pos, a, b *Expr) error {
	if ev.mathematical && (op == "div" || op == "mod") {
		return unsupported(ev.position(loc), "unchecked mathematical %s is unsupported", op)
	}
	switch op {
	case "div", "mod":
		if ev.record == nil {
			return unsupported(ev.position(loc), "dynamic division and remainder in requires")
		}
		if err := ev.record(ev.premises(path), Goal{Condition: boolean("ne", b, term("const", b.shape())), Reason: "division by zero", Position: ev.position(loc)}); err != nil {
			return err
		}
		if op == "div" {
			return ev.check(path, op, loc, a, b)
		}
	case "add", "sub", "mul":
		return ev.check(path, op, loc, a, b)
	}
	return nil
}

func (ev evaluation) expr(e ast.Expr, path *Expr) (*Expr, error) {
	fail := func(format string, args ...any) (*Expr, error) {
		return nil, unsupported(ev.position(e.Pos()), format, args...)
	}
	tv := ev.info.Types[e]
	s, ok := scalarWidth(tv.Type, ev.intWidth)
	if !ok {
		return fail("unsupported expression type %v", tv.Type)
	}
	if call, ok := e.(*ast.CallExpr); ok && ev.mathematical && len(ev.arrays) > 0 && rawFixedArrayLenSyntax(call) {
		return ev.mathematicalArrayLen(call)
	}
	if tv.Value != nil {
		validStatic := func(call *ast.CallExpr) bool {
			if !ev.mathematical || len(ev.arrays) == 0 || !rawFixedArrayLenSyntax(call) {
				return false
			}
			_, err := ev.mathematicalArrayLen(call)
			return err == nil
		}
		if err := validateConstWith(ev.info, e, validStatic); err != nil {
			return fail("%v", err)
		}
		out, err := lowerConst(s, tv.Value)
		if err != nil {
			return fail("%v", err)
		}
		return out, nil
	}
	switch x := e.(type) {
	case *ast.Ident:
		if value := ev.values[ev.info.Uses[x]]; value != nil {
			return value, nil
		}
		return fail("unsupported identifier %q", x.Name)
	case *ast.ParenExpr:
		return ev.expr(x.X, path)
	case *ast.UnaryExpr:
		var op string
		switch x.Op {
		case token.ADD, token.SUB, token.NOT:
		default:
			return fail("unsupported unary operation %s", x.Op)
		}
		a, err := ev.expr(x.X, path)
		if err != nil {
			return nil, err
		}
		switch x.Op {
		case token.ADD:
			return a, nil
		case token.NOT:
			return not(a), nil
		default:
			op = "neg"
			if err := ev.check(path, op, x.OpPos, a); err != nil {
				return nil, err
			}
			result := term(op, s, a)
			result.Exact = ev.logical || ev.mathematical
			return result, nil
		}
	case *ast.BinaryExpr:
		op := binaryOps[x.Op]
		if op == "" {
			return fail("unsupported binary operation %s", x.Op)
		}
		a, err := ev.expr(x.X, path)
		if err != nil {
			return nil, err
		}
		loc := x.OpPos
		if ev.rawChecked {
			loc = x.Pos()
		}
		rhsPath := path
		switch x.Op {
		case token.LAND:
			rhsPath = and(path, a)
		case token.LOR:
			rhsPath = and(path, not(a))
		}
		b, err := ev.expr(x.Y, rhsPath)
		if err != nil {
			return nil, err
		}
		if a.shape() != b.shape() {
			return fail("incompatible lowered operand shapes for %s", x.Op)
		}
		if err := ev.checkBinary(path, op, loc, a, b); err != nil {
			return nil, err
		}
		result := term(op, s, a, b)
		result.Exact = (ev.logical || ev.mathematical) && (op == "add" || op == "sub" || op == "mul" || op == "div" || op == "mod")
		return result, nil
	case *ast.IndexExpr:
		if ev.mathematical {
			return ev.indexMathematicalArray(x, path)
		}
		return ev.indexArrayInput(x, path)
	case *ast.SelectorExpr:
		return ev.selectField(x)
	case *ast.CompositeLit:
		return nil, unsupported(ev.position(x.Pos()), "record literals are only supported as a local initializer")

	case *ast.CallExpr:
		if _, isSel := x.Fun.(*ast.SelectorExpr); isSel && ev.methodCall != nil && !ev.info.Types[x.Fun].IsType() {
			return ev.methodCall(x, path)
		}
		if len(x.Args) != 1 || x.Ellipsis.IsValid() || !ev.info.Types[x.Fun].IsType() {
			return fail("only explicit scalar conversions are supported in expressions; ordinary calls require a single assignment or return value")
		}
		a, err := ev.expr(x.Args[0], path)
		if err != nil {
			return nil, err
		}
		old := a.shape()
		if ev.mathematical {
			return fail("conversions are unsupported in unchecked mathematical mode")
		}
		if old == s {
			return a, nil
		}
		if old.width == 0 || s.width == 0 {
			return fail("non-integer conversion")
		}
		sameSignWidening := old.signed == s.signed && old.width <= s.width
		unsignedToWiderSigned := s.signed && !old.signed && old.width < s.width
		if !sameSignWidening && !unsignedToWiderSigned {
			if err := ev.check(path, "conv", x.Pos(), a, term("const", s)); err != nil {
				return nil, err
			}
		}
		result := term("conv", s, a)
		boundedVariable := a.Op == "var" && (sameSignWidening || unsignedToWiderSigned)
		result.Exact = ev.logical && !boundedVariable
		return result, nil
	}
	return fail("unsupported expression %T", e)
}

// HasExactTerms reports whether any term requires mathematical arithmetic.
func HasExactTerms(expressions []*Expr) bool {
	seen := make(map[*Expr]bool)
	stack := append([]*Expr(nil), expressions...)
	for len(stack) > 0 {
		end := len(stack) - 1
		node := stack[end]
		stack = stack[:end]
		if node.Exact {
			return true
		}
		if !seen[node] {
			seen[node] = true
			stack = append(stack, node.Args...)
		}
	}
	return false
}
