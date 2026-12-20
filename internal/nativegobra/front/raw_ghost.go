package front

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math/big"
	"slices"
)

// The ghost fragment checks Gobra v26.09 source typing for top-level
// `ghost`, `decreases`, `pure func` declarations over the unbounded `integer`
// type. Pinned ExprTyping.scala rejects a bitwise or shift operation whose
// `integer` operand is not a constant expression; only constant integer
// expressions keep Go's untyped-constant bitwise rules. Gobra checks a node
// only after all of its children are well defined, and Info.scala removes
// duplicate messages at one source site. The checker reports only these
// source-backed rejections. Every other typing rule, every unmodeled
// language form, and every well-typed snapshot is unsupported: no ghost
// function is lowered to the prover.
const (
	ghostBitwiseMessage = "bitwise operations are not defined for the `integer` type"
	ghostShiftMessage   = "shift operations are not defined for the `integer` type"
	// Gobra's MAX_SHIFT bound for an unbounded left operand. Larger constant
	// counts have their own diagnostics, which are not modeled here.
	ghostMaxShift  = 512
	ghostMaxBits   = 1 << 12
	ghostMaxNodes  = 4096
	ghostMaxDepth  = 256
	ghostLiteralMx = 1024
)

// rawGhostSnapshot selects the ghost path for any use of the ghost keyword,
// so such a snapshot can never reach the ordinary raw scalar lowering.
func rawGhostSnapshot(ts []rawToken) bool {
	for _, t := range ts {
		if t.tok == token.IDENT && t.lit == "ghost" {
			return true
		}
	}
	return false
}

// checkRawGhost always returns an error: *RawTypeErrors for a fully checked
// rejection, otherwise an unsupported diagnostic.
func checkRawGhost(name string, src []byte, ts []rawToken) error {
	body, err := blankGhostModifiers(src, ts)
	if err != nil {
		return err
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return err
	}
	c := ghostChecker{fset: fset, budget: ghostMaxNodes, seen: make(map[RawTypeDiagnostic]bool)}
	if !gobraIdentifier(file.Name.Name) || len(file.Imports) != 0 || len(file.Decls) == 0 {
		return unsupported(fset.PositionFor(file.Package, false), "raw ghost snapshot requires a plain package of ghost functions")
	}
	names := make(map[string]bool)
	for _, decl := range file.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok {
			return unsupported(fset.PositionFor(decl.Pos(), false), "raw ghost snapshot supports only ghost pure functions")
		}
		if !ghostName(fn.Name.Name) || names[fn.Name.Name] {
			return unsupported(fset.PositionFor(fn.Name.Pos(), false), "unsupported or duplicate ghost function name %q", fn.Name.Name)
		}
		names[fn.Name.Name] = true
		if err := c.function(fn); err != nil {
			return err
		}
	}
	if len(c.issues) == 0 {
		return unsupported(fset.PositionFor(file.Package, false), "well-typed ghost integer functions have no native proof lowering")
	}
	slices.SortStableFunc(c.issues, func(a, b RawTypeDiagnostic) int { return a.Position.Offset - b.Position.Offset })
	return &RawTypeErrors{issues: c.issues}
}

// blankGhostModifiers accepts each top-level declaration only as `ghost`
// and a bare `decreases`, each ending its line, then `pure func`
// on one line. The modifiers are replaced by spaces so the remaining Go
// syntax keeps exact offsets. Every token outside these headers must belong
// to the small integer expression language checked below.
func blankGhostModifiers(src []byte, ts []rawToken) ([]byte, error) {
	body := slices.Clone(src)
	blank := func(t rawToken) {
		for k := t.pos.Offset; k < t.pos.Offset+len(t.lit); k++ {
			body[k] = ' '
		}
	}
	endsLine := func(i int) bool {
		return i+1 < len(ts) && ts[i+1].tok == token.SEMICOLON && ts[i+1].lit == "\n"
	}
	depth := 0
	for i := 0; i < len(ts); i++ {
		t := ts[i]
		if depth == 0 && t.tok == token.IDENT && t.lit == "ghost" {
			if i == 0 || ts[i-1].tok != token.SEMICOLON || !endsLine(i) {
				return nil, unsupported(t.pos, "raw ghost modifier must stand alone before a top-level function")
			}
			blank(t)
			i += 2
			// Require the bare measure, so the result never depends on
			// the harness option that waives pure-function termination.
			if i >= len(ts) || ts[i].tok != token.IDENT || ts[i].lit != "decreases" || !endsLine(i) {
				return nil, unsupported(t.pos, "raw ghost function requires a bare decreases clause on its own line")
			}
			blank(ts[i])
			i += 2
			if i+1 >= len(ts) || ts[i].tok != token.IDENT || ts[i].lit != "pure" || ts[i+1].tok != token.FUNC || ts[i+1].pos.Line != ts[i].pos.Line {
				return nil, unsupported(t.pos, "raw ghost declaration must be a pure function")
			}
			blank(ts[i])
			i++ // The func token itself.
			continue
		}
		switch t.tok {
		case token.LBRACE:
			depth++
		case token.RBRACE:
			depth--
		case token.FUNC:
			return nil, unsupported(t.pos, "raw ghost snapshot requires every function to be ghost and pure")
		case token.IDENT:
			if t.lit != "integer" && !gobraIdentifier(t.lit) {
				return nil, unsupported(t.pos, "unsupported Gobra identifier %q in raw ghost code", t.lit)
			}
		case token.INT:
			if len(t.lit) > ghostLiteralMx || !gobraIntToken(t) {
				return nil, unsupported(t.pos, "unsupported raw ghost integer literal")
			}
		case token.PACKAGE, token.RETURN, token.LPAREN, token.RPAREN, token.COMMA, token.SEMICOLON, token.EOF,
			token.ADD, token.SUB, token.MUL, token.QUO, token.REM,
			token.AND, token.OR, token.XOR, token.AND_NOT, token.SHL, token.SHR:
		default:
			return nil, unsupported(t.pos, "unsupported token %s in raw ghost code", t.tok)
		}
	}
	return body, nil
}

func ghostName(name string) bool {
	return gobraIdentifier(name) && name != "init" && name != "main" && !gobraScalarType(name, true) && name != "true" && name != "false"
}

type ghostChecker struct {
	fset   *token.FileSet
	params map[string]bool
	budget int
	issues []RawTypeDiagnostic
	seen   map[RawTypeDiagnostic]bool
}

// ghostValue is one checked expression of type `integer`. A nil constant is
// a non-constant expression; invalid expressions suppress ancestor checks.
type ghostValue struct {
	constant *big.Int
	valid    bool
}

func (c *ghostChecker) unsupported(n ast.Node, message string) error {
	return unsupported(c.fset.PositionFor(n.Pos(), false), "%s", message)
}

func (c *ghostChecker) function(fn *ast.FuncDecl) error {
	if fn.Recv != nil || fn.Type.TypeParams != nil || fn.Body == nil {
		return c.unsupported(fn, "raw ghost code requires an ordinary body-bearing function")
	}
	c.params = make(map[string]bool)
	for _, field := range fn.Type.Params.List {
		if !ghostIntegerType(field.Type) || len(field.Names) == 0 {
			return c.unsupported(field, "raw ghost parameters must be named `integer` values")
		}
		for _, id := range field.Names {
			if !ghostName(id.Name) || c.params[id.Name] {
				return c.unsupported(id, "unsupported or duplicate raw ghost parameter name")
			}
			c.params[id.Name] = true
		}
	}
	results := fn.Type.Results
	if results == nil || len(results.List) != 1 || len(results.List[0].Names) != 0 || !ghostIntegerType(results.List[0].Type) {
		return c.unsupported(fn.Type, "raw ghost function requires one unnamed `integer` result")
	}
	if len(fn.Body.List) != 1 {
		return c.unsupported(fn.Body, "raw ghost pure function body must be one return statement")
	}
	ret, ok := fn.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return c.unsupported(fn.Body.List[0], "raw ghost pure function body must return one expression")
	}
	// An integer value is assignable to the integer result, so the return
	// statement adds no diagnostic of its own.
	_, err := c.expr(ret.Results[0], 0)
	return err
}

func ghostIntegerType(e ast.Expr) bool {
	id, ok := e.(*ast.Ident)
	return ok && id.Name == "integer"
}

func (c *ghostChecker) reject(n ast.Node, message string) {
	d := RawTypeDiagnostic{Position: c.fset.PositionFor(n.Pos(), false), Message: message}
	if !c.seen[d] {
		c.seen[d] = true
		c.issues = append(c.issues, d)
	}
}

func (c *ghostChecker) expr(e ast.Expr, depth int) (ghostValue, error) {
	if depth > ghostMaxDepth || c.budget <= 0 {
		return ghostValue{}, c.unsupported(e, "raw ghost expression exceeds the checked size")
	}
	c.budget--
	switch x := e.(type) {
	case *ast.Ident:
		if !c.params[x.Name] {
			return ghostValue{}, c.unsupported(x, "raw ghost expression may name only integer parameters")
		}
		return ghostValue{valid: true}, nil
	case *ast.BasicLit:
		v, ok := new(big.Int).SetString(x.Value, 10)
		if x.Kind != token.INT || !ok {
			return ghostValue{}, c.unsupported(x, "unsupported raw ghost literal")
		}
		return c.constant(x, v)
	case *ast.ParenExpr:
		return c.expr(x.X, depth+1)
	case *ast.UnaryExpr:
		return c.unary(x, depth)
	case *ast.BinaryExpr:
		return c.binary(x, depth)
	}
	return ghostValue{}, c.unsupported(e, fmt.Sprintf("unsupported raw ghost expression %T", e))
}

func (c *ghostChecker) constant(n ast.Node, v *big.Int) (ghostValue, error) {
	if v.BitLen() > ghostMaxBits {
		return ghostValue{}, c.unsupported(n, "raw ghost constant exceeds the checked size")
	}
	return ghostValue{constant: v, valid: true}, nil
}

func (c *ghostChecker) unary(x *ast.UnaryExpr, depth int) (ghostValue, error) {
	if x.Op != token.ADD && x.Op != token.SUB && x.Op != token.XOR {
		return ghostValue{}, c.unsupported(x, "unsupported raw ghost unary operator")
	}
	v, err := c.expr(x.X, depth+1)
	if err != nil || !v.valid {
		return ghostValue{}, err
	}
	if v.constant == nil {
		if x.Op == token.XOR {
			c.reject(x, ghostBitwiseMessage)
			return ghostValue{}, nil
		}
		return v, nil
	}
	switch x.Op {
	case token.SUB:
		return c.constant(x, new(big.Int).Neg(v.constant))
	case token.XOR:
		return c.constant(x, new(big.Int).Not(v.constant))
	}
	return v, nil
}

func (c *ghostChecker) binary(x *ast.BinaryExpr, depth int) (ghostValue, error) {
	switch x.Op {
	case token.ADD, token.SUB, token.MUL, token.QUO, token.REM, token.AND, token.OR, token.XOR, token.AND_NOT, token.SHL, token.SHR:
	default:
		return ghostValue{}, c.unsupported(x, "unsupported raw ghost binary operator")
	}
	// Both operands are checked even when one of them is ill typed.
	l, err := c.expr(x.X, depth+1)
	if err != nil {
		return ghostValue{}, err
	}
	r, err := c.expr(x.Y, depth+1)
	if err != nil {
		return ghostValue{}, err
	}
	if !l.valid || !r.valid {
		return ghostValue{}, nil
	}
	a, b := l.constant, r.constant
	switch x.Op {
	case token.QUO, token.REM:
		if b != nil && b.Sign() == 0 {
			return ghostValue{}, c.unsupported(x.Y, "raw ghost division by a constant zero is unsupported")
		}
	case token.AND, token.OR, token.XOR, token.AND_NOT:
		if a == nil || b == nil {
			c.reject(x, ghostBitwiseMessage)
			return ghostValue{}, nil
		}
	case token.SHL, token.SHR:
		if b != nil && (b.Sign() < 0 || b.Cmp(big.NewInt(ghostMaxShift)) > 0) {
			return ghostValue{}, c.unsupported(x.Y, "raw ghost constant shift count outside [0, 512] is unsupported")
		}
		if a == nil {
			c.reject(x, ghostShiftMessage)
			return ghostValue{}, nil
		}
		if b == nil {
			return ghostValue{}, c.unsupported(x, "raw ghost constant shifted by a non-constant count is unsupported")
		}
	}
	if a == nil || b == nil {
		return ghostValue{valid: true}, nil
	}
	v := new(big.Int)
	switch x.Op {
	case token.ADD:
		v.Add(a, b)
	case token.SUB:
		v.Sub(a, b)
	case token.MUL:
		v.Mul(a, b)
	case token.QUO:
		v.Quo(a, b) // Truncated, as Scala BigInt division.
	case token.REM:
		v.Rem(a, b)
	case token.AND:
		v.And(a, b)
	case token.OR:
		v.Or(a, b)
	case token.XOR:
		v.Xor(a, b)
	case token.AND_NOT:
		v.AndNot(a, b)
	case token.SHL:
		v.Lsh(a, uint(b.Uint64()))
	case token.SHR:
		v.Rsh(a, uint(b.Uint64())) // Arithmetic, as Scala BigInt >>.
	}
	return c.constant(x, v)
}
