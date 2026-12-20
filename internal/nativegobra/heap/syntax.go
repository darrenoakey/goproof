package heap

import (
	"go/ast"
	"go/token"
	"go/types"
)

type value struct {
	op          string
	ptr         bool
	index       int
	yes         bool
	left, right *value
}

type exprContext struct {
	pos    token.Pos // for annotations, which have a separate expression file set
	post   bool
	framed *[maxPointers]bool // nil in the executable body
}

func (c exprContext) at(e ast.Expr) token.Pos {
	if c.pos.IsValid() {
		return c.pos
	}
	return e.Pos()
}

func (s *source) predicate(e ast.Expr, c exprContext, depth int) (*value, error) {
	v, err := s.expression(e, c, depth)
	if err != nil {
		return nil, err
	}
	if v.ptr {
		return nil, s.fail(c.at(e), "expected Boolean expression")
	}
	return v, nil
}

func (s *source) expression(e ast.Expr, c exprContext, depth int) (*value, error) {
	if depth > 32 {
		return nil, s.fail(c.at(e), "heap expression nesting limit")
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return s.identifier(x, c)
	case *ast.StarExpr:
		return s.read(x, c, false)
	case *ast.CallExpr:
		if c.post && named(x.Fun, "old") && !x.Ellipsis.IsValid() && len(x.Args) == 1 && s.lookup("old") == nil {
			if read, ok := ast.Unparen(x.Args[0]).(*ast.StarExpr); ok {
				return s.read(read, c, true)
			}
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			v, err := s.predicate(x.X, c, depth+1)
			return &value{op: "not", left: v}, err
		}
	case *ast.BinaryExpr:
		return s.binary(x, c, depth+1)
	}
	return nil, s.fail(c.at(e), "unsupported heap expression (only Boolean operations, pointer equality, *p and postcondition old(*p))")
}

func (s *source) identifier(x *ast.Ident, c exprContext) (*value, error) {
	if i, ok := s.parameters[x.Name]; ok {
		return &value{op: "ref", ptr: true, index: i}, nil
	}
	if c.post && x.Name == s.result {
		return &value{op: "result"}, nil
	}
	if s.lookup(x.Name) == types.Universe.Lookup(x.Name) {
		switch x.Name {
		case "true", "false":
			return &value{op: "bool", yes: x.Name == "true"}, nil
		case "nil":
			return &value{op: "ref", ptr: true, index: -1}, nil
		}
	}
	return nil, s.fail(c.at(x), "unsupported name in heap expression: "+x.Name)
}

func (s *source) read(x *ast.StarExpr, c exprContext, old bool) (*value, error) {
	i, ok := s.parameter(x.X)
	if !ok {
		return nil, s.fail(c.at(x), "dereference must target a pointer formal")
	}
	if !old && c.framed != nil && !c.framed[i] {
		return nil, s.fail(c.at(x), "contract dereference needs earlier acc for the same formal in this contract")
	}
	op := "read"
	if old {
		if !s.entryFramed[i] {
			return nil, s.fail(c.at(x), "old dereference needs earlier requires acc for the same formal")
		}
		op = "old"
	}
	return &value{op: op, index: i}, nil
}

func (s *source) binary(x *ast.BinaryExpr, c exprContext, depth int) (*value, error) {
	l, err := s.expression(x.X, c, depth)
	if err != nil {
		return nil, err
	}
	r, err := s.expression(x.Y, c, depth)
	if err != nil {
		return nil, err
	}
	op := binaryOp(x.Op, l, r)
	if op == "" {
		return nil, s.fail(c.at(x), "unsupported binary expression in heap fragment")
	}
	v := &value{op: op, left: l, right: r}
	if x.Op == token.NEQ {
		v = &value{op: "not", left: v}
	}
	return v, nil
}

func binaryOp(tok token.Token, l, r *value) string {
	var op string
	switch tok {
	case token.EQL, token.NEQ:
		if l.ptr == r.ptr && (!l.ptr || l.index >= 0 || r.index >= 0) {
			op = "eq"
		}
	case token.LAND:
		if !l.ptr && !r.ptr {
			op = "and"
		}
	case token.LOR:
		if !l.ptr && !r.ptr {
			op = "or"
		}
	}
	return op
}

func (s *source) body() error {
	stmts := s.fn.Body.List
	if len(stmts) > 16 {
		return s.fail(s.fn.Body.Lbrace, "heap statement limit")
	}
	for i, st := range stmts {
		switch x := st.(type) {
		case *ast.ReturnStmt:
			if err := s.returnValue(x, i == len(stmts)-1); err != nil {
				return err
			}
		case *ast.AssignStmt:
			if err := s.store(x); err != nil {
				return err
			}
		default:
			return s.fail(st.Pos(), "only single-cell stores and final return are supported")
		}
	}
	if s.result != "" && (len(s.steps) == 0 || s.steps[len(s.steps)-1].target != -1) {
		return s.fail(s.fn.Body.Rbrace, "named result needs an explicit final returned value")
	}
	return nil
}

func (s *source) returnValue(x *ast.ReturnStmt, final bool) error {
	if final && s.result == "" && len(x.Results) == 0 {
		return nil
	}
	if !final || s.result == "" || len(x.Results) != 1 {
		return s.fail(x.Pos(), "unsupported return in heap fragment")
	}
	v, err := s.predicate(x.Results[0], exprContext{}, 0)
	if err == nil {
		s.steps = append(s.steps, step{pos: x.Pos(), target: -1, rhs: v})
	}
	return err
}

func (s *source) store(x *ast.AssignStmt) error {
	if x.Tok != token.ASSIGN || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return s.fail(x.Pos(), "only single-cell stores are supported")
	}
	dst, ok := ast.Unparen(x.Lhs[0]).(*ast.StarExpr)
	if !ok {
		return s.fail(x.Pos(), "store must target *p")
	}
	ptr, ok := s.parameter(dst.X)
	if !ok {
		return s.fail(x.Pos(), "store must target a pointer formal")
	}
	v, err := s.predicate(x.Rhs[0], exprContext{}, 0)
	if err == nil {
		s.steps = append(s.steps, step{pos: x.Pos(), target: ptr, rhs: v})
	}
	return err
}
