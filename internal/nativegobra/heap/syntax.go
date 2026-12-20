package heap

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

type value struct {
	op          string
	ptr         bool
	index       int
	yes         bool
	width       int
	bits        uint64
	logical     bool
	left, right *value
	condition   *value
	local       types.Object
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
	if v.ptr || v.width != 0 {
		return nil, s.fail(c.at(e), "expected Boolean expression")
	}
	return v, nil
}

func (s *source) expression(e ast.Expr, c exprContext, depth int) (*value, error) {
	if depth > 32 {
		return nil, s.fail(c.at(e), "heap expression nesting limit")
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.BasicLit:
		return s.intLiteral(x, c, false)
	case *ast.Ident:
		return s.identifier(x, c)
	case *ast.StarExpr:
		return s.read(x, c, false)
	case *ast.CallExpr:
		if c.post && named(x.Fun, heapConditional) && len(x.Args) == 3 && !x.Ellipsis.IsValid() {
			cond, err := s.predicate(x.Args[0], c, depth+1)
			if err != nil {
				return nil, err
			}
			yes, err := s.predicate(x.Args[1], c, depth+1)
			if err != nil {
				return nil, err
			}
			no, err := s.predicate(x.Args[2], c, depth+1)
			if err != nil {
				return nil, err
			}
			return &value{op: "conditional", condition: cond, left: yes, right: no}, nil
		}
		if c.post && named(x.Fun, "old") && !x.Ellipsis.IsValid() && len(x.Args) == 1 && s.lookup("old") == nil {
			if read, ok := ast.Unparen(x.Args[0]).(*ast.StarExpr); ok {
				return s.read(read, c, true)
			}
		}
	case *ast.UnaryExpr:
		if x.Op == token.SUB {
			if lit, ok := ast.Unparen(x.X).(*ast.BasicLit); ok {
				return s.intLiteral(lit, c, true)
			}
		}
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
	if c.framed == nil && s.info != nil {
		if v, ok := s.info.Uses[x].(*types.Var); ok && s.isLocal(v, x.Name) {
			return &value{op: "local", local: v, width: s.width}, nil
		}
	}

	if i, ok := s.parameters[x.Name]; ok {
		return &value{op: "ref", ptr: true, index: i}, nil
	}
	for i, name := range s.scalars {
		if x.Name == name {
			return &value{op: "scalar", index: i, width: s.width}, nil
		}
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
	return &value{op: op, index: i, width: s.width}, nil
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
	width := 0
	switch op {
	case "add", "sub", "mul":
		if c.framed != nil && !c.post {
			return nil, s.fail(c.at(x), "integer arithmetic in heap requires is unsupported")
		}
		width = l.width
	}

	v := &value{op: op, left: l, right: r, width: width, logical: c.post}
	if x.Op == token.NEQ {
		v = &value{op: "not", left: v}
	}
	return v, nil
}

func binaryOp(tok token.Token, l, r *value) string {
	var op string
	if !l.ptr && !r.ptr && l.width > 0 && l.width == r.width {
		switch tok {
		case token.ADD:
			return "add"
		case token.SUB:
			return "sub"
		case token.MUL:
			return "mul"
		case token.LSS:
			return "lt"
		case token.LEQ:
			return "le"
		case token.GTR:
			return "gt"
		case token.GEQ:
			return "ge"
		}
	}
	switch tok {
	case token.EQL, token.NEQ:
		if l.ptr == r.ptr && l.width == r.width && (!l.ptr || l.index >= 0 || r.index >= 0) {
			op = "eq"
		}
	case token.LAND:
		if !l.ptr && !r.ptr && l.width == 0 && r.width == 0 {
			op = "and"
		}
	case token.LOR:
		if !l.ptr && !r.ptr && l.width == 0 && r.width == 0 {
			op = "or"
		}
	}
	return op
}

func (s *source) body() error {
	steps, err := s.block(s.fn.Body, 0)
	s.steps = steps
	return err
}

type heapBranch struct {
	cond            *value
	then, otherwise []step
}

func (s *source) block(block *ast.BlockStmt, depth int) ([]step, error) {
	if depth > 8 {
		return nil, s.fail(block.Pos(), "heap block nesting limit")
	}
	parent := s.steps
	s.steps = nil
	defer func() { s.steps = parent }()
	for _, st := range block.List {
		s.statementCount++
		if s.statementCount > 48 {
			return nil, s.fail(st.Pos(), "heap statement limit")
		}
		switch x := st.(type) {
		case *ast.ReturnStmt:
			// Keep validating the lexical suffix; execution skips it on
			// this exit path, including any deferred registrations.
			if err := s.returnValue(x); err != nil {
				return nil, err
			}
		case *ast.IfStmt:
			if !s.allowCalls || x.Init != nil {
				return nil, s.fail(x.Pos(), "heap branching in leaf callees and if initializers are unsupported")
			}
			s.branchCount++
			if s.branchCount > 5 {
				return nil, s.fail(x.Pos(), "heap branch limit")
			}
			cond, err := s.predicate(x.Cond, exprContext{}, 0)
			if err != nil {
				return nil, err
			}
			then, err := s.block(x.Body, depth+1)
			if err != nil {
				return nil, err
			}
			br := heapBranch{cond: cond, then: then}
			if x.Else != nil {
				other, ok := x.Else.(*ast.BlockStmt)
				if !ok {
					return nil, s.fail(x.Else.Pos(), "heap else-if is unsupported; use explicit blocks")
				}
				br.otherwise, err = s.block(other, depth+1)
				if err != nil {
					return nil, err
				}
			}
			s.steps = append(s.steps, step{pos: x.Pos(), branch: &br})
		case *ast.BlockStmt:
			inner, err := s.block(x, depth+1)
			if err != nil {
				return nil, err
			}
			s.steps = append(s.steps, inner...)
		case *ast.AssignStmt:
			if err := s.store(x); err != nil {
				return nil, err
			}
		case *ast.ExprStmt:
			call, ok := ast.Unparen(x.X).(*ast.CallExpr)
			if !ok {
				return nil, s.fail(st.Pos(), "unsupported heap expression statement")
			}
			if err := s.addTransfer(call, false, st.Pos()); err != nil {
				return nil, err
			}
		case *ast.DeferStmt:
			if err := s.addTransfer(x.Call, true, st.Pos()); err != nil {
				return nil, err
			}
		default:
			return nil, s.fail(st.Pos(), "unsupported heap statement: expected scalar store, direct call, if, defer or return")
		}
	}
	return s.steps, nil
}

func (s *source) returnValue(x *ast.ReturnStmt) error {
	if !s.hasResult && len(x.Results) == 0 {
		s.steps = append(s.steps, step{pos: x.Pos(), exit: true})
		return nil
	}
	if !s.hasResult || len(x.Results) != 1 {
		return s.fail(x.Pos(), "expected explicit heap return value")
	}
	v, err := s.expression(x.Results[0], exprContext{}, 0)
	if err == nil && (v.ptr || v.width != s.resultWidth) {
		return s.fail(x.Pos(), "return does not match scalar heap result type")
	}
	if err == nil {
		s.steps = append(s.steps, step{pos: x.Pos(), rhs: v, exit: true})
	}
	return err
}

func (s *source) store(x *ast.AssignStmt) error {
	if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return s.fail(x.Pos(), "only single-cell stores are supported")
	}
	if id, ok := x.Lhs[0].(*ast.Ident); ok && s.info != nil {
		return s.storeLocal(x, id)
	}
	dst, ok := ast.Unparen(x.Lhs[0]).(*ast.StarExpr)
	if !ok {
		return s.fail(x.Pos(), "store must target *p")
	}
	ptr, ok := s.parameter(dst.X)
	if !ok {
		return s.fail(x.Pos(), "store must target a pointer formal")
	}
	v, err := s.expression(x.Rhs[0], exprContext{}, 0)
	if err != nil {
		return err
	}
	if v.ptr || v.width != s.width {
		return s.fail(x.Pos(), "heap store needs matching cell value")
	}
	if x.Tok != token.ASSIGN {
		op := ""
		switch x.Tok {
		case token.ADD_ASSIGN:
			op = "add"
		case token.SUB_ASSIGN:
			op = "sub"
		case token.MUL_ASSIGN:
			op = "mul"
		}
		if op == "" || s.width == 0 {
			return s.fail(x.Pos(), "unsupported heap compound store")
		}
		v = &value{op: op, width: s.width, left: &value{op: "read", index: ptr, width: s.width}, right: v}
	}
	s.steps = append(s.steps, step{pos: x.Pos(), target: ptr, rhs: v})
	return nil
}

func (s *source) intLiteral(lit *ast.BasicLit, c exprContext, negative bool) (*value, error) {
	if s.width == 0 || lit.Kind != token.INT || len(lit.Value) > 80 {
		return nil, s.fail(c.at(lit), "unsupported heap integer literal")
	}
	v := constant.MakeFromLiteral(lit.Value, token.INT, 0)
	if v.Kind() != constant.Int {
		return nil, s.fail(c.at(lit), "invalid heap integer literal")
	}
	if negative {
		v = constant.UnaryOp(token.SUB, v, 0)
	}
	n, ok := constant.Int64Val(v)
	if !ok || (s.width == 32 && (n < -1<<31 || n > 1<<31-1)) {
		return nil, s.fail(c.at(lit), "heap integer literal outside the cell width")
	}
	bits := uint64(n)
	if s.width == 32 {
		bits &= (1 << 32) - 1
	}
	return &value{op: "int", width: s.width, bits: bits}, nil
}

// Deliberately exclude parameter/result rebinding, addresses and noncell
// types. A local shadowing a formal is outside this slice, not captured by
// the fallback name lookup. The compiler resolves every accepted local.
func (s *source) isLocal(v *types.Var, name string) bool {
	if s.lookup(name) == v || s.cellType == "" {
		return false
	}
	return v.Type() == types.Universe.Lookup(s.cellType).Type()
}

func (s *source) storeLocal(x *ast.AssignStmt, id *ast.Ident) error {
	pos := x.Pos()
	if x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
		return s.fail(pos, "raw heap locals support only ordinary/short assignment")
	}
	if reserved(id.Name) || s.lookup(id.Name) != nil {
		return s.fail(pos, "raw heap mutable locals cannot bind or shadow a formal or reserved name")
	}
	v, ok := s.info.ObjectOf(id).(*types.Var)
	if !ok || !s.isLocal(v, id.Name) {
		return s.fail(pos, "raw heap local type must match the scalar cell type")
	}
	rhs, err := s.expression(x.Rhs[0], exprContext{}, 0)
	if err != nil {
		return err
	}
	if rhs.ptr || rhs.width != s.width {
		return s.fail(pos, "raw heap local initializer must match its scalar type")
	}
	s.steps = append(s.steps, step{pos: pos, local: v, rhs: rhs})
	return nil
}
