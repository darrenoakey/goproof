package heap

import (
	"go/ast"
	"go/token"
	"go/types"
	"math/big"
	"strconv"
	"strings"
)

const maxPointers = 3
const maxScalars = 3

// source holds a fully checked syntax fragment, independent of alias layouts.
type source struct {
	fset              *token.FileSet
	file              *ast.File
	pkg               *types.Package
	intWidth          int
	width             int
	mathematical      bool
	cellType          string
	deps              []string
	allowCalls        bool
	raw               *RawContracts
	info              *types.Info
	fn                *ast.FuncDecl
	scope             *types.Scope
	parameters        map[string]int
	pointers          []string
	scalars           []string
	scalarTypes       []string
	pointerFormals    []bool
	result            string
	hasResult         bool
	resultWidth       int
	entryFramed       [maxPointers]bool
	requires, ensures []clause
	steps             []step
	statementCount    int
	branchCount       int
}

type clause struct {
	pos        token.Pos
	predicate  *value
	ptr        int
	permission *big.Rat // nil for pure clauses
}

type step struct {
	pos    token.Pos
	target int // cell index for a store
	rhs    *value
	call   *transfer
	branch *heapBranch
	local  types.Object
	exit   bool
}

func (s *source) signature() error {
	if s.fn.Recv != nil || s.fn.Type.TypeParams != nil {
		return s.fail(s.fn.Pos(), "methods and generics")
	}

	for _, f := range s.fn.Type.Params.List {
		ptr, pointer := ast.Unparen(f.Type).(*ast.StarExpr)
		item := f.Type
		if pointer {
			item = ptr.X
		}
		id, ok := ast.Unparen(item).(*ast.Ident)
		if !ok || len(f.Names) == 0 || s.lookup(id.Name) != types.Universe.Lookup(id.Name) {
			return s.fail(f.Pos(), "heap parameters must be named scalar cells or integer values")
		}
		if pointer {
			if id.Name != "bool" && id.Name != "int" && id.Name != "int64" {
				return s.fail(f.Pos(), "unsupported heap cell type")
			}
			if s.cellType != "" && s.cellType != id.Name {
				return s.fail(f.Pos(), "mixed cell types are unsupported")
			}
			s.cellType = id.Name
			switch id.Name {
			case "int":
				s.width = s.intWidth
			case "int64":
				s.width = 64
			}
		} else if id.Name != "int" && id.Name != "int64" {
			return s.fail(f.Pos(), "scalar heap arguments must be integer values")
		}
		for _, name := range f.Names {
			if reserved(name.Name) {
				return s.fail(name.Pos(), "reserved parameter name")
			}
			if pointer {
				index := len(s.pointers)
				s.parameters[name.Name] = index
				s.pointers = append(s.pointers, name.Name)
				s.pointerFormals = append(s.pointerFormals, true)
			} else {
				s.pointerFormals = append(s.pointerFormals, false)
				s.scalars = append(s.scalars, name.Name)
				s.scalarTypes = append(s.scalarTypes, id.Name)
			}
		}
	}
	if len(s.scalars) > maxScalars {
		return s.fail(s.fn.Pos(), "too many integer scalar heap parameters")
	}
	for _, typ := range s.scalarTypes {
		if typ != s.cellType {
			return s.fail(s.fn.Pos(), "heap scalar parameters must match integer cell type")
		}
	}
	if len(s.pointers) == 0 || len(s.pointers) > maxPointers {
		return s.fail(s.fn.Pos(), "need one to three named scalar pointer parameters")
	}
	return s.resultSignature()
}

func (s *source) resultSignature() error {
	fields := s.fn.Type.Results
	if fields == nil {
		return nil
	}
	if fields.NumFields() != 1 {
		return s.fail(fields.Pos(), "at most one scalar heap result")
	}
	f := fields.List[0]
	if s.isBool(f.Type) && len(f.Names) == 1 && !reserved(f.Names[0].Name) {
		s.result = f.Names[0].Name
	} else if id, ok := f.Type.(*ast.Ident); ok && s.raw != nil && s.raw.CheckedIntegers && s.width > 0 && id.Name == s.cellType && s.lookup(id.Name) == types.Universe.Lookup(id.Name) && len(f.Names) == 0 {
		s.resultWidth = s.width
	} else {
		return s.fail(f.Pos(), "result must be a named bool or unnamed checked cell integer")
	}
	s.hasResult = true
	return nil
}

func (s *source) isBool(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && id.Name == "bool" && s.lookup("bool") == types.Universe.Lookup("bool")
}

func (s *source) lookup(name string) types.Object {
	_, obj := s.scope.LookupParent(name, s.fn.Body.Lbrace)
	return obj
}

func reserved(s string) bool {
	switch s {
	case "_", "bool", "true", "false", "nil", "old", "acc":
		return true
	default:
		return false
	}
}

func (s *source) comments(file *ast.File) error {
	for _, group := range file.Comments {
		if group == s.fn.Doc || group.End() < s.fn.Pos() || group.Pos() > s.fn.End() {
			continue
		}
		for _, c := range group.List {
			if _, ok := annotation(c.Text); ok || (strings.HasPrefix(c.Text, "/*") && strings.Contains(c.Text, "@")) {
				return s.fail(c.Pos(), "annotations are supported only in the function contract")
			}
		}
	}
	return nil
}

func annotation(text string) (string, bool) {
	if !strings.HasPrefix(text, "//") {
		return "", false
	}
	line := strings.TrimSpace(text[2:])
	after, ok := strings.CutPrefix(line, "@")
	return strings.TrimSpace(after), ok
}

func (s *source) contract() error {
	if s.fn.Doc != nil && len(s.fn.Doc.List) > 16 {
		return s.fail(s.fn.Doc.Pos(), "function documentation exceeds heap slice limit")
	}
	framed := [2][maxPointers]bool{} // requires and ensures each must frame current reads
	if s.raw != nil {
		for _, line := range s.raw.ByFunction[s.fn] {
			if err := s.addContract(line.Pos, line.Text, &framed); err != nil {
				return err
			}
		}
	} else if s.fn.Doc != nil {
		for _, c := range s.fn.Doc.List {
			if strings.HasPrefix(c.Text, "/*") && strings.Contains(c.Text, "@") {
				return s.fail(c.Pos(), "unsupported block annotation")
			}
			text, ok := annotation(c.Text)
			if ok {
				if err := s.addContract(c.Pos(), text, &framed); err != nil {
					return err
				}
			}
		}
	}
	checkedReturn := s.raw != nil && s.raw.CheckedIntegers && s.hasResult && s.resultWidth > 0 && len(s.requires) > 0
	if len(s.ensures) == 0 && !checkedReturn {
		return s.fail(s.fn.Pos(), "function lacks a supported postcondition")
	}
	return nil
}

func (s *source) addContract(pos token.Pos, text string, framed *[2][maxPointers]bool) error {
	name, arg, _ := strings.Cut(strings.Join(strings.Fields(text), " "), " ")
	if (name != "requires" && name != "ensures") || arg == "" || len(arg) > 512 {
		return s.fail(pos, "expected bounded requires/ensures annotation")
	}
	e, err := parseHeapAssertion(arg)
	if err != nil {
		return s.fail(pos, "invalid heap assertion syntax")
	}
	if name == "requires" {
		return s.conjunct(e, pos, false, &framed[0], 0)
	}
	return s.conjunct(e, pos, true, &framed[1], 0)
}

func (s *source) conjunct(e ast.Expr, pos token.Pos, post bool, framed *[maxPointers]bool, depth int) error {
	if depth > 32 {
		return s.fail(pos, "heap assertion nesting limit")
	}
	e = ast.Unparen(e)
	if bin, ok := e.(*ast.BinaryExpr); ok && bin.Op == token.LAND {
		if err := s.conjunct(bin.X, pos, post, framed, depth+1); err != nil {
			return err
		}
		return s.conjunct(bin.Y, pos, post, framed, depth+1)
	}
	q, err := s.contractTerm(e, pos, post, framed)
	if err != nil {
		return err
	}
	if post {
		s.ensures = append(s.ensures, q)
	} else {
		s.requires = append(s.requires, q)
	}
	return nil
}

func (s *source) contractTerm(e ast.Expr, pos token.Pos, post bool, framed *[maxPointers]bool) (clause, error) {
	if call, ok := e.(*ast.CallExpr); ok && named(call.Fun, "acc") {
		ptr, p, err := s.access(call, pos)
		if err != nil {
			return clause{}, err
		}
		framed[ptr] = true
		if !post {
			s.entryFramed[ptr] = true
		}
		return clause{pos: pos, ptr: ptr, permission: p}, nil
	}
	v, err := s.predicate(e, exprContext{pos: pos, post: post, framed: framed}, 0)
	return clause{pos: pos, predicate: v}, err
}

func (s *source) access(call *ast.CallExpr, pos token.Pos) (int, *big.Rat, error) {
	invalid := func() (int, *big.Rat, error) {
		return 0, nil, s.fail(pos, "expected acc(pointer) or acc(pointer, positive decimal numerator/denominator <= 1)")
	}
	if s.lookup("acc") != nil || call.Ellipsis.IsValid() || len(call.Args) < 1 || len(call.Args) > 2 {
		return invalid()
	}
	ptr, ok := s.parameter(call.Args[0])
	if !ok {
		return invalid()
	}
	if len(call.Args) == 1 {
		return ptr, big.NewRat(1, 1), nil
	}
	div, ok := ast.Unparen(call.Args[1]).(*ast.BinaryExpr)
	if !ok || div.Op != token.QUO {
		return invalid()
	}
	n, d := decimal(div.X), decimal(div.Y)
	if n == 0 || d == 0 || n > d {
		return invalid()
	}
	return ptr, big.NewRat(n, d), nil
}

func decimal(e ast.Expr) int64 {
	n, ok := ast.Unparen(e).(*ast.BasicLit)
	if !ok || n.Kind != token.INT || len(n.Value) > 9 || n.Value[0] == '0' {
		return 0
	}
	x, _ := strconv.ParseInt(n.Value, 10, 64)
	return x
}

func named(e ast.Expr, name string) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && id.Name == name
}

func (s *source) parameter(e ast.Expr) (int, bool) {
	if id, ok := ast.Unparen(e).(*ast.Ident); ok {
		i, found := s.parameters[id.Name]
		return i, found
	}
	return 0, false
}
