// Package heap lowers a bounded, straight-line Gobra Boolean-cell fragment to
// native verification conditions. It does not run a solver or certify a proof.
package heap

import (
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
)

// ErrUnsupported marks source outside the checked heap fragment.
var ErrUnsupported = errors.New("unsupported native heap fragment")

// Function is a set of guarded verification conditions. At least one model of
// Assumptions is required before checking Goals; unsatisfiability is not proof.
// Every Input is synthetic, not a source-level Go argument value.
type Function struct {
	Name                string
	Position            token.Position
	Inputs, Assumptions []*Expr
	Goals               []Goal
	Pointers            []string // source formal names in layout order
	Layouts             []Layout // indexed by the first input, $heap-layout
}

// Layout maps each formal to an abstract cell number, with 0 denoting nil.
// A positive number i is associated with the input named $heap-entry-i.
type Layout struct{ References []int }

// Expr is an immutable native term. Width 0 denotes Boolean; Width 8 denotes
// the unsigned synthetic layout index. Signed is always false.
type Expr struct {
	Op     string
	Width  int
	Signed bool
	Bits   uint64
	Name   string
	Args   []*Expr
}

// Goal is an obligation under all the function assumptions.
type Goal struct {
	Condition *Expr
	Reason    string
	Position  token.Position
}

// Applicable selects functions with a syntactically pointer-typed formal.
// Selection says nothing about whether Lower supports the actual function.
func Applicable(fn *ast.FuncDecl) bool {
	for _, field := range fn.Type.Params.List {
		if _, ok := ast.Unparen(field.Type).(*ast.StarExpr); ok {
			return true
		}
	}
	return false
}

// Lower accepts the original comments-enabled AST after successful Go package
// type checking and raw-file validation (including directives and annotation
// markers). The caller must pass the file owning fn and not rewrite its AST.
func Lower(fset *token.FileSet, pkg *types.Package, file *ast.File, fn *ast.FuncDecl) (Function, error) {
	src := source{fset: fset, fn: fn, parameters: make(map[string]int)}
	if !pkg.Complete() || fn.Body == nil {
		return Function{}, src.fail(fn.Pos(), "requires a Go-checked function body")
	}
	src.scope = pkg.Scope().Innermost(fn.Body.Lbrace)
	if src.scope == nil {
		return Function{}, src.fail(fn.Pos(), "missing checked function scope")
	}
	if err := src.signature(); err != nil {
		return Function{}, err
	}
	if err := src.comments(file); err != nil {
		return Function{}, err
	}
	if err := src.contract(); err != nil {
		return Function{}, err
	}
	if err := src.body(); err != nil {
		return Function{}, err
	}
	return src.lower(), nil
}

func (s *source) pos(p token.Pos) token.Position { return s.fset.PositionFor(p, false) }

func (s *source) fail(p token.Pos, msg string) error {
	return fmt.Errorf("%s: %w: %s", s.pos(p), ErrUnsupported, msg)
}

func boolTerm(op string, args ...*Expr) *Expr { return &Expr{Op: op, Args: args} }

func truth(b bool) *Expr {
	if b {
		return &Expr{Op: "const", Bits: 1}
	}
	return &Expr{Op: "const"}
}

func and(a, b *Expr) *Expr {
	if a.Op == "const" {
		if a.Bits == 0 {
			return a
		}
		return b
	}
	if b.Op == "const" {
		if b.Bits == 0 {
			return b
		}
		return a
	}
	return boolTerm("and", a, b)
}

func not(a *Expr) *Expr {
	if a.Op == "const" {
		return truth(a.Bits == 0)
	}
	return boolTerm("not", a)
}
