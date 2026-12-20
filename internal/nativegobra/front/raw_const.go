package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// RawConstantTypeErrors reports rejected integer constant declarations, not a
// proof outcome. Only structurally supported const-only snapshots can expose
// this mapped rejection; parse errors and unknown language forms do not.
type RawConstantTypeErrors struct {
	issues []RawConstantDiagnostic
}

// RawConstantDiagnostic preserves the actual typed diagnostic and source site.
type RawConstantDiagnostic struct {
	Position token.Position
	Message  string
}

func (e *RawConstantTypeErrors) Error() string {
	if len(e.issues) == 0 {
		return "native front: constant type rejection"
	}
	return fmt.Sprintf("%s: native front: %d constant type error(s): %s", e.issues[0].Position, len(e.issues), e.issues[0].Message)
}

// Diagnostics returns the full independently collected set in source order.
func (e *RawConstantTypeErrors) Diagnostics() []RawConstantDiagnostic { return slices.Clone(e.issues) }

func rawConstScope(file *ast.File) (present, only bool) {
	only = len(file.Decls) > 0
	for _, decl := range file.Decls {
		d, ok := decl.(*ast.GenDecl)
		if !ok || d.Tok != token.CONST {
			only = false
		} else {
			present = true
		}
	}
	return present, only
}

func rawConstTypecheck(fset *token.FileSet, file *ast.File, info *types.Info, cfg types.Config, constOnly bool) (*types.Package, error) {
	if !constOnly {
		return cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	}
	var issues []RawConstantDiagnostic
	var unmapped bool
	cfg.Error = func(err error) {
		if e, ok := err.(types.Error); ok && len(issues) < 256 {
			pos := fset.PositionFor(e.Pos, false)
			if !pos.IsValid() {
				unmapped = true
			}
			issues = append(issues, RawConstantDiagnostic{pos, e.Msg})
		} else {
			unmapped = true
		}
	}
	pkg, err := cfg.Check("nativegobra/"+file.Name.Name, fset, []*ast.File{file}, info)
	// Never collapse a truncated diagnostic sequence to an apparent exact
	// match. Stdlib type failures that are not positioned remain unmapped.
	if err != nil && !unmapped && len(issues) > 0 && len(issues) < 256 {
		slices.SortStableFunc(issues, func(a, b RawConstantDiagnostic) int { return a.Position.Offset - b.Position.Offset })
		return nil, &RawConstantTypeErrors{issues: issues}
	}
	return pkg, err
}

func rawConstDecl(d *ast.GenDecl) error {
	if d.Tok != token.CONST || len(d.Specs) == 0 {
		return fmt.Errorf("only nonempty raw constant declarations are supported")
	}
	budget := 4096
	for _, spec := range d.Specs {
		v := spec.(*ast.ValueSpec)
		if len(v.Names) != len(v.Values) {
			return fmt.Errorf("raw constants require an explicit initializer for each name")
		}
		for _, n := range v.Names {
			if gobraScalarType(n.Name, true) || n.Name == "true" || n.Name == "false" || !gobraIdentifier(n.Name) {
				return fmt.Errorf("reserved constant name %q", n.Name)
			}
		}
		if v.Type != nil && !rawIntegerType(v.Type) {
			return fmt.Errorf("raw constant declaration requires a bounded integer type")
		}
		for _, e := range v.Values {
			if !rawConstExpression(e, 0, &budget) {
				return fmt.Errorf("unsupported raw constant expression")
			}
		}
	}
	return nil
}

func rawIntegerType(e ast.Expr) bool {
	id, ok := e.(*ast.Ident)
	return ok && id.Name != "bool" && gobraScalarType(id.Name, true)
}

func rawConstExpression(e ast.Expr, depth int, budget *int) bool {
	if depth > 256 || *budget <= 0 {
		return false
	}
	*budget--
	switch x := e.(type) {
	case *ast.BasicLit:
		return x.Kind == token.INT && rawConstantLiteral(x.Value)
	case *ast.Ident:
		return gobraIdentifier(x.Name) && x.Name != "true" && x.Name != "false" && !gobraScalarType(x.Name, true)
	case *ast.ParenExpr:
		return rawConstExpression(x.X, depth+1, budget)
	case *ast.UnaryExpr:
		return (x.Op == token.ADD || x.Op == token.SUB || x.Op == token.XOR) && rawConstExpression(x.X, depth+1, budget)
	case *ast.BinaryExpr:
		return (rawConstOp(x.Op) || x.Op == token.QUO || x.Op == token.REM || x.Op == token.ADD || x.Op == token.SUB || x.Op == token.MUL) &&
			rawConstExpression(x.X, depth+1, budget) && rawConstExpression(x.Y, depth+1, budget)
	case *ast.CallExpr:
		return rawIntegerType(x.Fun) && !x.Ellipsis.IsValid() && len(x.Args) == 1 && rawConstExpression(x.Args[0], depth+1, budget)
	}
	return false
}

func rawConstOp(op token.Token) bool {
	return constantBitwise(op) || op == token.SHL || op == token.SHR
}

// The shared literal subset intentionally includes only decimal and explicit
// binary numerals here. Go's scanner separately checks the literal spelling.
func rawConstantLiteral(text string) bool {
	if len(text) > 1024 {
		return false
	}
	if strings.HasPrefix(text, "0b") || strings.HasPrefix(text, "0B") {
		digits := text[2:]
		return len(digits) != 0 && strings.Trim(digits, "01") == ""
	}
	return text != "" && (len(text) == 1 || text[0] != '0') && strings.Trim(text, "0123456789") == ""
}
