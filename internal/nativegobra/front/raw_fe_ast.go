package front

import (
	"go/ast"
	"go/token"
)

// The syntax tree of a whole Gobra file. A node that Go also has is the go/ast
// node, at its place in the source. What Go lacks is a feForm, a feStmt or a
// feMember. docs/parity-lanes/frontend/LOWERING.md says how lanes use it.

// feForm is an expression or a type that Go does not have.
type feForm struct {
	ast.BadExpr // From and To: the extent
	Op          string
	Args        []ast.Expr
	Type        ast.Expr
	Vars        []*ast.Field // bound variables
	Extra       any
}

// feStmt is a statement that Go does not have.
type feStmt struct {
	ast.BadStmt
	Op    string
	Args  []ast.Expr
	Body  []ast.Stmt
	Extra any
}

// feMember is a package member that Go does not have.
type feMember struct {
	ast.BadDecl
	Op    string // "pred", "implements", "pkgInvariant", "friendPkg"
	Name  *ast.Ident
	Recv  *ast.FieldList
	Args  *ast.FieldList
	Body  ast.Expr
	Types []ast.Expr
	Extra any
	// Aliases are the pred P := Q of an implementation proof.
	Aliases []feAlias
}

type feAlias struct {
	name  *ast.Ident
	value ast.Expr
}

// feClause is one requires, ensures, preserves or invariant.
type feClause struct {
	kind string
	pos  token.Pos
	expr ast.Expr
}

// feMeasure is one decreases clause.
type feMeasure struct {
	pos      token.Pos
	tuple    []ast.Expr
	wildcard bool
	cond     ast.Expr
}

// feSpec is the specification of a function, a method, a closure, an outline
// statement or a loop.
type feSpec struct {
	pos      token.Pos
	clauses  []feClause
	measures []feMeasure
	pure     bool
	trusted  bool
	opaque   bool
	mayInit  bool
	opensInv bool
	atomic   bool
	backend  bool
}

func (s *feSpec) empty() bool {
	return len(s.clauses) == 0 && len(s.measures) == 0 && !s.pure && !s.trusted && !s.opaque && !s.mayInit && !s.opensInv && !s.atomic && !s.backend
}

// feClosure is a function literal, which may have a name and a specification.
type feClosure struct {
	name *ast.Ident
	typ  *ast.FuncType
	body *ast.BlockStmt
}

// feSpecUse is a closure spec instance, name{key: value, ...}.
type feSpecUse struct {
	fn     ast.Expr
	params []ast.Expr // a *ast.KeyValueExpr if keyed
}

// feMatchClause is one case of a match; pattern is nil for the default. A
// pattern is a feForm "?name", a composite literal or any other expression.
type feMatchClause struct {
	pos     token.Pos
	pattern ast.Expr
	value   ast.Expr   // in a match expression
	body    []ast.Stmt // in a match statement
}

// feAdtClause is one constructor of an ADT.
type feAdtClause struct {
	name   *ast.Ident
	fields []*ast.Field
}

// feDomainClause is one function or axiom of a domain.
type feDomainClause struct {
	pos   token.Pos
	name  *ast.Ident // nil for an axiom
	typ   *ast.FuncType
	axiom ast.Expr
}

// feFile is one parsed file with what go/ast has no room for.
type feFile struct {
	name string
	fset *token.FileSet
	file *ast.File
	// specs of *ast.FuncDecl, *ast.ForStmt, *ast.RangeStmt, interface methods
	// (*ast.Field), function literals (*feForm) and outlines (*feStmt).
	specs map[ast.Node]*feSpec
	// ghost marks what the word ghost precedes: *ast.FuncDecl, *ast.ValueSpec,
	// *ast.TypeSpec, *feMember and a *ast.Field of parameters or of a struct.
	ghost map[ast.Node]bool
	// shared marks the identifiers that are declared with @ or in a share clause.
	shared map[*ast.Ident]bool
	// implicit marks a constant that repeats the expression above it.
	implicit map[*ast.ValueSpec]*ast.ValueSpec
	with     map[*ast.RangeStmt]*ast.Ident // for .. range e with name
	more     map[*ast.RangeStmt][]ast.Expr // variables before range after the second
	options  bool                          // the file has an option comment that is not a hyper one
	// hyper is what the file's ##(...) asks for the hyper properties; nothing is off,
	// Gobra's default (Config.scala:73). rel expressions type only in extended, with
	// the experimental flag (raw_fe_hyper.go).
	hyper HyperOptions
}

func (f *feFile) at(p token.Pos) token.Position { return f.fset.PositionFor(p, false) }

func feSpan(from, to token.Pos) ast.BadExpr { return ast.BadExpr{From: from, To: to} }

// feUnparen removes parentheses, which Gobra's tree does not keep.
func feUnparen(e ast.Expr) ast.Expr {
	for {
		p, ok := e.(*ast.ParenExpr)
		if !ok {
			return e
		}
		e = p.X
	}
}

func feOp(e ast.Expr) string {
	if x, ok := feUnparen(e).(*feForm); ok {
		return x.Op
	}
	return ""
}
