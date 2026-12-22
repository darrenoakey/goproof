package heap

// Record-field permission lane: ordinary single-struct records whose fields
// are mathematical ints. A location is a (cell, field) pair; fractional
// permission accounting is per location, so acc(&p.f, 1/2) grants reading f
// only, never writing it and never any other field. Fresh allocations own
// every field fully, pointer copies alias the same cells, and verified leaf
// or modular calls transfer exactly the permissions their contracts demand
// for the actual (possibly aliased) cells. Anything outside this fragment
// is refused, never approximated.

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

// RawFieldContracts is a validated raw file's contract/assertion table for
// the record-field lane. Positions are in the caller's file set.
type RawFieldContracts struct {
	ByFunction map[*ast.FuncDecl][]ContractLine
	Asserts    map[*ast.FuncDecl][]ContractLine
	TypeErrors []ContractLine     // ill-typed contract parts; any one rejects the file
	Shared     map[token.Pos]bool // names marked `@`; true once a declaration used the mark
}

type fieldLoc struct {
	cell, field int
}

type fieldClause struct {
	pos       token.Pos
	ptrFormal int   // -1 when pure, and in assertions
	base      *fval // the pointer, in assertions only
	field     int
	perm      *amount // nil when pure
	pure      *fval
}

type fval struct {
	op          string // const, scalar, field, oldfield, ptref, recval, add, sub, mul, eq, ne, lt, le, gt, ge, and, or, not, neg
	bits        uint64
	obj         types.Object // scalar or pointer variable
	field       int
	isNil       bool
	left, right *fval
}

type fieldSource struct {
	lowerer    *fieldLowerer
	fn         *ast.FuncDecl
	ptrFormals []types.Object // *Record formals in order
	ptrNames   []string
	scalars    []types.Object // int formals in order
	scalarName []string
	requires   []fieldClause
	ensures    []fieldClause
	steps      []fieldStep
	deps       []string
	illFormed  token.Pos // a requires amount that divides by zero
}

type fieldStep struct {
	pos    token.Pos
	kind   string // alloc, ptr, fieldstore, scalarstore, assert, call, branch, return
	obj    types.Object
	field  int
	rhs    *fval
	values []*fval // allocation field values, in field order
	call   *fieldCall
	cond   *fval
	then   []fieldStep
	other  []fieldStep
	assert []fieldClause
}

type fieldCall struct {
	callee *fieldSource
	name   string
	args   []fieldArg
}

type fieldArg struct {
	isPtr bool
	ptr   *fval
	val   *fval
}

type fieldLowerer struct {
	fset      *token.FileSet
	pkg       *types.Package
	file      *ast.File
	raw       *RawFieldContracts
	info      *types.Info
	structObj types.Object
	fields    []string
	fieldIdx  map[string]int
	cache     map[*ast.FuncDecl]*fieldSource
	consumed  map[token.Pos]bool
	havoc     int
	inputs    []*Expr // extra inputs for the function currently being lowered

	withoutEnsures bool // do not assume what callees promise about values
}

func (l *fieldLowerer) fail(pos token.Pos, msg string) error {
	return fmt.Errorf("%s: %w: record field: %s", l.fset.PositionFor(pos, false), ErrUnsupported, msg)
}

func isRecordPtr(l *fieldLowerer, obj types.Object) bool {
	v, ok := obj.(*types.Var)
	if !ok {
		return false
	}
	ptr, ok := v.Type().Underlying().(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := ptr.Elem().(*types.Named)
	return ok && named.Obj() == l.structObj
}

// isShared reports a struct variable marked `@`. It is lowered as a pointer
// that always names its own fresh cell: `&x` is that pointer, and `x.f` reads
// through it. A struct variable without the mark has no address and is refused.
func isShared(l *fieldLowerer, obj types.Object) bool {
	v, ok := obj.(*types.Var)
	if !ok {
		return false
	}
	named, ok := v.Type().(*types.Named)
	_, marked := l.raw.Shared[v.Pos()]
	return ok && named.Obj() == l.structObj && marked
}

// formals lists the receiver, if any, and then the parameters.
func formals(fn *ast.FuncDecl) []*ast.Ident {
	var out []*ast.Ident
	if fn.Recv != nil {
		out = append(out, fn.Recv.List[0].Names...)
	}
	for _, f := range fn.Type.Params.List {
		out = append(out, f.Names...)
	}
	return out
}

func (l *fieldLowerer) functionName(fn *ast.FuncDecl) string {
	if fn.Recv != nil {
		return l.structObj.Name() + "." + fn.Name.Name
	}
	return fn.Name.Name
}

func isIntVar(l *fieldLowerer, obj types.Object) bool {
	v, ok := obj.(*types.Var)
	return ok && v.Type() == types.Universe.Lookup("int").Type()
}

// LowerRawFields lowers one function of a homogeneous record package.
func LowerRawFields(fset *token.FileSet, pkg *types.Package, file *ast.File, fn *ast.FuncDecl, raw *RawFieldContracts, info *types.Info) (Function, error) {
	l, err := newFieldLowerer(fset, pkg, file, raw, info)
	if err != nil {
		return Function{}, err
	}
	src, err := l.parse(fn)
	if err != nil {
		return Function{}, err
	}
	f := l.lower(src)
	if len(src.deps) != 0 {
		l.withoutEnsures = true
		strict := l.lower(src)
		f.WithoutEnsures = &strict
	}
	return f, nil
}

func newFieldLowerer(fset *token.FileSet, pkg *types.Package, file *ast.File, raw *RawFieldContracts, info *types.Info) (*fieldLowerer, error) {
	l := &fieldLowerer{fset: fset, pkg: pkg, file: file, raw: raw, info: info, fieldIdx: make(map[string]int), cache: make(map[*ast.FuncDecl]*fieldSource), consumed: make(map[token.Pos]bool)}
	structs := 0
	for _, d := range file.Decls {
		gd, ok := d.(*ast.GenDecl)
		if !ok || gd.Tok != token.TYPE {
			continue
		}
		for _, spec := range gd.Specs {
			ts := spec.(*ast.TypeSpec)
			st, ok := ts.Type.(*ast.StructType)
			if !ok {
				return nil, l.fail(ts.Pos(), "only a struct record type is supported")
			}
			structs++
			if structs > 1 {
				return nil, l.fail(ts.Pos(), "only one record type is supported")
			}
			l.structObj = info.Defs[ts.Name]
			if l.structObj == nil {
				return nil, l.fail(ts.Pos(), "record type is not type-checked")
			}
			for _, f := range st.Fields.List {
				id, ok := f.Type.(*ast.Ident)
				if !ok || id.Name != "int" || len(f.Names) == 0 {
					return nil, l.fail(f.Pos(), "record fields must be named int fields")
				}
				for _, n := range f.Names {
					if _, dup := l.fieldIdx[n.Name]; dup {
						return nil, l.fail(n.Pos(), "duplicate record field")
					}
					l.fieldIdx[n.Name] = len(l.fields)
					l.fields = append(l.fields, n.Name)
				}
			}
		}
	}
	if structs == 0 || len(l.fields) == 0 {
		return nil, l.fail(file.Pos(), "record package needs one struct type with int fields")
	}
	return l, nil
}

func (l *fieldLowerer) parse(fn *ast.FuncDecl) (*fieldSource, error) {
	if src, ok := l.cache[fn]; ok {
		return src, nil
	}
	src := &fieldSource{lowerer: l, fn: fn}
	l.cache[fn] = src // cycles are rejected later by the program call-DAG gate
	if fn.Type.TypeParams != nil || fn.Body == nil || fn.Recv != nil && len(fn.Recv.List[0].Names) != 1 {
		return nil, l.fail(fn.Pos(), "unnamed receivers, generics and body-less functions are unsupported")
	}
	if fn.Type.Results != nil && fn.Type.Results.NumFields() != 0 {
		return nil, l.fail(fn.Type.Results.Pos(), "record functions must not return values")
	}
	for _, name := range formals(fn) {
		obj := l.info.Defs[name]
		if obj == nil {
			return nil, l.fail(name.Pos(), "parameter is not type-checked")
		}
		switch {
		case isRecordPtr(l, obj):
			src.ptrFormals = append(src.ptrFormals, obj)
			src.ptrNames = append(src.ptrNames, name.Name)
		case isIntVar(l, obj):
			src.scalars = append(src.scalars, obj)
			src.scalarName = append(src.scalarName, name.Name)
		default:
			return nil, l.fail(name.Pos(), "record parameters must be record pointers or int values")
		}
	}
	if len(src.ptrFormals) > maxPointers {
		return nil, l.fail(fn.Pos(), "too many record pointer parameters")
	}
	if err := l.contracts(src); err != nil {
		return nil, err
	}
	steps, err := l.block(src, fn.Body)
	if err != nil {
		return nil, err
	}
	src.steps = steps
	for _, line := range l.raw.Asserts[fn] {
		if !l.consumed[line.Pos] {
			return nil, l.fail(line.Pos, "body assertion marker was not consumed")
		}
	}
	return src, nil
}

func (l *fieldLowerer) contracts(src *fieldSource) error {
	framedReq := make(map[[2]int]bool)
	framedEns := make(map[[2]int]bool)
	for _, line := range l.raw.ByFunction[src.fn] {
		name, arg, _ := strings.Cut(strings.Join(strings.Fields(line.Text), " "), " ")
		if (name != "requires" && name != "ensures") || arg == "" || len(arg) > 512 {
			return l.fail(line.Pos, "expected bounded requires/ensures annotation")
		}
		e, err := parseHeapAssertion(arg)
		if err != nil {
			return l.fail(line.Pos, "invalid record assertion syntax")
		}
		post := name == "ensures"
		framed := framedReq
		if post {
			framed = framedEns
		}
		if err := l.conjunct(src, e, line.Pos, post, framed, framedReq, 0); err != nil {
			return err
		}
	}
	return nil
}

func (l *fieldLowerer) conjunct(src *fieldSource, e ast.Expr, pos token.Pos, post bool, framed, framedReq map[[2]int]bool, depth int) error {
	if depth > 32 {
		return l.fail(pos, "record assertion nesting limit")
	}
	e = ast.Unparen(e)
	if bin, ok := e.(*ast.BinaryExpr); ok && bin.Op == token.LAND {
		if err := l.conjunct(src, bin.X, pos, post, framed, framedReq, depth+1); err != nil {
			return err
		}
		return l.conjunct(src, bin.Y, pos, post, framed, framedReq, depth+1)
	}
	if call, ok := e.(*ast.CallExpr); ok && named(call.Fun, "acc") {
		ptr, field, perm, err := l.access(src, call, pos, post)
		if err != nil {
			return err
		}
		framed[[2]int{ptr, field}] = true
		cl := fieldClause{pos: pos, ptrFormal: ptr, field: field, perm: perm}
		if post {
			src.ensures = append(src.ensures, cl)
		} else {
			src.requires = append(src.requires, cl)
		}
		return nil
	}
	v, err := l.pure(src, e, pos, post, framed, framedReq)
	if err != nil {
		return err
	}
	if v.kind() != "bool" {
		return l.fail(pos, "a contract clause needs a Boolean expression")
	}
	cl := fieldClause{pos: pos, ptrFormal: -1, pure: v}
	if post {
		src.ensures = append(src.ensures, cl)
	} else {
		src.requires = append(src.requires, cl)
	}
	return nil
}

func (l *fieldLowerer) access(src *fieldSource, call *ast.CallExpr, pos token.Pos, post bool) (int, int, *amount, error) {
	invalid := func() (int, int, *amount, error) {
		return 0, 0, nil, l.fail(pos, "expected acc(&formal.field), acc(&formal.field, _) or acc(&formal.field, constant numerator/denominator)")
	}
	if call.Ellipsis.IsValid() || len(call.Args) < 1 || len(call.Args) > 2 {
		return invalid()
	}
	base, fi, ok := l.fieldAddress(call.Args[0])
	if !ok {
		return invalid()
	}
	pi := slices.IndexFunc(src.ptrFormals, func(o types.Object) bool { return o.Name() == base })
	if pi < 0 {
		return invalid()
	}
	perm, err := l.amount(src, call, pos, post)
	return pi, fi, perm, err
}

// fieldAddress splits `&x.f` into the name x and the index of f.
func (l *fieldLowerer) fieldAddress(e ast.Expr) (string, int, bool) {
	un, ok := ast.Unparen(e).(*ast.UnaryExpr)
	if !ok || un.Op != token.AND {
		return "", 0, false
	}
	sel, ok := ast.Unparen(un.X).(*ast.SelectorExpr)
	if !ok {
		return "", 0, false
	}
	id, ok := ast.Unparen(sel.X).(*ast.Ident)
	fi, found := l.fieldIdx[sel.Sel.Name]
	return identName(id), fi, ok && found
}

func identName(id *ast.Ident) string {
	if id == nil {
		return ""
	}
	return id.Name
}

// amount reads the second argument of acc. As in Gobra, `n/d` is a fraction
// whose operands are integer expressions, so a nested division truncates.
func (l *fieldLowerer) amount(src *fieldSource, call *ast.CallExpr, pos token.Pos, post bool) (*amount, error) {
	full := exactly(1, 1)
	if len(call.Args) == 1 {
		return &full, nil
	}
	arg := ast.Unparen(call.Args[1])
	if named(arg, "_") {
		return &amount{some: true}, nil
	}
	div, ok := arg.(*ast.BinaryExpr)
	if !ok || div.Op != token.QUO {
		return nil, l.fail(pos, "a permission amount must be _ or a constant numerator/denominator")
	}
	n, err := l.intConst(src, div.X, pos)
	if err != nil {
		return nil, err
	}
	d, err := l.intConst(src, div.Y, pos)
	if err != nil {
		return nil, err
	}
	if n == nil || d == nil {
		// Recorded as a type error, which rejects the file. Go on, so that
		// every error in it is found.
		return &full, nil
	}
	if d.Sign() == 0 {
		// An earlier requires could make this unreachable, and an ensures is
		// checked after the body. Neither order is modelled, so refuse them.
		if post || len(src.requires) != 0 {
			return nil, l.fail(pos, "division by zero is only supported in the first requires conjunct")
		}
		src.illFormed = pos
		return &full, nil
	}
	if n.Sign() <= 0 || d.Sign() < 0 || n.Cmp(d) > 0 {
		return nil, l.fail(pos, "permission amounts must be above zero and at most one")
	}
	out := &amount{}
	out.exact.SetFrac(n, d)
	return out, nil
}

// intConst evaluates a constant integer expression. It returns nil after
// recording a type error when an operand is Boolean.
func (l *fieldLowerer) intConst(src *fieldSource, e ast.Expr, pos token.Pos) (*big.Int, error) {
	unsupported := func() (*big.Int, error) {
		return nil, l.fail(pos, "permission amounts support only untyped integer constants, +, - and *")
	}
	switch x := ast.Unparen(e).(type) {
	case *ast.BasicLit:
		n, ok := new(big.Int).SetString(x.Value, 10)
		if !ok || x.Kind != token.INT || len(x.Value) > 9 || len(x.Value) > 1 && x.Value[0] == '0' {
			return unsupported()
		}
		return n, nil
	case *ast.Ident:
		if l.declares(src, x.Name) {
			return unsupported() // a variable, possibly hiding a constant
		}
		obj := l.pkg.Scope().Lookup(x.Name)
		if obj == nil {
			obj = types.Universe.Lookup(x.Name)
		}
		c, ok := obj.(*types.Const)
		if !ok {
			return unsupported()
		}
		switch c.Type() {
		case types.Typ[types.UntypedBool], types.Typ[types.Bool]:
			l.raw.typeError(pos, x.Name+" is not an integer")
			return nil, nil
		case types.Typ[types.UntypedInt]:
			if n, exact := constant.Int64Val(c.Val()); exact && n > -1e9 && n < 1e9 {
				return big.NewInt(n), nil
			}
		}
		return unsupported()
	case *ast.BinaryExpr:
		a, err := l.intConst(src, x.X, pos)
		if err != nil {
			return nil, err
		}
		b, err := l.intConst(src, x.Y, pos)
		if err != nil || a == nil || b == nil {
			return nil, err
		}
		switch x.Op {
		case token.ADD:
			return new(big.Int).Add(a, b), nil
		case token.SUB:
			return new(big.Int).Sub(a, b), nil
		case token.MUL:
			return new(big.Int).Mul(a, b), nil
		}
	}
	return unsupported()
}

// typeError records a site once; a contract is parsed again for each caller.
func (r *RawFieldContracts) typeError(pos token.Pos, msg string) {
	if !slices.ContainsFunc(r.TypeErrors, func(x ContractLine) bool { return x.Pos == pos }) {
		r.TypeErrors = append(r.TypeErrors, ContractLine{Pos: pos, Text: msg})
	}
}

// pure parses a contract predicate; framed tracks earlier acc in the same
// contract, framedReq tracks requires acc for old(...) reads.
func (l *fieldLowerer) pure(src *fieldSource, e ast.Expr, pos token.Pos, post bool, framed, framedReq map[[2]int]bool) (*fval, error) {
	return l.expr(src, e, &exprCtx{pos: pos, post: post, framed: framed, framedReq: framedReq})
}

type exprCtx struct {
	pos       token.Pos
	post      bool
	framed    map[[2]int]bool // nil in bodies: execution checks permissions dynamically
	framedReq map[[2]int]bool
}

func (l *fieldLowerer) at(c *exprCtx, e ast.Expr) token.Pos {
	if c != nil && c.pos.IsValid() {
		return c.pos
	}
	return e.Pos()
}

func (l *fieldLowerer) expr(src *fieldSource, e ast.Expr, c *exprCtx) (*fval, error) {
	switch x := ast.Unparen(e).(type) {
	case *ast.BasicLit:
		if x.Kind != token.INT {
			return nil, l.fail(l.at(c, x), "record expressions support integer literals only")
		}
		n, err := strconv.ParseInt(x.Value, 10, 64)
		if err != nil {
			return nil, l.fail(l.at(c, x), "integer literal outside int64 range")
		}
		return &fval{op: "const", bits: uint64(n)}, nil
	case *ast.Ident:
		switch x.Name {
		case "true", "false":
			return &fval{op: "bool", bits: map[string]uint64{"true": 1}[x.Name]}, nil
		case "nil":
			return &fval{op: "ptref", isNil: true}, nil
		}
		obj := l.info.Uses[x]
		if obj == nil {
			obj = l.info.Defs[x]
		}
		if obj == nil {
			// Contract and assertion predicates are parsed separately from
			// the checked file, so resolve names against the unique checked
			// variable of that name inside this function; ambiguity refuses.
			obj = l.resolveName(src, x.Name, c != nil)
		}
		if obj == nil {
			return nil, l.fail(l.at(c, x), "unresolved name in record expression: "+x.Name)
		}
		if isRecordPtr(l, obj) {
			return &fval{op: "ptref", obj: obj}, nil
		}
		if isIntVar(l, obj) {
			return &fval{op: "scalar", obj: obj}, nil
		}
		if isShared(l, obj) {
			return &fval{op: "recval", obj: obj}, nil
		}
		return nil, l.fail(l.at(c, x), "unsupported name in record expression: "+x.Name)
	case *ast.SelectorExpr:
		base, err := l.expr(src, x.X, c)
		if err != nil {
			return nil, err
		}
		if base.op != "ptref" && base.op != "recval" || base.isNil {
			return nil, l.fail(l.at(c, x), "field access needs a record pointer or shared variable")
		}
		fi, ok := l.fieldIdx[x.Sel.Name]
		if !ok {
			return nil, l.fail(l.at(c, x), "unknown record field "+x.Sel.Name)
		}
		if c != nil && c.framed != nil {
			pi := -1
			for i, obj := range src.ptrFormals {
				if obj == base.obj {
					pi = i
				}
			}
			if pi < 0 || !c.framed[[2]int{pi, fi}] {
				return nil, l.fail(l.at(c, x), "contract field read needs earlier acc for the same field in this contract")
			}
		}
		return &fval{op: "field", obj: base.obj, field: fi}, nil
	case *ast.CallExpr:
		if c != nil && c.post && named(x.Fun, "old") && len(x.Args) == 1 && !x.Ellipsis.IsValid() {
			// The entry state is framed by requires alone, whatever this
			// ensures gives back.
			entry := *c
			entry.framed = c.framedReq
			inner, err := l.expr(src, x.Args[0], &entry)
			if err != nil {
				return nil, err
			}
			if inner.op != "field" {
				return nil, l.fail(l.at(c, x), "old supports record field reads only")
			}
			pi := -1
			for i, obj := range src.ptrFormals {
				if obj == inner.obj {
					pi = i
				}
			}
			if pi < 0 || !c.framedReq[[2]int{pi, inner.field}] {
				return nil, l.fail(l.at(c, x), "old field read needs earlier requires acc for the same field")
			}
			return &fval{op: "oldfield", obj: inner.obj, field: inner.field}, nil
		}
		return nil, l.fail(l.at(c, x), "calls are unsupported inside record expressions")
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			v, err := l.expr(src, x.X, c)
			if err != nil {
				return nil, err
			}
			if v.kind() != "bool" {
				return nil, l.fail(l.at(c, x), "! needs a Boolean operand")
			}
			return &fval{op: "not", left: v}, nil
		}
		if x.Op == token.SUB {
			v, err := l.expr(src, x.X, c)
			if err != nil {
				return nil, err
			}
			if v.kind() != "int" {
				return nil, l.fail(l.at(c, x), "unary - needs an integer operand")
			}
			return &fval{op: "neg", left: v}, nil
		}
		if x.Op == token.AND {
			v, err := l.expr(src, x.X, c)
			if err != nil {
				return nil, err
			}
			if v.op != "recval" {
				return nil, l.fail(l.at(c, x), "address-of needs a shared variable here")
			}
			return &fval{op: "ptref", obj: v.obj}, nil
		}
		return nil, l.fail(l.at(c, x), "unsupported unary record expression")
	case *ast.BinaryExpr:
		left, err := l.expr(src, x.X, c)
		if err != nil {
			return nil, err
		}
		right, err := l.expr(src, x.Y, c)
		if err != nil {
			return nil, err
		}
		var op string
		switch x.Op {
		case token.ADD:
			op = "add"
		case token.SUB:
			op = "sub"
		case token.MUL:
			op = "mul"
		case token.EQL:
			op = "eq"
		case token.NEQ:
			op = "ne"
		case token.LSS:
			op = "lt"
		case token.LEQ:
			op = "le"
		case token.GTR:
			op = "gt"
		case token.GEQ:
			op = "ge"
		case token.LAND:
			op = "and"
		case token.LOR:
			op = "or"
		default:
			return nil, l.fail(l.at(c, x), "unsupported binary record expression")
		}
		// Assertions and contracts are not seen by Go's type checker.
		a, b, want := left.kind(), right.kind(), "int"
		switch op {
		case "and", "or":
			want = "bool"
		case "eq", "ne":
			want = a
		}
		if a != want || b != want || want == "struct" {
			return nil, l.fail(l.at(c, x), "operands do not suit "+x.Op.String())
		}
		return &fval{op: op, left: left, right: right}, nil
	}
	return nil, l.fail(l.at(c, e), "unsupported record expression")
}

func (v *fval) kind() string {
	switch v.op {
	case "const", "scalar", "field", "oldfield", "add", "sub", "mul", "neg":
		return "int"
	case "ptref":
		return "pointer"
	case "recval":
		return "struct"
	}
	return "bool"
}

// resolveName finds the variable a contract or assertion names. Those carry no
// type information. A contract sees only the receiver and the parameters. An
// assertion sees the function's variables, and a name with two is refused.
func (l *fieldLowerer) resolveName(src *fieldSource, name string, contract bool) types.Object {
	if contract {
		for _, id := range formals(src.fn) {
			if id.Name == name {
				return l.info.Defs[id]
			}
		}
		return nil
	}
	var found types.Object
	for _, o := range l.info.Defs {
		if o == nil || o.Name() != name || o.Pos() < src.fn.Pos() || o.Pos() > src.fn.End() || o.Pos() == src.fn.Name.Pos() {
			continue
		}
		if found != nil {
			return nil
		}
		found = o
	}
	return found
}

// declares reports whether anything in the function has this name.
func (l *fieldLowerer) declares(src *fieldSource, name string) bool {
	for _, o := range l.info.Defs {
		if o != nil && o.Name() == name && o.Pos() >= src.fn.Pos() && o.Pos() <= src.fn.End() {
			return true
		}
	}
	return false
}

func (l *fieldLowerer) block(src *fieldSource, b *ast.BlockStmt) ([]fieldStep, error) {
	var steps []fieldStep
	count := 0
	var walk func(blk *ast.BlockStmt, depth int) error
	walk = func(blk *ast.BlockStmt, depth int) error {
		if depth > 8 {
			return l.fail(blk.Pos(), "record block nesting limit")
		}
		for _, st := range blk.List {
			count++
			if count > 64 {
				return l.fail(st.Pos(), "record statement limit")
			}
			switch x := st.(type) {
			case *ast.BlockStmt:
				if err := walk(x, depth+1); err != nil {
					return err
				}
			case *ast.ReturnStmt:
				if len(x.Results) != 0 {
					return l.fail(x.Pos(), "record functions must not return values")
				}
				steps = append(steps, fieldStep{pos: x.Pos(), kind: "return"})
			case *ast.IfStmt:
				if x.Init != nil {
					return l.fail(x.Pos(), "record if initializers are unsupported")
				}
				cond, err := l.expr(src, x.Cond, nil)
				if err != nil {
					return err
				}
				// Steps are built with a sub-walk that appends to a fresh slice.
				saved := steps
				steps = nil
				if err := walk(x.Body, depth+1); err != nil {
					return err
				}
				then := steps
				steps = saved
				var other []fieldStep
				if x.Else != nil {
					eb, ok := x.Else.(*ast.BlockStmt)
					if !ok {
						return l.fail(x.Else.Pos(), "record else-if is unsupported; use explicit blocks")
					}
					steps = nil
					if err := walk(eb, depth+1); err != nil {
						return err
					}
					other, steps = steps, saved
				}
				steps = append(steps, fieldStep{pos: x.Pos(), kind: "branch", cond: cond, then: then, other: other})
			case *ast.AssignStmt:
				step, err := l.assign(src, x)
				if err != nil {
					return err
				}
				steps = append(steps, step)
			case *ast.EmptyStmt:
				step, found, err := l.assertStep(src, x.Pos())
				if err != nil {
					return err
				}
				if !found {
					return l.fail(x.Pos(), "record empty statement is not an assertion marker")
				}
				steps = append(steps, step)
			case *ast.ExprStmt:
				step, err := l.exprStmt(src, x)
				if err != nil {
					return err
				}
				steps = append(steps, step)
			default:
				return l.fail(st.Pos(), "unsupported record statement")
			}
		}
		return nil
	}
	if err := walk(b, 0); err != nil {
		return nil, err
	}
	return steps, nil
}

func (l *fieldLowerer) allocValues(src *fieldSource, lit *ast.CompositeLit) ([]*fval, error) {
	values := make([]*fval, len(l.fields))
	for i := range values {
		values[i] = &fval{op: "const"}
	}
	seen := make(map[int]bool)
	for i, elt := range lit.Elts {
		fi, expr := i, elt
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			key, ok := kv.Key.(*ast.Ident)
			if !ok {
				return nil, l.fail(elt.Pos(), "record literal keys must be field names")
			}
			var found bool
			fi, found = l.fieldIdx[key.Name]
			if !found {
				return nil, l.fail(elt.Pos(), "unknown record field in literal")
			}
			expr = kv.Value
		}
		if fi >= len(l.fields) || seen[fi] {
			return nil, l.fail(elt.Pos(), "record literal field out of range or repeated")
		}
		seen[fi] = true
		v, err := l.expr(src, expr, nil)
		if err != nil {
			return nil, err
		}
		values[fi] = v
	}
	return values, nil
}

func (l *fieldLowerer) assign(src *fieldSource, x *ast.AssignStmt) (fieldStep, error) {
	if step, found, err := l.assertStep(src, x.Pos()); found || err != nil {
		return step, err // a marker inserted by the front loader
	}
	compound := map[token.Token]string{token.ADD_ASSIGN: "add", token.SUB_ASSIGN: "sub"}[x.Tok]
	if len(x.Lhs) != 1 || len(x.Rhs) != 1 || (x.Tok != token.ASSIGN && x.Tok != token.DEFINE && compound == "") {
		return fieldStep{}, l.fail(x.Pos(), "record assignments must be single ordinary assignments")
	}
	// Fresh allocation: p := &Record{...}
	un, address := ast.Unparen(x.Rhs[0]).(*ast.UnaryExpr)
	if address = address && un.Op == token.AND; address {
		_, address = ast.Unparen(un.X).(*ast.CompositeLit)
	}
	if address {
		lit := ast.Unparen(un.X).(*ast.CompositeLit)
		id, ok := x.Lhs[0].(*ast.Ident)
		if !ok {
			return fieldStep{}, l.fail(x.Pos(), "allocation target must be a pointer variable")
		}
		obj := l.info.Defs[id]
		if obj == nil {
			obj = l.info.Uses[id]
		}
		if obj == nil || !isRecordPtr(l, obj) {
			return fieldStep{}, l.fail(x.Pos(), "allocation target must be a record pointer variable")
		}
		values, err := l.allocValues(src, lit)
		if err != nil {
			return fieldStep{}, err
		}
		return fieldStep{pos: x.Pos(), kind: "alloc", obj: obj, values: values}, nil
	}
	// Fresh shared variable: x@ := Record{...}
	if lit, ok := ast.Unparen(x.Rhs[0]).(*ast.CompositeLit); ok {
		id, ok := x.Lhs[0].(*ast.Ident)
		if !ok || x.Tok != token.DEFINE || !isShared(l, l.info.Defs[id]) {
			return fieldStep{}, l.fail(x.Pos(), "a record value can only initialize a new shared variable")
		}
		values, err := l.allocValues(src, lit)
		if err != nil {
			return fieldStep{}, err
		}
		l.raw.Shared[id.Pos()] = true
		return fieldStep{pos: x.Pos(), kind: "alloc", obj: l.info.Defs[id], values: values}, nil
	}
	switch lhs := x.Lhs[0].(type) {
	case *ast.SelectorExpr:
		base, err := l.expr(src, lhs.X, nil)
		if err != nil {
			return fieldStep{}, err
		}
		if base.op != "ptref" && base.op != "recval" || base.isNil {
			return fieldStep{}, l.fail(x.Pos(), "field store needs a record pointer or shared variable")
		}
		fi, ok := l.fieldIdx[lhs.Sel.Name]
		if !ok {
			return fieldStep{}, l.fail(x.Pos(), "unknown record field")
		}
		rhs, err := l.expr(src, x.Rhs[0], nil)
		if err != nil {
			return fieldStep{}, err
		}
		if x.Tok == token.DEFINE {
			return fieldStep{}, l.fail(x.Pos(), "field store cannot define a variable")
		}
		if rhs.kind() != "int" {
			return fieldStep{}, l.fail(x.Pos(), "field store needs an integer value")
		}
		// Compound assignment reads and then writes the same location.
		if compound != "" {
			rhs = &fval{op: compound, left: &fval{op: "field", obj: base.obj, field: fi}, right: rhs}
		}
		return fieldStep{pos: x.Pos(), kind: "fieldstore", obj: base.obj, field: fi, rhs: rhs}, nil
	case *ast.Ident:
		obj := l.info.Defs[lhs]
		if obj == nil {
			obj = l.info.Uses[lhs]
		}
		if obj == nil {
			return fieldStep{}, l.fail(x.Pos(), "assignment target is not type-checked")
		}
		rhs, err := l.expr(src, x.Rhs[0], nil)
		if err != nil {
			return fieldStep{}, err
		}
		if isRecordPtr(l, obj) {
			if rhs.op != "ptref" || compound != "" {
				return fieldStep{}, l.fail(x.Pos(), "record pointer assignment needs a pointer variable or nil")
			}
			return fieldStep{pos: x.Pos(), kind: "ptr", obj: obj, rhs: rhs}, nil
		}
		if isIntVar(l, obj) && rhs.kind() == "int" {
			if compound != "" {
				rhs = &fval{op: compound, left: &fval{op: "scalar", obj: obj}, right: rhs}
			}
			return fieldStep{pos: x.Pos(), kind: "scalarstore", obj: obj, rhs: rhs}, nil
		}
		return fieldStep{}, l.fail(x.Pos(), "unsupported record assignment target")
	}
	return fieldStep{}, l.fail(x.Pos(), "unsupported record assignment")
}

// assertStep lowers the assertion whose marker is at this position, if any.
func (l *fieldLowerer) assertStep(src *fieldSource, at token.Pos) (fieldStep, bool, error) {
	i := slices.IndexFunc(l.raw.Asserts[src.fn], func(line ContractLine) bool { return line.Pos == at })
	if i < 0 {
		return fieldStep{}, false, nil
	}
	line := l.raw.Asserts[src.fn][i]
	l.consumed[line.Pos] = true
	whole, err := parseHeapAssertion(strings.TrimSpace(strings.TrimPrefix(line.Text, "assert")))
	if err != nil {
		return fieldStep{}, false, l.fail(line.Pos, "invalid record assertion syntax")
	}
	// Viper takes top-level conjuncts in order, so the first false or
	// unreadable one is the failure that gets reported.
	parts := conjuncts(whole, nil)
	isAcc := func(e ast.Expr) bool {
		call, ok := e.(*ast.CallExpr)
		return ok && named(call.Fun, "acc")
	}
	step := fieldStep{pos: line.Pos, kind: "assert"}
	for _, e := range parts {
		c := fieldClause{pos: line.Pos, ptrFormal: -1}
		if isAcc(e) {
			call := e.(*ast.CallExpr)
			if len(call.Args) < 1 || len(call.Args) > 2 || call.Ellipsis.IsValid() {
				return fieldStep{}, false, l.fail(line.Pos, "expected acc(&variable.field) or acc(&variable.field, amount)")
			}
			name, fi, ok := l.fieldAddress(call.Args[0])
			obj := l.resolveName(src, name, false)
			if !ok || !isRecordPtr(l, obj) && !isShared(l, obj) {
				return fieldStep{}, false, l.fail(line.Pos, "expected acc(&variable.field) or acc(&variable.field, amount)")
			}
			c.base, c.field = &fval{op: "ptref", obj: obj}, fi
			// As in an ensures, a zero divisor is refused.
			if c.perm, err = l.amount(src, call, line.Pos, true); err != nil {
				return fieldStep{}, false, err
			}
		} else {
			if c.pure, err = l.expr(src, e, nil); err != nil {
				return fieldStep{}, false, err
			}
			if c.pure.kind() != "bool" {
				return fieldStep{}, false, l.fail(line.Pos, "an assertion needs a Boolean expression")
			}
		}
		step.assert = append(step.assert, c)
	}
	return step, true, nil
}

func conjuncts(e ast.Expr, out []ast.Expr) []ast.Expr {
	e = ast.Unparen(e)
	if b, ok := e.(*ast.BinaryExpr); ok && b.Op == token.LAND {
		return conjuncts(b.Y, conjuncts(b.X, out))
	}
	return append(out, e)
}

func (l *fieldLowerer) exprStmt(src *fieldSource, x *ast.ExprStmt) (fieldStep, error) {
	// Body assertion markers can also arrive as `0` expression statements
	// at the exact offset of the source assert keyword (raw scanner).
	if step, found, err := l.assertStep(src, x.Pos()); found || err != nil {
		return step, err
	}
	call, ok := ast.Unparen(x.X).(*ast.CallExpr)
	if !ok {
		return fieldStep{}, l.fail(x.Pos(), "record expression statements must be assertions or direct calls")
	}
	step, err := l.callStep(src, call, x.Pos())
	if err != nil {
		return fieldStep{}, err
	}
	return step, nil
}

func (l *fieldLowerer) callStep(src *fieldSource, call *ast.CallExpr, pos token.Pos) (fieldStep, error) {
	id, _ := call.Fun.(*ast.Ident)
	args := call.Args
	if sel, ok := call.Fun.(*ast.SelectorExpr); ok {
		// Only a receiver that is already a pointer: Go would otherwise take
		// an address that Gobra allows for shared variables alone.
		method := l.info.Selections[sel]
		if method != nil && method.Kind() == types.MethodVal && isPointerType(l.info.TypeOf(sel.X)) {
			id, args = sel.Sel, append([]ast.Expr{sel.X}, args...)
		}
	}
	if id == nil || call.Ellipsis.IsValid() {
		return fieldStep{}, l.fail(pos, "record calls require a local function, or a method and a pointer receiver")
	}
	obj := l.info.Uses[id]
	fnObj, ok := obj.(*types.Func)
	if !ok || fnObj.Pkg() != l.pkg {
		return fieldStep{}, l.fail(pos, "record calls require a local function")
	}
	var decl *ast.FuncDecl
	for _, d := range l.file.Decls {
		if fd, ok := d.(*ast.FuncDecl); ok && fd.Name.Pos() == fnObj.Pos() {
			decl = fd
		}
	}
	if decl == nil || decl == src.fn {
		return fieldStep{}, l.fail(pos, "record calls require a nonrecursive definition in the same file")
	}
	callee, err := l.parse(decl)
	if err != nil {
		return fieldStep{}, err
	}
	if callee.illFormed.IsValid() {
		return fieldStep{}, l.fail(pos, "call to a function with an ill-formed contract")
	}
	params := formals(decl)
	if len(args) != len(params) {
		return fieldStep{}, l.fail(pos, "record call arity does not match callee")
	}
	name := l.functionName(decl)
	fc := &fieldCall{callee: callee, name: name}
	for i, arg := range args {
		v, err := l.expr(src, arg, nil)
		if err != nil {
			return fieldStep{}, err
		}
		if isRecordPtr(l, l.info.Defs[params[i]]) {
			if v.op != "ptref" {
				return fieldStep{}, l.fail(pos, "record call pointer arguments must be pointer variables or nil")
			}
			fc.args = append(fc.args, fieldArg{isPtr: true, ptr: v})
		} else {
			if v.kind() != "int" {
				return fieldStep{}, l.fail(pos, "record call value arguments must be integers")
			}
			fc.args = append(fc.args, fieldArg{val: v})
		}
	}
	if !contains(src.deps, name) {
		src.deps = append(src.deps, name)
	}
	return fieldStep{pos: pos, kind: "call", call: fc}, nil
}

func isPointerType(t types.Type) bool {
	_, ok := t.(*types.Pointer)
	return ok
}

func contains(s []string, v string) bool {
	for _, x := range s {
		if x == v {
			return true
		}
	}
	return false
}

// --- execution ---

type fieldWorld struct {
	src       *fieldSource
	layout    Layout
	guard     *Expr
	ptrCell   map[types.Object]int
	held      map[fieldLoc]amount
	cur       map[fieldLoc]*Expr
	entry     map[fieldLoc]*Expr
	entryHeld map[fieldLoc]bool
	scalars   map[types.Object]*Expr
	left      map[fieldLoc]amount // not yet claimed by an ensures; set at exit
	site      string              // prefix naming the statement being evaluated
	part      int                 // conjunct being checked, to order obligations

	// What contracts name. The body works on copies of the parameters.
	formalCell    map[types.Object]int
	formalScalars map[types.Object]*Expr
	goals         *obligations
	nextFresh     int
	exited        bool
}

func mathVar(name string) *Expr {
	return &Expr{Op: "var", Width: 64, Signed: true, MathInt: true, Exact: true, Name: name}
}

func mathConst(n uint64) *Expr {
	return &Expr{Op: "const", Width: 64, Signed: true, MathInt: true, Exact: true, Bits: n}
}

func (l *fieldLowerer) lower(src *fieldSource) Function {
	f := Function{Name: l.functionName(src.fn), Position: l.fset.PositionFor(src.fn.Pos(), false), Pointers: src.ptrNames, Scalars: src.scalarName, Width: 64, Mathematical: true, Dependencies: src.deps, Fields: append([]string(nil), l.fields...)}
	f.Layouts = Layouts(len(src.ptrFormals))
	selector := &Expr{Op: "var", Width: 8, Name: "$heap-layout"}
	l.inputs = []*Expr{selector}
	entryVars := make(map[[2]int]*Expr) // (canonical cell, field) -> entry input
	for i := range src.ptrFormals {
		for fi, fname := range l.fields {
			name := fmt.Sprintf("$fieldperm-entry-%d-%s", i+1, fname)
			if fi == 0 {
				name = fmt.Sprintf("$heap-entry-%d", i+1)
			}
			v := mathVar(name)
			entryVars[[2]int{i, fi}] = v
			l.inputs = append(l.inputs, v)
		}
	}
	scalarVars := make(map[types.Object]*Expr)
	for i, obj := range src.scalars {
		v := mathVar(fmt.Sprintf("$heap-scalar-%d", i))
		scalarVars[obj] = v
		l.inputs = append(l.inputs, v)
	}
	if src.illFormed.IsValid() {
		// Nothing after the ill-formed amount has a meaning, so the function
		// has this one refuted obligation, stated for distinct pointers.
		f.Inputs = l.inputs
		f.Assumptions = []*Expr{boolTerm("eq", selector, &Expr{Op: "const", Width: 8, Bits: uint64(len(f.Layouts) - 1)})}
		f.Goals = []Goal{{Condition: truth(false), Reason: "contract is not well-formed: division by zero", Position: l.fset.PositionFor(src.illFormed, false)}}
		return f
	}
	goals := &obligations{slots: make(map[goalKey]int)}
	feasible := truth(false)
	maxCell := len(src.ptrFormals) + 1
	for li, layout := range f.Layouts {
		w := &fieldWorld{
			src: src, layout: layout, guard: boolTerm("eq", selector, &Expr{Op: "const", Width: 8, Bits: uint64(li)}),
			ptrCell: make(map[types.Object]int), held: make(map[fieldLoc]amount),
			cur: make(map[fieldLoc]*Expr), entry: make(map[fieldLoc]*Expr),
			entryHeld: make(map[fieldLoc]bool), scalars: make(map[types.Object]*Expr),
			goals: goals, nextFresh: maxCell,
		}
		for obj, v := range scalarVars {
			w.scalars[obj] = v
		}
		for i, obj := range src.ptrFormals {
			cell := layout.References[i]
			w.ptrCell[obj] = cell
			if cell == 0 {
				continue
			}
			for fi := range l.fields {
				loc := fieldLoc{cell, fi}
				w.entry[loc] = entryVars[[2]int{cell - 1, fi}]
				w.cur[loc] = w.entry[loc]
			}
		}
		w.formalCell, w.formalScalars = maps.Clone(w.ptrCell), maps.Clone(w.scalars)
		pre := w.run()
		feasible = or(feasible, pre)
	}
	f.Inputs = l.inputs
	f.Assumptions = []*Expr{feasible}
	f.Goals = goals.inOrder(f.Position.Offset)
	if len(f.Goals) == 0 {
		f.Goals = []Goal{{Condition: truth(true), Reason: "record postcondition", Position: f.Position}}
	}
	return f
}

// inOrder sorts obligations as the function meets them: its body, then its
// ensures, which stand before start. Aliasings can end early and so record
// their obligations in different orders.
func (o *obligations) inOrder(start int) []Goal {
	order := make([]int, len(o.goals))
	for i := range order {
		order[i] = i
	}
	key := func(i int) [3]int {
		at, contract := o.goals[i].Position.Offset, 0
		if at < start {
			contract = 1
		}
		return [3]int{contract, at, o.parts[i]}
	}
	slices.SortStableFunc(order, func(a, b int) int {
		x, y := key(a), key(b)
		return slices.Compare(x[:], y[:])
	})
	out := make([]Goal, len(order))
	for i, k := range order {
		out[i] = o.goals[k]
	}
	return out
}

func (w *fieldWorld) clone() *fieldWorld {
	out := *w
	out.ptrCell = make(map[types.Object]int, len(w.ptrCell))
	for k, v := range w.ptrCell {
		out.ptrCell[k] = v
	}
	out.held = maps.Clone(w.held)
	out.cur = make(map[fieldLoc]*Expr, len(w.cur))
	for k, v := range w.cur {
		out.cur[k] = v
	}
	out.scalars = make(map[types.Object]*Expr, len(w.scalars))
	for k, v := range w.scalars {
		out.scalars[k] = v
	}
	out.entry = make(map[fieldLoc]*Expr, len(w.entry))
	for k, v := range w.entry {
		out.entry[k] = v
	}
	out.entryHeld = make(map[fieldLoc]bool, len(w.entryHeld))
	for k, v := range w.entryHeld {
		out.entryHeld[k] = v
	}
	return &out
}

func (w *fieldWorld) run() *Expr {
	// Entry permissions from requires acc clauses; a layout assigning a
	// required field to nil, or demanding more than full permission for
	// one location through aliased formals, is infeasible.
	for _, q := range w.src.requires {
		if q.perm == nil {
			continue
		}
		cell := w.layout.References[q.ptrFormal]
		if cell == 0 {
			return truth(false)
		}
		loc := fieldLoc{cell, q.field}
		w.held[loc] = w.held[loc].plus(*q.perm)
		if !w.held[loc].possible() {
			return truth(false)
		}
	}
	for loc, r := range w.held {
		w.entryHeld[loc] = r.positive()
	}
	pre := w.guard
	for _, q := range w.src.requires {
		if q.perm == nil {
			pre = and(pre, w.eval(q.pure, truth(true), q.pos, false))
		}
	}
	w.guard = pre
	for _, end := range w.walk(w.src.steps) {
		end.left = maps.Clone(end.held)
		end.ptrCell, end.scalars = end.formalCell, end.formalScalars
		for _, q := range end.src.ensures {
			end.ensure(q)
		}
	}
	return pre
}

func (w *fieldWorld) walk(steps []fieldStep) []*fieldWorld {
	paths := []*fieldWorld{w}
	for _, st := range steps {
		var next []*fieldWorld
		for _, p := range paths {
			if p.exited {
				next = append(next, p)
				continue
			}
			if st.kind == "branch" {
				cond := p.eval(st.cond, truth(true), st.pos, true)
				yes := p.clone()
				yes.guard = and(p.guard, cond)
				no := p
				no.guard = and(p.guard, not(cond))
				next = append(next, yes.walk(st.then)...)
				next = append(next, no.walk(st.other)...)
				continue
			}
			p.execute(st)
			next = append(next, p)
		}
		paths = next
	}
	return paths
}

func (w *fieldWorld) execute(st fieldStep) {
	l := w.src.lowerer
	switch st.kind {
	case "return":
		w.exited = true
	case "alloc":
		for _, v := range st.values {
			_ = v // evaluated below in order
		}
		vals := make([]*Expr, len(st.values))
		for i, v := range st.values {
			vals[i] = w.eval(v, truth(true), st.pos, true)
		}
		cell := w.nextFresh
		w.nextFresh++
		w.ptrCell[st.obj] = cell
		for fi := range l.fields {
			loc := fieldLoc{cell, fi}
			w.held[loc] = exactly(1, 1)
			w.cur[loc] = vals[fi]
			w.entry[loc] = vals[fi]
			w.entryHeld[loc] = true
		}
	case "ptr":
		cell, ok := w.ptrOf(st.rhs)
		if !ok {
			w.check(st.pos, "record pointer assignment from unassigned pointer", truth(false))
			w.ptrCell[st.obj] = 0
			return
		}
		w.ptrCell[st.obj] = cell
	case "scalarstore":
		w.scalars[st.obj] = w.eval(st.rhs, truth(true), st.pos, true)
	case "fieldstore":
		w.site = "assignment: "
		defer func() { w.site = "" }()
		rhs := w.eval(st.rhs, truth(true), st.pos, true)
		cell, ok := w.ptrCell[st.obj]
		if !ok {
			w.check(st.pos, "record field write through unassigned pointer", truth(false))
			return
		}
		loc := fieldLoc{cell, st.field}
		w.check(st.pos, "record field write requires nonnull pointer", truth(cell != 0))
		w.check(st.pos, "record field write requires full permission", truth(cell == 0 || w.held[loc].covers(exactly(1, 1))))
		if cell != 0 {
			w.cur[loc] = rhs
		}
	case "assert":
		w.site = "assertion: "
		defer func() { w.site = "" }()
		// `&&` adds permissions up; an assertion gives none away.
		left := maps.Clone(w.held)
		for i, q := range st.assert {
			if len(st.assert) > 1 {
				w.part = i + 1
			}
			if q.perm == nil {
				w.check(st.pos, "assertion", w.eval(q.pure, truth(true), st.pos, true))
				continue
			}
			cell, ok := w.ptrOf(q.base)
			loc := fieldLoc{cell, q.field}
			covered := ok && cell != 0 && left[loc].covers(*q.perm)
			w.check(st.pos, "assertion: acc exceeds held permission", truth(covered))
			if covered {
				left[loc] = left[loc].minus(*q.perm)
			}
		}
		w.part = 0
	case "call":
		w.invoke(st)
	}
}

func (w *fieldWorld) ptrOf(v *fval) (int, bool) {
	if v.isNil {
		return 0, true
	}
	cell, ok := w.ptrCell[v.obj]
	return cell, ok
}

func (w *fieldWorld) check(pos token.Pos, reason string, condition *Expr) {
	key := goalKey{pos, token.Pos(w.part), reason}
	cond := not(and(w.guard, not(condition)))
	if i, ok := w.goals.slots[key]; ok {
		g := &w.goals.goals[i]
		g.Condition = and(g.Condition, cond)
		return
	}
	w.goals.slots[key] = len(w.goals.goals)
	w.goals.parts = append(w.goals.parts, w.part)
	w.goals.goals = append(w.goals.goals, Goal{Condition: cond, Reason: reason, Position: w.src.lowerer.fset.PositionFor(pos, false)})
}

func (w *fieldWorld) ensure(q fieldClause) {
	if q.perm == nil {
		w.check(q.pos, "record postcondition", w.eval(q.pure, truth(true), q.pos, true))
		return
	}
	cell, ok := w.ptrCell[w.src.ptrFormals[q.ptrFormal]]
	if !ok {
		w.check(q.pos, "record postcondition acc through unassigned pointer", truth(false))
		return
	}
	loc := fieldLoc{cell, q.field}
	w.check(q.pos, "record postcondition acc requires nonnull pointer", truth(cell != 0))
	covered := w.left[loc].covers(*q.perm)
	w.check(q.pos, "record postcondition acc exceeds owned permission", truth(cell == 0 || covered))
	if covered {
		w.left[loc] = w.left[loc].minus(*q.perm)
	}
}

func (w *fieldWorld) invoke(st fieldStep) {
	l := w.src.lowerer
	callee := st.call.callee
	// Map callee formals to caller cells and scalar values.
	ptrMap := make(map[types.Object]int)
	scalarMap := make(map[types.Object]*Expr)
	for i, name := range formals(callee.fn) {
		obj := l.info.Defs[name]
		a := st.call.args[i]
		if !a.isPtr {
			scalarMap[obj] = w.eval(a.val, truth(true), st.pos, true)
			continue
		}
		cell, ok := w.ptrOf(a.ptr)
		if !ok {
			w.check(st.pos, "record call argument is an unassigned pointer", truth(false))
			w.exited = true
			return
		}
		ptrMap[obj] = cell
	}

	// The callee's requires are taken conjunct by conjunct. A wildcard first
	// leaves too little of known size for a later fraction. The first failure
	// of a nil, aliasing or resource check ends this path: no postcondition,
	// returned permission or later goal is manufactured on its behalf.
	demand, kept := make(map[fieldLoc]amount), maps.Clone(w.held)
	var given []fieldLoc // first-demand order, so that names are stable
	inner := w.clone()
	inner.src, inner.ptrCell, inner.scalars, inner.held = callee, ptrMap, scalarMap, demand
	stop := func(reason string) {
		w.check(st.pos, reason, truth(false))
		w.exited = true
	}
	several := len(callee.requires) > 1
	for i, q := range callee.requires {
		if several {
			w.part, inner.part = i+1, i+1
		}
		if q.perm == nil {
			// Read in the transferred view; contracts frame their own reads.
			inner.guard = w.guard
			cond := inner.eval(q.pure, truth(true), st.pos, true)
			w.check(st.pos, "record call precondition", cond)
			w.guard = and(w.guard, cond)
			continue
		}
		cell, ok := ptrMap[callee.ptrFormals[q.ptrFormal]]
		loc := fieldLoc{cell, q.field}
		if !ok || cell == 0 {
			stop("record call requires nonnull cells and feasible aliased permissions")
			return
		}
		if !kept[loc].covers(*q.perm) {
			stop("record call requires sufficient permission")
			return
		}
		kept[loc] = kept[loc].minus(*q.perm)
		if _, seen := demand[loc]; !seen {
			given = append(given, loc)
		}
		demand[loc] = demand[loc].plus(*q.perm)
	}
	w.part = len(callee.requires) + 1
	// Returned permissions may not exceed what was transferred; this is
	// also established before the transfer is performed.
	returned, unreturned := make(map[fieldLoc]amount), maps.Clone(demand)
	for _, q := range callee.ensures {
		if q.perm == nil {
			continue
		}
		cell, ok := ptrMap[callee.ptrFormals[q.ptrFormal]]
		loc := fieldLoc{cell, q.field}
		if !ok || cell == 0 || !unreturned[loc].covers(*q.perm) {
			stop("record call returned permissions exceed the transferred permissions")
			return
		}
		unreturned[loc] = unreturned[loc].minus(*q.perm)
		returned[loc] = returned[loc].plus(*q.perm)
	}
	w.part = 0
	// Transfer out and back. The caller knows a value afterwards only if it
	// kept some permission throughout; returning permission does not help.
	preValues := make(map[fieldLoc]*Expr, len(w.cur))
	for k, v := range w.cur {
		preValues[k] = v
	}
	for _, loc := range given {
		w.held[loc] = kept[loc]
		if !kept[loc].positive() {
			l.havoc++
			hv := mathVar(fmt.Sprintf("$fieldperm-havoc-%d", l.havoc))
			l.inputs = append(l.inputs, hv)
			w.cur[loc] = hv
		}
	}
	for loc, r := range returned {
		w.held[loc] = w.held[loc].plus(r)
	}
	// Assume pure postconditions: old reads see call-time values, current
	// reads see the post-call (possibly havocked) values. The callee body
	// is proved independently and gated through Dependencies.
	post := w.clone()
	post.src = callee
	post.ptrCell = ptrMap
	post.scalars = scalarMap
	post.entry = preValues
	post.held = returned
	post.entryHeld = make(map[fieldLoc]bool)
	for loc, r := range demand {
		post.entryHeld[loc] = r.positive()
	}
	for _, q := range callee.ensures {
		if q.perm == nil && !l.withoutEnsures {
			cond := post.eval(q.pure, truth(true), st.pos, false)
			w.guard = and(w.guard, cond)
		}
	}
}

func (w *fieldWorld) eval(v *fval, path *Expr, pos token.Pos, check bool) *Expr {
	switch v.op {
	case "const":
		return mathConst(v.bits)
	case "bool":
		return truth(v.bits != 0)
	case "scalar":
		if e, ok := w.scalars[v.obj]; ok {
			return e
		}
		if check {
			w.check(pos, "record read of unassigned scalar variable", truth(false))
		}
		return mathConst(0)
	case "field", "oldfield":
		cell, ok := w.ptrCell[v.obj]
		if !ok {
			if check {
				w.check(pos, "record field read through unassigned pointer", truth(false))
			}
			return mathConst(0)
		}
		loc := fieldLoc{cell, v.field}
		if check {
			kind := "record field read"
			if v.op == "oldfield" {
				kind = "record old field read"
			}
			w.check(pos, w.site+kind+" requires nonnull pointer", not(and(path, truth(cell == 0))))
			positive := w.held[loc].positive()
			if v.op == "oldfield" {
				positive = w.entryHeld[loc]
			}
			w.check(pos, w.site+kind+" requires positive permission", not(and(path, truth(!positive))))
		}
		if v.op == "oldfield" {
			if e := w.entry[loc]; e != nil {
				return e
			}
			return mathConst(0)
		}
		if e := w.cur[loc]; e != nil {
			return e
		}
		return mathConst(0)
	case "ptref":
		// Only meaningful inside eq/ne, handled there; standalone is a bug
		// in an accepted expression shape.
		if check {
			w.check(pos, "record pointer used as a value", truth(false))
		}
		return truth(false)
	case "neg":
		return &Expr{Op: "sub", Width: 64, Signed: true, MathInt: true, Exact: true, Args: []*Expr{mathConst(0), w.eval(v.left, path, pos, check)}}
	case "not":
		return not(w.eval(v.left, path, pos, check))
	case "and":
		left := w.eval(v.left, path, pos, check)
		return and(left, w.eval(v.right, and(path, left), pos, check))
	case "or":
		left := w.eval(v.left, path, pos, check)
		return or(left, w.eval(v.right, and(path, not(left)), pos, check))
	case "eq", "ne":
		if v.left.op == "ptref" || v.right.op == "ptref" {
			lc, lok := w.ptrOf(v.left)
			rc, rok := w.ptrOf(v.right)
			if !lok || !rok {
				if check {
					w.check(pos, "record pointer comparison with unassigned pointer", truth(false))
				}
				return truth(false)
			}
			eq := truth(lc == rc)
			if v.op == "ne" {
				return not(eq)
			}
			return eq
		}
		eq := boolTerm("eq", w.eval(v.left, path, pos, check), w.eval(v.right, path, pos, check))
		if v.op == "ne" {
			return not(eq)
		}
		return eq
	case "add", "sub", "mul":
		return &Expr{Op: v.op, Width: 64, Signed: true, MathInt: true, Exact: true, Args: []*Expr{w.eval(v.left, path, pos, check), w.eval(v.right, path, pos, check)}}
	case "lt", "le", "gt", "ge":
		return boolTerm(v.op, w.eval(v.left, path, pos, check), w.eval(v.right, path, pos, check))
	}
	panic("heap: internal untyped record expression")
}
