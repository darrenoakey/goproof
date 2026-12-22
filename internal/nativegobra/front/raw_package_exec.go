package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"math/big"
	"path/filepath"
	"slices"
	"strings"
)

// Lowering of the package lane reuses the executor of the jump lane: every
// function here is straight-line code of int and bool, one path. A constant is
// its value. A call is what Gobra checks at the call site and nothing more:
// each requires clause of the callee, with its parameters replaced by the
// argument values, is an obligation there; the result is a fresh value about
// which only the ensures clauses of the callee say anything. The callee joins
// Dependencies, so the verifier proves the caller only after it proved the
// callee: stricter than Gobra, which trusts the contract.

// PackageImport is a package that the verified package imported, as loaded.
type PackageImport struct {
	Path  string
	Name  string
	Dir   string
	Files []string
}

// lower lowers every function of p and of the packages it imported, so that
// the verifier finds each callee. Every function is named PACKAGE.NAME. A
// function with a statement outside the fragment, or with a name the package
// defines twice, is left out: the verifier then finds no callee for a call to
// it, and the loader reports nothing was decided for that call.
func (L *pkgLoader) lower(p *pkgPackage) (*Program, error) {
	seen := map[*pkgPackage]bool{}
	var order []*pkgPackage
	var walk func(q *pkgPackage)
	walk = func(q *pkgPackage) {
		if seen[q] {
			return
		}
		seen[q] = true
		for _, f := range q.files {
			for _, imp := range f.imports {
				walk(imp.pkg)
			}
		}
		order = append(order, q)
	}
	walk(p)
	slices.Reverse(order)
	out := &Program{Package: p.name, Files: []string{}, Functions: []Function{}, Imports: []PackageImport{}, Outside: []OutsideFunction{}}
	owner := map[string]*pkgPackage{} // of each function name, PACKAGE.NAME
	for _, q := range order {
		if q != p {
			out.Imports = append(out.Imports, PackageImport{Path: importPath(L, q), Name: q.name, Dir: q.dir, Files: fileNames(q)})
		} else {
			out.Files = fileNames(q)
		}
		for _, name := range slices.Sorted(maps.Keys(q.funcs)) {
			for _, fn := range q.funcs[name] {
				// The verifier knows a function by its name only: a second one of
				// that name would be proved in place of the first.
				if o := owner[fn.name]; o != nil && o != q {
					return nil, fmt.Errorf("native front: two packages named %s define %s", q.name, name)
				}
				owner[fn.name] = q
				if fn.outside != "" {
					// Never lowered, never proved; a caller of it is outside too.
					out.Outside = append(out.Outside, OutsideFunction{Name: fn.name, Imported: q != p, Package: q.name, File: fn.file.name, Position: q.fset.PositionFor(fn.outsideAt, false), Reason: fn.outside})
					continue
				}
				g, err := fn.lower()
				if err != nil {
					return nil, err
				}
				g.Imported = q != p
				out.Functions = append(out.Functions, g)
			}
		}
	}
	for _, q := range order {
		for _, name := range slices.Sorted(maps.Keys(q.consts)) {
			if c := q.consts[name]; !pkgKnown(c.kind) {
				return nil, unsupported(q.at(c.pos), "constant %s, whose value is not modelled", name)
			}
		}
	}
	p.members(out)
	if err := out.validateCallDAG(); err != nil {
		return nil, err
	}
	return out, nil
}

// importPath is the import path by which p was reached: its directory below
// the include directory that held it.
func importPath(L *pkgLoader, p *pkgPackage) string {
	for _, inc := range L.inc {
		if rel, err := filepath.Rel(inc, p.dir); err == nil && rel != ".." && !strings.HasPrefix(rel, "../") && !filepath.IsAbs(rel) {
			return filepath.ToSlash(rel)
		}
	}
	return filepath.ToSlash(p.dir)
}

func fileNames(p *pkgPackage) []string {
	out := make([]string, 0, len(p.files))
	for _, f := range p.files {
		out = append(out, f.name)
	}
	return out
}

// lower lowers one function with the executor of the jump lane.
func (q *pkgFunc) lower() (Function, error) {
	lane := q.file.lane
	lane.names = q
	r := &jumpRun{jumpLane: lane, quotient: map[string]sliceInt{}, meaning: map[string]sliceBool{}, pkg: q, deps: map[string]bool{}}
	q.run = r
	decl := *q.decl
	decl.Body = q.body
	g, err := r.lowerFunction(&decl, Function{Name: q.name, Position: lane.at(q.decl.Pos()), Mathematical: true})
	q.run, lane.names = nil, nil
	g.Dependencies = slices.Sorted(maps.Keys(r.deps))
	// No function here is pure, a call uses nothing of its callee but the contract,
	// and ends checks the measure at every call.
	g.PackageCalls, g.CycleRule = true, true
	return g, err
}

// ---- what the evaluator of the jump lane asks the package lane

// constantKind is the kind of the constant that e names in the file of q, and
// false when e names none.
func (q *pkgFunc) constantKind(e ast.Expr) (string, bool) {
	k, ok := q.constantOf(e)
	if !ok || !pkgKnown(k.kind) {
		return "", false
	}
	return k.kind, true
}

// callKind is the kind of the one result of a call, "" for a call without a
// result, and false for a call that is not to one function of one result.
func (q *pkgFunc) callKind(x *ast.CallExpr) (string, bool) {
	callee := q.calleeOf(x)
	if callee == nil || len(callee.results) > 1 {
		return "", false
	}
	if len(callee.results) == 0 {
		return "", true
	}
	return callee.kinds[callee.results[0]], true
}

// constant is the value of a constant, for the expression evaluators.
func (q *pkgFunc) constant(pos token.Pos, qualifier *ast.Ident, name string) (string, *big.Int, bool) {
	e := ast.Expr(&ast.Ident{NamePos: pos, Name: name})
	if qualifier != nil {
		e = &ast.SelectorExpr{X: qualifier, Sel: &ast.Ident{NamePos: pos, Name: name}}
	}
	if k, ok := q.constantOf(e); ok {
		return k.kind, k.num, k.b
	}
	return "", nil, false
}

// constantOf is the constant that e names in the file of q: through an import
// qualifier of the file, else in the package itself, else in the packages the
// file imports without a qualifier. The static checks have reported every name
// that is not defined exactly once.
func (q *pkgFunc) constantOf(e ast.Expr) (*pkgConst, bool) {
	var home *pkgPackage
	var name string
	switch x := e.(type) {
	case *ast.Ident:
		if q.kinds[x.Name] != "" {
			return nil, false
		}
		name = x.Name
		if len(q.home.own[name]) > 0 {
			home = q.home
		} else {
			home = q.dotted(name, func(p *pkgPackage) bool { return len(p.own[name]) > 0 })
		}
	case *ast.SelectorExpr:
		id, ok := x.X.(*ast.Ident)
		if !ok || q.kinds[id.Name] != "" || len(q.file.named[id.Name]) != 1 {
			return nil, false
		}
		home, name = q.file.named[id.Name][0].pkg, x.Sel.Name
	default:
		return nil, false
	}
	if home == nil || len(home.own[name]) != 1 || home.own[name][0].c == nil {
		return nil, false
	}
	return home.own[name][0].c, true
}

// dotted is the one package, among those the file of q imports without a
// qualifier, that holds something; nil when there are zero or several.
func (q *pkgFunc) dotted(name string, holds func(*pkgPackage) bool) *pkgPackage {
	var found *pkgPackage
	for _, imp := range q.file.dots {
		if holds(imp.pkg) {
			if found != nil && found != imp.pkg {
				return nil
			}
			found = imp.pkg
		}
	}
	return found
}

// calleeOf is the one function that a call names, or nil.
func (q *pkgFunc) calleeOf(x *ast.CallExpr) *pkgFunc {
	var home *pkgPackage
	var name string
	switch f := x.Fun.(type) {
	case *ast.Ident:
		if q.kinds[f.Name] != "" {
			return nil
		}
		name = f.Name
		if len(q.home.funcs[name]) > 0 {
			home = q.home
		} else {
			home = q.dotted(name, func(p *pkgPackage) bool { return len(p.funcs[name]) > 0 })
		}
	case *ast.SelectorExpr:
		id, ok := f.X.(*ast.Ident)
		if !ok || q.kinds[id.Name] != "" || len(q.file.named[id.Name]) != 1 {
			return nil
		}
		home, name = q.file.named[id.Name][0].pkg, f.Sel.Name
	default:
		return nil
	}
	if home == nil || len(home.funcs[name]) != 1 {
		return nil
	}
	return home.funcs[name][0]
}

// call lowers one call statement.
func (q *pkgFunc) call(x *ast.CallExpr, s jumpState, next func(jumpState, any)) {
	callee := q.calleeOf(x)
	if callee == nil {
		q.run.stop(q.run.fail(x.Pos(), "call to a name that is not one function"))
		return
	}
	(&pkgRun{run: q.run, caller: q, callee: callee}).lower(x, s, func(s jumpState, results []any) {
		for i, id := range q.targets[x] {
			s = s.with(id.Name, results[i])
		}
		var one any
		if len(results) == 1 {
			one = results[0]
		}
		next(s, one)
	})
}

// ---- one call

// pkgRun lowers one call with the executor of the enclosing function. It is a
// separate type so that the contract of the callee is evaluated with the names
// of the callee's package: a name in it is a parameter, the result, or a
// constant of that package.
type pkgRun struct {
	run    *jumpRun
	caller *pkgFunc
	callee *pkgFunc
	bound  map[string]any // the parameters and the result of the callee, by name
}

// lower applies the call at x to s: an obligation per requires clause of the
// callee, at the call, then results bound by what the callee ensures.
func (r *pkgRun) lower(x *ast.CallExpr, s jumpState, next func(jumpState, []any)) {
	c, run := r.callee, r.run
	if len(x.Args) != len(c.params) {
		run.stop(run.fail(x.Pos(), "call arity mismatch"))
		return
	}
	run.deps[c.name] = true
	r.bound = map[string]any{}
	for i, n := range c.params {
		r.bound[n] = run.value(x.Args[i], s)
	}
	var results []any
	for _, n := range c.results {
		v := run.terms.fresh(c.name + "." + n)
		if c.kinds[n] == "bool" {
			r.bound[n] = sliceRel("eq", v, sliceNum(1))
		} else {
			r.bound[n] = v
		}
		results = append(results, r.bound[n])
	}
	at := run.at(x.Pos())
	if goal, promised := r.ends(); promised {
		var ok bool
		if s, ok = run.check(s, goal, gobraReason+"function_termination_error", at); !ok {
			return
		}
	}
	for _, k := range c.spec {
		if k.kind == "requires" {
			var ok bool
			if s, ok = run.check(s, r.claused(k), "package call precondition", at); !ok {
				return
			}
		}
	}
	for _, k := range c.spec {
		if k.kind == "ensures" {
			s = s.knowing(r.claused(k))
		}
	}
	next(s, results)
}

// claused is e1 ==> .. ==> en of one clause of the callee's contract.
func (r *pkgRun) claused(k jumpClause) sliceBool {
	out := r.contract(k.parts[len(k.parts)-1])
	for _, e := range slices.Backward(k.parts[:len(k.parts)-1]) {
		out = sliceImplies(r.contract(e), out)
	}
	return out
}

// contract is the value of an expression of the callee's contract here.
func (r *pkgRun) contract(e ast.Expr) sliceBool {
	return r.substituted(e, r.callee.home)
}

// substituted evaluates e as a condition: a name is a parameter or the result
// of the callee, or a constant of home.
func (r *pkgRun) substituted(e ast.Expr, home *pkgPackage) sliceBool {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return r.substituted(x.X, home)
	case *ast.Ident:
		if v, ok := r.bound[x.Name]; ok {
			return v.(sliceBool)
		}
		if x.Name == "true" || x.Name == "false" {
			return sliceBool{op: x.Name}
		}
		if k := r.constantNamed(x.Name, home); k != nil && k.kind == "bool" {
			return map[bool]sliceBool{true: sliceTrue, false: sliceFalse}[k.b]
		}
	case *ast.SelectorExpr:
		if v, ok := r.importedBool(x); ok {
			return v
		}
	case *ast.UnaryExpr:
		return sliceNot(r.substituted(x.X, home))
	case *ast.BinaryExpr:
		switch x.Op {
		case token.LAND:
			return sliceAll(r.substituted(x.X, home), r.substituted(x.Y, home))
		case token.LOR:
			return sliceAny(r.substituted(x.X, home), r.substituted(x.Y, home))
		}
		if a, ok := r.subValue(x.X, home).(sliceBool); ok { // == or !=
			b := r.substituted(x.Y, home)
			same := sliceAny(sliceAll(a, b), sliceAll(sliceNot(a), sliceNot(b)))
			if x.Op == token.NEQ {
				return sliceNot(same)
			}
			return same
		}
		return sliceRel(binaryOps[x.Op], r.subInt(x.X, home), r.subInt(x.Y, home))
	}
	if r.run.err == nil {
		r.run.stop(r.run.fail(e.Pos(), "unsupported contract expression %T", e))
	}
	return sliceFalse
}

// subValue is an int or a bool, by what the expression is.
func (r *pkgRun) subValue(e ast.Expr, home *pkgPackage) any {
	if x, ok := e.(*ast.SelectorExpr); ok {
		if v, ok := r.importedBool(x); ok {
			return v
		}
	}
	if id, ok := e.(*ast.Ident); ok {
		if v, bound := r.bound[id.Name]; bound {
			return v
		}
		if k := r.constantNamed(id.Name, home); k != nil && k.kind == "bool" {
			return map[bool]sliceBool{true: sliceTrue, false: sliceFalse}[k.b]
		}
	}
	return r.subInt(e, home)
}

// importedBool is the value of a bool constant that e names through a
// qualifier of the file of the callee, when it names one.
func (r *pkgRun) importedBool(e *ast.SelectorExpr) (sliceBool, bool) {
	k := r.importedConst(e)
	if k == nil || k.kind != "bool" {
		return sliceFalse, false
	}
	return map[bool]sliceBool{true: sliceTrue, false: sliceFalse}[k.b], true
}

// importedConst is the constant that qualifier.name names in the file of the
// callee, when it names exactly one.
func (r *pkgRun) importedConst(e *ast.SelectorExpr) *pkgConst {
	id, ok := e.X.(*ast.Ident)
	if !ok {
		return nil
	}
	imps := r.callee.file.named[id.Name]
	if len(imps) != 1 {
		return nil
	}
	owners := imps[0].pkg.own[e.Sel.Name]
	if len(owners) != 1 || owners[0].c == nil {
		return nil
	}
	return owners[0].c
}

// constantNamed is the constant that name names in the file of the callee: one
// of its own package, else one of the packages that file imports without a
// qualifier. The static checks have reported every other case.
func (r *pkgRun) constantNamed(name string, home *pkgPackage) *pkgConst {
	if owners := home.own[name]; len(owners) > 0 {
		if len(owners) == 1 && owners[0].c != nil {
			return owners[0].c
		}
		return nil
	}
	var found *pkgConst
	for _, imp := range r.callee.file.dots {
		if owners := imp.pkg.own[name]; len(owners) > 0 {
			if found != nil {
				return nil // ambiguous
			}
			if len(owners) == 1 && owners[0].c != nil {
				found = owners[0].c
			} else {
				return nil
			}
		}
	}
	return found
}

func (r *pkgRun) subInt(e ast.Expr, home *pkgPackage) sliceInt {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return r.subInt(x.X, home)
	case *ast.BasicLit:
		if n, ok := initializerIntLiteral(x); ok {
			return sliceNum(n)
		}
	case *ast.Ident:
		if v, ok := r.bound[x.Name]; ok {
			return v.(sliceInt)
		}
		if k := r.constantNamed(x.Name, home); k != nil && k.kind == "int" {
			return sliceInt{c: new(big.Int).Set(k.num)}
		}
	case *ast.SelectorExpr:
		if k := r.importedConst(x); k != nil && k.kind == "int" {
			return sliceInt{c: new(big.Int).Set(k.num)}
		}
	case *ast.UnaryExpr:
		return sliceNum(0).minus(r.subInt(x.X, home))
	case *ast.BinaryExpr:
		a, b := r.subInt(x.X, home), r.subInt(x.Y, home)
		n, constant := b.known()
		small := constant && n > -1_000_000_000 && n < 1_000_000_000
		switch x.Op {
		case token.ADD:
			return a.plus(b, 1)
		case token.SUB:
			return a.minus(b)
		case token.MUL:
			if small {
				return sliceNum(0).plus(a, n)
			}
			if m, ok := a.known(); ok && m > -1_000_000_000 && m < 1_000_000_000 {
				return sliceNum(0).plus(b, m)
			}
		case token.QUO, token.REM:
			if small && n != 0 {
				q := r.run.divide(a, n)
				if x.Op == token.QUO {
					return q
				}
				return a.plus(q, -n)
			}
		}
	}
	if r.run.err == nil {
		r.run.stop(r.run.fail(e.Pos(), "only linear arithmetic and division by a nonzero constant are supported in a contract"))
	}
	return sliceNum(0)
}
