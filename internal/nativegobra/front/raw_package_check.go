package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"math/big"
	"slices"
)

// predeclared reports a name Go predeclares: a type, a constant, a builtin, or
// a Gobra builtin type. A call of one is a conversion or a builtin, which the
// package lane does not model; it is outside the fragment, not an undefined name.
func predeclared(name string) bool {
	switch name {
	case "bool", "int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64", "uintptr",
		"float32", "float64", "complex64", "complex128", "string", "byte", "rune", "any", "error",
		"true", "false", "iota", "nil",
		"append", "cap", "clear", "close", "complex", "copy", "delete", "imag", "len", "make", "max", "min", "new",
		"panic", "print", "println", "real", "recover", "unsafeAdd", "unsafeAlignof", "unsafePointer", "unsafeSizeof", "unsafeSlice", "unsafeSliceData", "unsafeString", "unsafeStringData",
		"seq", "set", "mset", "dict", "option", "gpointer", "elem", "domain":
		return true
	}
	return false
}

// pkgCheck resolves every name of one package as Gobra v26.09 does
// (NameResolution.scala, IdTyping.scala, PackageResolver.scala):
//
//   - locals first, then the package's own names and the file's import
//     qualifiers, then unqualified imports; an import counts only in its file;
//   - a name the package defines twice is an error at each definition and at
//     each use;
//   - a qualifier two imports of a file share is an error at both lines; so is
//     an unqualified import of one package twice;
//   - a name that two unqualified imports define is an error only where it is
//     used; an unqualified import never hides or clashes with a name of the
//     package itself.
//
// Every issue is collected; the loader returns them together, in source order.
type pkgCheck struct {
	p  *pkgPackage
	at token.Position // the clause being checked, if one is
}

// issue reports a type error at pos, or at c.at while a clause is checked: the
// expressions of a clause were parsed outside the file set of its file.
func (c *pkgCheck) issue(pos token.Pos, format string, a ...any) {
	at := c.at
	if !at.IsValid() {
		at = c.p.at(pos)
	}
	c.p.issues = append(c.p.issues, RawTypeDiagnostic{Position: at, Message: fmt.Sprintf(format, a...)})
}

func (c *pkgCheck) run() {
	for _, f := range c.p.files {
		c.imports(f)
	}
	c.duplicates()
	for _, name := range slices.Sorted(maps.Keys(c.p.consts)) {
		c.value(c.p.consts[name], nil)
	}
	// every signature before any body: a call may name a function checked later
	for _, fs := range c.p.funcs {
		for _, q := range fs {
			c.signature(q)
		}
	}
	for _, name := range slices.Sorted(maps.Keys(c.p.funcs)) {
		for _, q := range c.p.funcs[name] {
			c.function(q)
		}
	}
	// A form that is not modelled is looked for only if there is no type error:
	// every name and type was checked above, so the list of errors is complete.
	if len(c.p.issues) != 0 {
		return
	}
	for _, name := range slices.Sorted(maps.Keys(c.p.funcs)) {
		for _, q := range c.p.funcs[name] {
			if q.outside == "" {
				flowForms(q)
			}
		}
	}
	flowSettle(c.p)
}

// duplicates reports a package-level name that is defined more than once at
// every definition, as Gobra does.
func (c *pkgCheck) duplicates() {
	for _, name := range slices.Sorted(maps.Keys(c.p.own)) {
		for _, o := range c.p.own[name] {
			if len(c.p.own[name]) > 1 {
				c.p.issues = append(c.p.issues, RawTypeDiagnostic{Position: c.p.at(o.pos), Message: fmt.Sprintf("%s redeclared in this package", name)})
			}
		}
	}
}

// done says whether a constant was evaluated, successfully or not.
func (k *pkgConst) done() bool { return k.kind != "" }

// signature reads the parameters and results of q.
func (c *pkgCheck) signature(q *pkgFunc) {
	fn := q.decl
	q.kinds = map[string]string{}
	lane := q.file.lane
	if _, err := jumpFields(lane, fn.Type.Params, q.kinds); err != nil {
		q.refuse(fn.Pos(), "its parameters or results are not named int or bool values")
		return
	}
	if _, err := jumpFields(lane, fn.Type.Results, q.kinds); err != nil {
		q.refuse(fn.Pos(), "its parameters or results are not named int or bool values")
		return
	}
	q.params, q.results, q.signed = pkgFieldNames(fn.Type.Params), pkgFieldNames(fn.Type.Results), true
}

// imports reports a qualifier that two imports of f share, at both lines, as
// Gobra does. The qualifier of an import without one is the package clause of
// the imported package. Two unqualified imports of one package are not an
// error by themselves: a name they could provide is ambiguous where it is used.
func (c *pkgCheck) imports(f *pkgFile) {
	for _, name := range slices.Sorted(maps.Keys(f.named)) {
		if imps := f.named[name]; len(imps) > 1 {
			for _, imp := range imps {
				c.issue(imp.pos, "import %q is not unique in this file", name)
			}
		}
	}
}

// value evaluates a constant over literals and the constants of its package,
// in any declaration order. path holds the constants being evaluated. A constant
// that reaches a cycle is an error at its name, also if it is not on the cycle.
// After a reported error the kind is pkgCycle or pkgUnknown, and bad says that the
// value is not modelled: a use of it is outside the fragment.
func (c *pkgCheck) value(k *pkgConst, path []*pkgConst) {
	if k.done() || k.bad || len(c.p.own[k.name]) > 1 {
		return
	}
	cyclic := func(e *pkgConst) {
		if e.kind != pkgCycle {
			c.issue(e.pos, "constant %s is defined in terms of itself", e.name)
			e.kind = pkgCycle
		}
	}
	if slices.Contains(path, k) {
		for _, e := range path {
			cyclic(e)
		}
		return
	}
	v := c.eval(k.expr, k.file, append(slices.Clip(path), k))
	switch {
	case v.kind == "" && k.kind == "":
		k.bad = true
	case v.kind == pkgCycle:
		cyclic(k)
	case k.kind != "": // on a cycle that was just reported
	case v.kind == pkgUnknown:
		k.kind = pkgUnknown
	case k.typ != "" && k.typ != v.kind:
		k.kind = pkgUnknown
		c.issue(k.pos, "constant %s has type %s but its value is %s", k.name, k.typ, v.kind)
	default:
		k.kind, k.num, k.b = v.kind, v.num, v.b
	}
}

// pkgUnknown is the kind of a value, a constant or a variable whose error was
// reported, and pkgCycle that of a constant that reaches a cycle.
const (
	pkgUnknown = "?"
	pkgCycle   = "cycle"
)

// known reports whether a kind is one of a value.
func pkgKnown(kind string) bool { return kind == "int" || kind == "bool" }

type pkgValue struct {
	kind string // int or bool, "" when unsupported, else pkgUnknown or pkgCycle
	num  *big.Int
	b    bool
}

// eval is the value of a constant expression of file. Every name is a constant
// of the package, which must be defined once, or of a package that file
// imports by a qualifier.
func (c *pkgCheck) eval(e ast.Expr, file *pkgFile, path []*pkgConst) pkgValue {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return c.eval(x.X, file, path)
	case *ast.SelectorExpr:
		id, ok := x.X.(*ast.Ident)
		if !ok {
			return pkgValue{}
		}
		imps := file.named[id.Name]
		if len(imps) != 1 {
			return pkgValue{}
		}
		return c.importedConst(imps[0].pkg, x.Sel.Name)
	case *ast.BasicLit:
		if x.Kind == token.INT && rawConstantLiteral(x.Value) {
			if n, ok := new(big.Int).SetString(x.Value, 10); ok {
				return pkgValue{"int", n, false}
			}
		}
	case *ast.Ident:
		switch x.Name {
		case "true":
			return pkgValue{"bool", nil, true}
		case "false":
			return pkgValue{"bool", nil, false}
		}
		if owners := c.p.own[x.Name]; len(owners) > 0 {
			if len(owners) > 1 {
				c.issue(x.Pos(), "%s redeclared in this package", x.Name) // a use of a duplicate is an error too
				return pkgValue{kind: pkgUnknown}
			}
			if owners[0].c == nil {
				return pkgValue{}
			}
			k := owners[0].c
			c.value(k, path)
			return pkgValue{k.kind, k.num, k.b}
		}
		if !predeclared(x.Name) && !slices.ContainsFunc(file.dots, func(i *pkgImport) bool { return len(i.pkg.own[x.Name]) != 0 }) {
			if !file.unsure() {
				c.issue(x.Pos(), "undefined: %s", x.Name)
			}
			return pkgValue{kind: pkgUnknown}
		}
		// else: the one package the file imports without a qualifier that has it
		return c.imported(file, x.Name)
	case *ast.UnaryExpr:
		v := c.eval(x.X, file, path)
		if !pkgKnown(v.kind) {
			return v
		}
		switch {
		case x.Op == token.SUB && v.kind == "int":
			return pkgValue{"int", new(big.Int).Neg(v.num), false}
		case x.Op == token.NOT && v.kind == "bool":
			return pkgValue{"bool", nil, !v.b}
		}
	case *ast.BinaryExpr:
		a, b := c.eval(x.X, file, path), c.eval(x.Y, file, path)
		for _, kind := range []string{"", pkgCycle, pkgUnknown} {
			if a.kind == kind || b.kind == kind {
				return pkgValue{kind: kind}
			}
		}
		if a.kind != b.kind {
			return pkgValue{}
		}
		if a.kind == "bool" {
			switch x.Op {
			case token.LAND:
				return pkgValue{"bool", nil, a.b && b.b}
			case token.LOR:
				return pkgValue{"bool", nil, a.b || b.b}
			case token.EQL:
				return pkgValue{"bool", nil, a.b == b.b}
			case token.NEQ:
				return pkgValue{"bool", nil, a.b != b.b}
			}
			return pkgValue{}
		}
		if x.Op == token.QUO || x.Op == token.REM {
			if b.num.Sign() == 0 {
				return pkgValue{}
			}
			if x.Op == token.QUO {
				return pkgValue{"int", new(big.Int).Quo(a.num, b.num), false}
			}
			return pkgValue{"int", new(big.Int).Rem(a.num, b.num), false}
		}
		cmp := a.num.Cmp(b.num)
		switch x.Op {
		case token.ADD, token.SUB, token.MUL:
			r := new(big.Int)
			switch x.Op {
			case token.ADD:
				r.Add(a.num, b.num)
			case token.SUB:
				r.Sub(a.num, b.num)
			default:
				r.Mul(a.num, b.num)
			}
			return pkgValue{"int", r, false}
		case token.LSS:
			return pkgValue{"bool", nil, cmp < 0}
		case token.LEQ:
			return pkgValue{"bool", nil, cmp <= 0}
		case token.GTR:
			return pkgValue{"bool", nil, cmp > 0}
		case token.GEQ:
			return pkgValue{"bool", nil, cmp >= 0}
		case token.EQL:
			return pkgValue{"bool", nil, cmp == 0}
		case token.NEQ:
			return pkgValue{"bool", nil, cmp != 0}
		}
	}
	return pkgValue{}
}

// importedConst is the value of the constant name of home, when home defines
// it once and its value is known.
func (c *pkgCheck) importedConst(home *pkgPackage, name string) pkgValue {
	if len(home.issues) != 0 {
		return pkgValue{kind: pkgUnknown} // reported at the import
	}
	owners := home.own[name]
	if len(owners) != 1 || owners[0].c == nil {
		return pkgValue{}
	}
	k := owners[0].c
	c.value(k, nil)
	return pkgValue{k.kind, k.num, k.b}
}

// imported is the value of the constant name as the file sees it without a
// qualifier: the one package it imports without a qualifier that defines it.
func (c *pkgCheck) imported(file *pkgFile, name string) pkgValue {
	var found *pkgPackage
	for _, imp := range file.dots {
		if len(imp.pkg.own[name]) > 0 {
			if found != nil && found != imp.pkg {
				return pkgValue{}
			}
			found = imp.pkg
		}
	}
	if found == nil {
		return pkgValue{}
	}
	return c.importedConst(found, name)
}

// refuse records why q is outside the fragment: the first statement that is,
// at its site. Such a function is never lowered nor proved.
func (q *pkgFunc) refuse(pos token.Pos, what string) {
	if q.outside == "" {
		q.outside = what
		q.outsideAt = pos
	}
}

// function checks the clauses and the body of q, after its signature.
func (c *pkgCheck) function(q *pkgFunc) {
	fn := q.decl
	if q.outside != "" {
		return // its signature is not of the fragment: nothing more can be said of it
	}
	lane := q.file.lane
	entry := q.entryKinds()
	for _, k := range q.spec {
		scope := q.kinds
		if k.kind == "requires" {
			scope = entry
		}
		want := "bool"
		if k.kind == "decreases" {
			want = "int"
		}
		for _, e := range k.parts {
			c.at = k.pos // a name of a clause is reported at the clause
			got := c.expr(q, e, scope)
			c.at = token.Position{}
			if q.outside != "" {
				return
			}
			if got != "" && got != want && k.kind == "decreases" {
				q.refuse(fn.Pos(), "a termination measure that is not one int") // legal in Gobra
				return
			}
			if got != "" && got != want {
				c.p.issues = append(c.p.issues, RawTypeDiagnostic{Position: k.pos, Message: fmt.Sprintf("%s needs a %s expression", k.kind, want)})
			}
		}
	}
	// Names first: every use of an undefined, ambiguous or duplicated name is a
	// type error at its site, whatever else the function contains.
	before := len(c.p.issues)
	if c.p.dir != "" { // of an imported package, Gobra types the contracts only
		defer func() {
			if len(c.p.issues) != before {
				c.p.issues = c.p.issues[:before]
				q.refuse(fn.Pos(), "a type error in its body, which Gobra does not look at in an imported package")
			}
		}()
	}
	block := map[string]bool{} // parameters and results share the block of the body
	for n := range q.kinds {
		block[n] = true
	}
	c.body(q, fn.Body.List, map[string]string{}, block)
	if len(c.p.issues) != before {
		return // a type error: Gobra stops here too
	}
	if q.outside != "" {
		return
	}
	c.p.issues = append(c.p.issues, flowJumps(q)...)
}

func pkgFieldNames(l *ast.FieldList) []string {
	var out []string
	if l != nil {
		for _, f := range l.List {
			for _, n := range f.Names {
				out = append(out, n.Name)
			}
		}
	}
	return out
}

// body resolves the names in the statements of a function, through every
// nested block, if, switch, loop and label. Which statement forms are admissible
// is decided by flowForms; this only reports a name that is undefined, ambiguous
// or duplicated, or a value of the wrong kind, at its site.
//
// locals holds every local in scope, block the names of the innermost block
// only. Declaring a name of block again is an error in Go; declaring a name of
// an outer block is not, it hides that one. The executor gives a name one
// variable, so hiding is outside the fragment: undecided, not a type error.
func (c *pkgCheck) body(q *pkgFunc, list []ast.Stmt, locals map[string]string, block map[string]bool) {
	lane := q.file.lane
	with := func(locals map[string]string) map[string]string {
		s := maps.Clone(locals)
		for n, k := range q.kinds {
			s[n] = k
		}
		return s
	}
	scope := func() map[string]string { return with(locals) }
	declare := func(id *ast.Ident, kind string) {
		if !stableLocalName(id.Name) || locals[id.Name] != "" || q.kinds[id.Name] != "" {
			q.refuse(id.Pos(), fmt.Sprintf("a local %s that hides another name or has a reserved one", id.Name))
			return
		}
		locals[id.Name], block[id.Name] = kind, true
	}
	// values are the kinds of n values, or of the n results of one call. A value
	// whose error was reported has the kind pkgUnknown.
	values := func(at token.Pos, es []ast.Expr, n int) []string {
		if len(es) == 1 && n > 1 {
			if x, ok := ast.Unparen(es[0]).(*ast.CallExpr); ok {
				before := len(c.p.issues)
				callee := c.called(q, x, scope())
				switch {
				case callee == nil && len(c.p.issues) != before:
					return slices.Repeat([]string{pkgUnknown}, n)
				case callee != nil && len(callee.results) == n:
					var out []string
					for _, r := range callee.results {
						out = append(out, callee.kinds[r])
					}
					return out
				}
			}
		}
		if len(es) != n {
			q.refuse(at, "another number of values than variables")
			return nil
		}
		var out []string
		for _, e := range es {
			got := c.expr(q, e, scope())
			if q.outside != "" {
				return nil
			}
			if got == "" {
				got = pkgUnknown
			}
			out = append(out, got)
		}
		return out
	}
	for _, st := range list {
		switch x := st.(type) {
		case *ast.EmptyStmt:
		case *ast.DeclStmt:
			d, ok := x.Decl.(*ast.GenDecl)
			if !ok || d.Tok != token.VAR {
				q.refuse(st.Pos(), "a local declaration that is not of variables")
				return // what it declares is unknown, so later uses cannot be judged
			}
			for _, spec := range d.Specs {
				v := spec.(*ast.ValueSpec)
				kind := ""
				if v.Type != nil {
					if !identNamed(v.Type, "int") && !identNamed(v.Type, "bool") {
						q.refuse(v.Type.Pos(), "a variable that is not int or bool")
						return
					}
					kind = v.Type.(*ast.Ident).Name
				}
				got := slices.Repeat([]string{kind}, len(v.Names))
				if len(v.Values) != 0 {
					if got = values(v.Pos(), v.Values, len(v.Names)); got == nil {
						return
					}
				}
				for i, name := range v.Names {
					if kind != "" && got[i] != kind && got[i] != pkgUnknown {
						c.issue(v.Values[min(i, len(v.Values)-1)].Pos(), "cannot use a %s value as %s in the declaration of %s", got[i], kind, name.Name)
						got[i] = kind
					}
					if name.Name == "_" {
						continue
					}
					if block[name.Name] {
						c.issue(name.Pos(), "%s redeclared in this block", name.Name)
						continue
					}
					declare(name, got[i])
				}
			}
		case *ast.AssignStmt:
			if k, ok := lane.asserts[lane.at(st.Pos()).Offset]; ok {
				for _, e := range k.parts {
					c.at = k.pos // a name of a clause is reported at the clause
					got := c.expr(q, e, scope())
					c.at = token.Position{}
					if q.outside != "" {
						return
					}
					_ = got
				}
				continue
			}
			for _, e := range x.Lhs {
				if _, ok := e.(*ast.Ident); !ok {
					q.refuse(e.Pos(), "an assignment to something that is not a variable")
					return
				}
			}
			got := values(st.Pos(), x.Rhs, len(x.Lhs))
			if got == nil {
				return
			}
			if x.Tok == token.DEFINE {
				seen, fresh := map[string]bool{}, false
				for _, e := range x.Lhs {
					name := e.(*ast.Ident).Name
					if name == "_" {
						continue
					}
					if seen[name] {
						q.refuse(e.Pos(), "a name twice on the left side of :=")
						return
					}
					seen[name] = true
					fresh = fresh || !block[name]
				}
				if !fresh {
					// Gobra v26.09 assigns here instead (its StmtTyping has a TODO
					// for this check). Go rejects the file, so it is never proved.
					c.issue(st.Pos(), "no new variables on left side of :=")
					continue
				}
			}
			for i, e := range x.Lhs {
				id := e.(*ast.Ident)
				if id.Name == "_" {
					if x.Tok != token.ASSIGN && x.Tok != token.DEFINE {
						q.refuse(id.Pos(), "an operator on the blank name")
					}
					continue
				}
				if x.Tok == token.DEFINE && !block[id.Name] {
					if q.declared == nil {
						q.declared = map[*ast.Ident]bool{}
					}
					q.declared[id] = true
					declare(id, got[i])
					continue
				}
				switch kind := locals[id.Name] + q.kinds[id.Name]; {
				case kind == "":
					c.issue(id.Pos(), "undefined: %s", id.Name)
				case kind != got[i] && kind != pkgUnknown && got[i] != pkgUnknown:
					c.issue(x.Rhs[min(i, len(x.Rhs)-1)].Pos(), "cannot use a %s value as %s in assignment to %s", got[i], kind, id.Name)
				}
			}
		case *ast.IncDecStmt:
			if id, ok := x.X.(*ast.Ident); ok && locals[id.Name] == "" && q.kinds[id.Name] == "" {
				c.issue(id.Pos(), "undefined: %s", id.Name)
			}
		case *ast.ReturnStmt:
			if len(x.Results) == 0 {
				continue
			}
			got := values(st.Pos(), x.Results, len(q.results))
			if got == nil {
				return
			}
			for i, kind := range got {
				if want := q.kinds[q.results[i]]; kind != want && kind != pkgUnknown {
					c.issue(x.Results[min(i, len(x.Results)-1)].Pos(), "cannot use a %s value as %s in return", kind, want)
				}
			}
		case *ast.ExprStmt:
			if call, ok := x.X.(*ast.CallExpr); ok {
				c.called(q, call, scope())
			}
		case *ast.SwitchStmt:
			inner, own := maps.Clone(locals), map[string]bool{}
			if x.Init != nil {
				c.body(q, []ast.Stmt{x.Init}, inner, own)
			}
			kind := "bool"
			if x.Tag != nil && q.outside == "" {
				kind = c.expr(q, x.Tag, with(inner))
			}
			for _, cl := range x.Body.List {
				for _, e := range cl.(*ast.CaseClause).List {
					if q.outside != "" {
						return
					}
					if got := c.expr(q, e, with(inner)); got != "" && kind != "" && got != kind {
						q.refuse(e.Pos(), "a case of another kind than the value of its switch")
					}
				}
				if q.outside != "" {
					return
				}
				c.body(q, cl.(*ast.CaseClause).Body, maps.Clone(inner), map[string]bool{})
			}
		case *ast.IfStmt:
			inner := maps.Clone(locals)
			if x.Init != nil {
				c.body(q, []ast.Stmt{x.Init}, inner, map[string]bool{})
				if q.outside != "" {
					return // a name that was not declared would resolve wrongly
				}
			}
			if c.expr(q, x.Cond, with(inner)) == "" && q.outside != "" {
				return
			}
			c.body(q, x.Body.List, maps.Clone(inner), map[string]bool{})
			if x.Else != nil {
				c.body(q, []ast.Stmt{x.Else}, maps.Clone(inner), map[string]bool{})
			}
			if q.outside != "" {
				return
			}
		case *ast.ForStmt:
			inner := maps.Clone(locals)
			if x.Init != nil {
				c.body(q, []ast.Stmt{x.Init}, inner, map[string]bool{})
				if q.outside != "" {
					return
				}
			}
			if x.Cond != nil && c.expr(q, x.Cond, with(inner)) == "" && q.outside != "" {
				return
			}
			for _, k := range lane.loops[lane.at(x.Pos()).Offset] {
				c.at = k.pos
				for _, e := range k.parts {
					c.expr(q, e, with(inner))
				}
				c.at = token.Position{}
			}
			c.body(q, x.Body.List, maps.Clone(inner), map[string]bool{})
			if x.Post != nil {
				c.body(q, []ast.Stmt{x.Post}, maps.Clone(inner), map[string]bool{})
			}
			if q.outside != "" {
				return
			}
		case *ast.LabeledStmt:
			c.body(q, []ast.Stmt{x.Stmt}, locals, block)
		case *ast.BlockStmt:
			c.body(q, x.List, maps.Clone(locals), map[string]bool{})
		case *ast.BranchStmt:
		default:
			q.refuse(st.Pos(), fmt.Sprintf("a %T statement", st))
			return
		}
		if q.outside != "" {
			return
		}
	}
}

// expr returns the kind of an expression, int or bool, or "" when a name of it
// is not defined exactly once, in which case an issue was reported at its site.
func (c *pkgCheck) expr(q *pkgFunc, e ast.Expr, scope map[string]string) string {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return c.expr(q, x.X, scope)
	case *ast.BasicLit:
		if x.Kind == token.INT && rawConstantLiteral(x.Value) {
			if _, ok := new(big.Int).SetString(x.Value, 10); ok {
				return "int"
			}
		}
	case *ast.Ident:
		if k := scope[x.Name]; k == pkgUnknown {
			return "" // the error is where it was declared
		} else if k != "" {
			return k
		}
		if x.Name == "true" || x.Name == "false" {
			return "bool"
		}
		return c.name(q, x.Pos(), nil, x.Name)
	case *ast.SelectorExpr:
		if id, ok := x.X.(*ast.Ident); ok && scope[id.Name] == "" {
			return c.name(q, x.Sel.Pos(), id, x.Sel.Name)
		}
	case *ast.UnaryExpr:
		k := c.expr(q, x.X, scope)
		if k == "" || (x.Op == token.SUB && k == "int" || x.Op == token.NOT && k == "bool") {
			return k
		}
	case *ast.BinaryExpr:
		a, b := c.expr(q, x.X, scope), c.expr(q, x.Y, scope)
		if a == "" || b == "" {
			return ""
		}
		if a != b {
			c.issue(x.Pos(), "invalid operation: mismatched types %s and %s", a, b)
			return ""
		}
		switch x.Op {
		case token.LAND, token.LOR:
			if a == "bool" {
				return a
			}
		case token.EQL, token.NEQ:
			return "bool"
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			if a == "int" {
				return "bool"
			}
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM:
			if a == "int" {
				return a
			}
		}
	case *ast.CallExpr:
		callee := c.called(q, x, scope)
		if callee != nil && len(callee.results) != 1 {
			q.refuse(x.Pos(), "a call without exactly one result as a value")
			return ""
		}
		if callee == nil {
			return ""
		}
		return callee.kinds[callee.results[0]]
	}
	q.refuse(e.Pos(), fmt.Sprintf("a %T expression", e))
	return ""
}

// name resolves one package-level name of the file of q: through qualifier
// qualifier (an *ast.Ident naming an import of the file) when given, else the
// package's own names, then its unqualified imports. An issue is reported at
// pos for every way the name can fail.
func (c *pkgCheck) name(q *pkgFunc, pos token.Pos, qualifier *ast.Ident, name string) string {
	if qualifier != nil {
		imps := q.file.named[qualifier.Name]
		if len(imps) == 0 {
			c.issue(pos, "undefined: %s.%s", qualifier.Name, name)
			return ""
		}
		if len(imps) > 1 {
			// Both lines are errors already; so is each use, as in Gobra.
			c.issue(pos, "import %q is not unique in this file", qualifier.Name)
			return ""
		}
		return c.ownerKind(q, pos, imps[0].pkg, name, true)
	}
	if owners := c.p.own[name]; len(owners) > 0 {
		return c.ownerKind(q, pos, c.p, name, false)
	}
	// An unqualified import counts once per import line: the same package
	// imported twice without a qualifier makes each of its names ambiguous.
	var found *pkgPackage
	for _, imp := range q.file.dots {
		if len(imp.pkg.own[name]) > 0 {
			if found != nil {
				c.issue(pos, "%s is ambiguous: %s is imported more than once without a qualifier", name, found.name)
				return ""
			}
			found = imp.pkg
		}
	}
	if found == nil {
		if !q.file.unsure() {
			c.issue(pos, "undefined: %s", name)
		}
		return ""
	}
	return c.ownerKind(q, pos, found, name, true)
}

// ownerKind is the kind of a name in package home: int or bool for a constant,
// func for a function, "" after an issue.
func (c *pkgCheck) ownerKind(q *pkgFunc, pos token.Pos, home *pkgPackage, name string, imported bool) string {
	if imported && len(home.issues) != 0 {
		return "" // reported at the import
	}
	owners := home.own[name]
	if len(owners) == 0 {
		c.issue(pos, "undefined: %s in package %s", name, home.name)
		return ""
	}
	if len(owners) > 1 {
		if imported {
			return ""
		}
		c.issue(pos, "%s redeclared in this package", name)
		return ""
	}
	switch o := owners[0]; {
	case o.c != nil:
		c.value(o.c, nil)
		if !pkgKnown(o.c.kind) {
			if o.c.bad {
				q.refuse(pos, "it uses the constant "+name+", whose value the lane does not model")
			}
			return ""
		}
		return o.c.kind
	default:
		return "func"
	}
}

// called types a call and returns its callee, or nil if the call has an error
// that was reported or is outside the fragment.
func (c *pkgCheck) called(q *pkgFunc, x *ast.CallExpr, scope map[string]string) *pkgFunc {
	callee := c.callee(q, x, scope)
	if callee == nil {
		return nil
	}
	if !callee.signed {
		q.refuse(x.Pos(), "it calls "+callee.name+", which is outside the fragment")
		return nil
	}
	if len(x.Args) != len(callee.params) {
		if len(x.Args) == 1 {
			if _, ok := ast.Unparen(x.Args[0]).(*ast.CallExpr); ok {
				q.refuse(x.Pos(), "a call that may forward several results") // f(g()) is legal Go
				return nil
			}
		}
		c.issue(x.Pos(), "too %s arguments in call to %s", map[bool]string{true: "many", false: "few"}[len(x.Args) > len(callee.params)], callee.decl.Name.Name)
		return nil
	}
	for i, a := range x.Args {
		if got := c.expr(q, a, scope); got != "" && got != callee.kinds[callee.params[i]] {
			c.issue(a.Pos(), "cannot use a %s value as %s in argument to %s", got, callee.kinds[callee.params[i]], callee.decl.Name.Name)
		}
	}
	return callee
}

// callee resolves the function that a call names. It is nil after an issue at
// the call, or when the callee is a constant or has not been checked yet.
func (c *pkgCheck) callee(q *pkgFunc, x *ast.CallExpr, scope map[string]string) *pkgFunc {
	var home *pkgPackage
	var name string
	switch f := x.Fun.(type) {
	case *ast.Ident:
		if scope[f.Name] != "" {
			c.issue(f.Pos(), "cannot call non-function %s", f.Name)
			return nil
		}
		name = f.Name
		if owners := c.p.own[name]; len(owners) > 0 {
			home = c.p
		} else {
			var found []*pkgPackage
			for _, imp := range q.file.dots {
				if len(imp.pkg.funcs[name]) > 0 && !slices.Contains(found, imp.pkg) {
					found = append(found, imp.pkg)
				}
			}
			if len(found) > 1 {
				c.issue(f.Pos(), "%s is ambiguous: it is imported by more than one unqualified import", name)
				return nil
			}
			if len(found) == 0 && predeclared(name) {
				// A conversion (int8(x)) or a builtin (len(s)): outside the
				// fragment. It is not an undefined name.
				q.refuse(x.Pos(), fmt.Sprintf("a call of the predeclared %s, a conversion or builtin", name))
				return nil
			}
			if len(found) == 0 {
				if !q.file.unsure() {
					c.issue(f.Pos(), "undefined: %s", name)
				}
				return nil
			}
			home = found[0]
		}
	case *ast.SelectorExpr:
		id, ok := f.X.(*ast.Ident)
		if !ok || scope[id.Name] != "" {
			q.refuse(f.Pos(), fmt.Sprintf("a call through a %T", f.X))
			return nil
		}
		imps := q.file.named[id.Name]
		if len(imps) == 0 {
			c.issue(f.Sel.Pos(), "undefined: %s.%s", id.Name, f.Sel.Name)
			return nil
		}
		if len(imps) > 1 {
			// Both lines are errors already; so is each use, as in Gobra.
			c.issue(f.Sel.Pos(), "import %q is not unique in this file", id.Name)
			return nil
		}
		home, name = imps[0].pkg, f.Sel.Name
	default:
		q.refuse(f.Pos(), fmt.Sprintf("a call of a %T", f))
		return nil
	}
	if home != c.p && len(home.issues) != 0 {
		return nil // reported at the import
	}
	fns := home.funcs[name]
	if len(fns) == 1 {
		return fns[0]
	}
	if len(fns) == 0 && len(home.own[name]) == 0 && predeclared(name) {
		// A conversion (int8(x)) or a builtin (len(s)): outside the fragment.
		q.refuse(x.Pos(), fmt.Sprintf("a call of the predeclared %s, a conversion or builtin", name))
	} else if len(fns) == 0 && len(home.own[name]) == 0 {
		c.issue(x.Pos(), "undefined: %s in package %s", name, home.name)
	} else if len(fns) == 0 {
		c.issue(x.Pos(), "cannot call non-function %s", name)
	} else {
		c.issue(x.Pos(), "%s redeclared in package %s", name, home.name)
	}
	return nil
}
