package front

import (
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"slices"
	"strings"
)

// Packages of several files and imports for the shared path.
// docs/parity-lanes/flow/PACKAGES.md has the design. Every package has a checker of
// its own. What the checkers know of nodes, entities and declarations is in maps
// that all of them share, so the lowering works on a node of any package.

// flowTables is what all packages of one run have in common.
type flowTables struct {
	first *feCheck                 // its maps are those that every checker uses
	home  map[*ast.FuncDecl]string // the package clause of each function
}

// flowLinks is what the checker of one package knows about others. A checker
// without links is that of a file on its own, and nothing here changes it.
type flowLinks struct {
	tables  *flowTables
	files   []*token.File
	imports []*flowImport
	issues  []RawTypeDiagnostic // errors at the imports, known before the check
	// sealed forbids to look a name up by its text: with several packages it could
	// be found in the wrong one, and a proof could rest on that.
	sealed bool
	// imported is set for every package but the verified one.
	imported bool
}

// flowImport is one import line.
type flowImport struct {
	pos  token.Pos
	name string // the qualifier, or "."
	path string
	unit *flowUnit
}

// flowUnit is one package.
type flowUnit struct {
	dir     string // "" for the verified package
	clause  string
	files   []string
	file    *feFile // all files as one
	links   *flowLinks
	check   *feCheck
	broken  bool // it has type errors, which are reported at the import
	loading bool
}

type flowLoader struct {
	L      *pkgLoader // finds directories and counts bytes
	fset   *token.FileSet
	tables *flowTables
	common *feFile // its maps are those of every file
	units  map[string]*flowUnit
	// dropped are the functions whose bodies were taken away, see bodies.
	dropped map[*ast.FuncDecl]bool
	order   []*flowUnit // imported packages before those that import them
}

// flowLoad reads, checks and lowers a package and those that it imports. Errors of
// the package are a *RawTypeErrors or a *RawParseErrors. Any other error refuses it.
func flowLoad(sources []PackageSource, options PackageOptions) (p *Program, err error) {
	defer func() {
		if x := recover(); x != nil {
			stop, ok := x.(feStop)
			if !ok {
				panic(x)
			}
			p, err = nil, stop.err
		}
	}()
	l := &flowLoader{
		L: &pkgLoader{inc: slices.Clone(options.Include)}, fset: token.NewFileSet(),
		tables: &flowTables{home: map[*ast.FuncDecl]string{}}, units: map[string]*flowUnit{}, dropped: map[*ast.FuncDecl]bool{},
	}
	for _, s := range sources {
		dirs, err := InFileIncludes(s.Name, s.Src)
		if err != nil {
			return nil, err
		}
		if len(dirs) != 0 && len(options.Include) == 0 {
			return nil, fmt.Errorf("%s: native front: its include directories were not given to the loader", s.Name)
		}
	}
	main := &flowUnit{loading: true}
	if err := l.read(main, sources); err != nil {
		var broken *pkgBroken
		if errors.As(err, &broken) {
			return nil, broken.rejected()
		}
		return nil, err
	}
	// Gobra types every package it loads under the one Config of the run, with the
	// hyper options of the verified package (Info.check); so does the loader.
	for _, u := range l.order {
		if u != main {
			u.file.hyper = main.file.hyper
		}
	}
	if err := l.bodies(main); err != nil {
		return nil, err
	}
	for _, u := range l.order {
		if err := l.check(u, main); err != nil {
			return nil, err
		}
	}
	if len(main.check.issues) != 0 {
		return nil, &RawTypeErrors{issues: slices.Clone(main.check.issues)}
	}
	if err := l.distinctTypes(); err != nil {
		return nil, err
	}
	for _, u := range l.order {
		if u.broken { // the import of it is an error of whoever imports it
			return nil, fmt.Errorf("native front: package %s has type errors that nobody reported", u.clause)
		}
		if err := u.check.prepare(); err != nil {
			return nil, err
		}
	}
	for _, u := range l.order {
		u.links.sealed = len(l.order) > 1
	}
	return l.program(main)
}

// ---- reading

// read parses the files of u, joins them and loads what they import.
func (l *flowLoader) read(u *flowUnit, sources []PackageSource) error {
	u.links = &flowLinks{tables: l.tables, imported: u.dir != ""}
	src := slices.Clone(sources)
	slices.SortFunc(src, func(a, b PackageSource) int { return strings.Compare(a.Name, b.Name) })
	syntax := &RawParseErrors{} // of all files, as Gobra reports them
	for _, s := range src {
		if l.L.bytes += len(s.Src); l.L.bytes > maxPkgSources {
			return fmt.Errorf("native front: the package and its imports exceed %d bytes", maxPkgSources)
		}
		f, err := parseGobra(l.fset, s.Name, s.Src)
		var wrong *RawParseErrors
		if errors.As(err, &wrong) {
			syntax.issues = append(syntax.issues, wrong.issues...)
			continue
		}
		if err != nil {
			return err
		}
		if u.clause == "" {
			u.clause = f.file.Name.Name
		}
		if f.file.Name.Name != u.clause {
			return fmt.Errorf("%s: native front: file declares package %s, the other files declare %s", s.Name, f.file.Name.Name, u.clause)
		}
		u.files = append(u.files, s.Name)
		u.links.files = append(u.links.files, l.fset.File(f.file.Name.Pos()))
		// Only the verified package's options are read (Gobra.scala:274); an imported
		// file's are dropped by imports below, so they must not disagree here.
		if u.dir == "" && u.file != nil && f.hyper.Mode != "" && u.file.hyper.Mode != f.hyper.Mode {
			return fmt.Errorf("%s: native front: the files of a package ask for hyper modes %s and %s, which Gobra refuses (Config.scala:673)", f.at(f.file.Pos()), u.file.hyper.Mode, f.hyper.Mode)
		}
		if err := l.imports(u, f, len(src) > 1); err != nil {
			return err
		}
		l.join(u, f)
	}
	if len(syntax.issues) != 0 {
		return syntax
	}
	broken := &pkgBroken{}
	for _, imp := range u.links.imports {
		q, err := l.imported(imp.path)
		if err != nil {
			if err := broken.take(l.fset.PositionFor(imp.pos, false), imp.name, err); err != nil {
				return err
			}
			continue
		}
		if imp.unit = q; imp.name == "" {
			imp.name = q.clause
		}
	}
	if len(broken.parse)+len(broken.types) != 0 {
		return broken
	}
	l.order = append(l.order, u)
	u.loading = false
	return nil
}

// imports takes the import declarations out of f. The options of the verified files
// were read by flowLoad, and Gobra does not read those of an imported file
// (Gobra.scala:274): the hyper options of one are dropped here, and what stays
// is the mode that the verified package asks for, under which Gobra types it.
func (l *flowLoader) imports(u *flowUnit, f *feFile, several bool) error {
	f.options = false
	if u.dir != "" {
		f.hyper = HyperOptions{}
	}
	var rest []ast.Decl
	for _, d := range f.file.Decls {
		g, ok := d.(*ast.GenDecl)
		if !ok || g.Tok != token.IMPORT {
			rest = append(rest, d)
			continue
		}
		for _, s := range g.Specs {
			s := s.(*ast.ImportSpec)
			if s.Path == nil || !gobraImportPath(s.Path.Value) {
				return unsupported(f.at(g.Pos()), "this import path")
			}
			imp := &flowImport{pos: s.Pos(), path: strings.Trim(s.Path.Value, `"`)}
			if s.Name != nil {
				imp.name = s.Name.Name
			}
			switch {
			case imp.name == "." && several:
				return unsupported(f.at(s.Pos()), "an unqualified import in a package of several files")
			case imp.name != "." && imp.name != "" && !gobraIdentifier(imp.name):
				return unsupported(f.at(s.Pos()), "import qualifier %q", imp.name)
			}
			u.links.imports = append(u.links.imports, imp)
		}
	}
	f.file.Decls = rest
	return nil
}

// join adds f to the one file of u, with the maps that all files have in common.
func (l *flowLoader) join(u *flowUnit, f *feFile) {
	if l.common == nil {
		l.common = f
	} else {
		maps.Copy(l.common.specs, f.specs)
		maps.Copy(l.common.ghost, f.ghost)
		maps.Copy(l.common.shared, f.shared)
		maps.Copy(l.common.implicit, f.implicit)
		maps.Copy(l.common.with, f.with)
		maps.Copy(l.common.more, f.more)
		f.specs, f.ghost, f.shared = l.common.specs, l.common.ghost, l.common.shared
		f.implicit, f.with, f.more = l.common.implicit, l.common.with, l.common.more
	}
	if u.file == nil {
		u.file = f
		return
	}
	u.file.file.Decls = append(u.file.file.Decls, f.file.Decls...)
	u.file.hyper.Experimental = u.file.hyper.Experimental || f.hyper.Experimental
}

// imported returns the package of an import path, loading it once.
func (l *flowLoader) imported(path string) (*flowUnit, error) {
	dir, err := l.L.find(path)
	if err != nil {
		return nil, err
	}
	if u, ok := l.units[dir]; ok {
		if u.loading {
			return nil, &pkgBroken{} // a cycle
		}
		return u, nil
	}
	sources, clauses, err := ReadGobraDir(dir)
	if err != nil {
		return nil, fmt.Errorf("import %q: %v", path, err)
	}
	if slices.ContainsFunc(clauses, func(c string) bool { return c != clauses[0] }) {
		return nil, &pkgUnresolved{fmt.Sprintf("import %q: %s has files of different packages", path, dir)}
	}
	u := &flowUnit{dir: dir, loading: true}
	l.units[dir] = u
	if err := l.read(u, sources); err != nil {
		delete(l.units, dir)
		var syntax *RawParseErrors
		if errors.As(err, &syntax) { // a type error at the import, see SEMANTICS.md
			return nil, &pkgBroken{}
		}
		return nil, fmt.Errorf("import %q: %w", path, err)
	}
	return u, nil
}

// bodies drops the body of every imported function that cannot be called: one that
// is not pure and whose name occurs nowhere else in the program. Gobra does not
// read the bodies of imported functions, so what is in one that nobody calls must
// not matter. needed makes sure that no proof uses such a function.
func (l *flowLoader) bodies(main *flowUnit) error {
	own, named := map[*ast.Ident]bool{}, map[string]bool{}
	each := func(u *flowUnit, visit func(*ast.FuncDecl)) {
		for _, d := range u.file.file.Decls {
			if fn, ok := d.(*ast.FuncDecl); ok {
				visit(fn)
			}
		}
	}
	for _, u := range l.order {
		each(u, func(fn *ast.FuncDecl) { own[fn.Name] = true })
	}
	for _, u := range l.order {
		if unknown := u.file.feWalk(u.file.file, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && !own[id] {
				named[id.Name] = true
			}
			return true
		}); unknown != nil {
			return unsupported(u.file.at(unknown.Pos()), "a construct that is not known")
		}
	}
	for _, u := range l.order {
		each(u, func(fn *ast.FuncDecl) {
			l.tables.home[fn] = u.clause
			if s := u.file.specs[fn]; u != main && (s == nil || !s.pure) && !named[fn.Name.Name] && fn.Body != nil {
				fn.Body, l.dropped[fn] = nil, true
			}
		})
	}
	return nil
}

// ---- checking

// flowImportable names the members and the types of an imported package that a lane
// can deal with: a feMember.Op, "interface", or the operator of a type or literal
// such as "adt". What a lane keeps in feCheck.data is that of one package only.
var flowImportable = map[string]bool{}

func (l *flowLoader) check(u, main *flowUnit) error {
	if u != main {
		if err := u.importable(); err != nil {
			return err
		}
	}
	issue := func(imp *flowImport, format string, a ...any) {
		u.links.issues = append(u.links.issues, RawTypeDiagnostic{Position: u.file.at(imp.pos), Message: fmt.Sprintf(format, a...)})
	}
	for i, imp := range u.links.imports {
		if imp.unit.broken {
			issue(imp, "import %q: package %s has type errors", imp.path, imp.unit.clause)
		}
		for j, other := range u.links.imports {
			if i != j && imp.name != "." && other.name == imp.name && l.fset.File(other.pos) == l.fset.File(imp.pos) {
				issue(imp, "import %q is not unique in this file", imp.name)
				break
			}
		}
	}
	c, err := feCheckIn(u.file, u.links)
	if err != nil {
		return err
	}
	u.check = c
	if err := u.receivers(); err != nil {
		return err
	}
	for _, imp := range u.links.imports {
		if imp.name != "." && c.pkg[imp.name] != nil {
			return unsupported(u.file.at(imp.pos), "an import with the name %s of a member of the package", imp.name)
		}
	}
	if u != main && len(c.issues) != 0 && !slices.ContainsFunc(c.issues, u.outsideBodies) {
		// Gobra does not look into the body of an imported function.
		return fmt.Errorf("%s: native front: a type error in the body of an imported function: %s", c.issues[0].Position, c.issues[0].Message)
	}
	u.broken = len(c.issues) != 0
	return nil
}

// importable refuses what an imported package may not have.
func (u *flowUnit) importable() error {
	var err error
	bad := func(n ast.Node, what string) {
		if err == nil && !flowImportable[what] {
			err = unsupported(u.file.at(n.Pos()), "%s in an imported package", what)
		}
	}
	u.file.feWalk(u.file.file, func(n ast.Node) bool {
		switch x := n.(type) {
		case *feMember:
			bad(x, x.Op)
		case *ast.InterfaceType:
			bad(x, "interface")
		case *feForm:
			switch x.Op {
			case "adt", "domain", "func":
				bad(x, x.Op)
			}
		}
		return err == nil
	})
	return err
}

// receivers refuses a method of a type that another package declares.
func (u *flowUnit) receivers() error {
	c, own := u.check, map[*feDecl]bool{}
	for _, d := range u.file.file.Decls {
		if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.TYPE {
			for _, s := range g.Specs {
				if n := c.uses[s.(*ast.TypeSpec).Name]; n != nil && n.alias == nil && n.typ != nil && n.typ.Decl != nil {
					own[n.typ.Decl] = true
				}
			}
		}
	}
	for _, d := range u.file.file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv == nil {
			continue
		}
		t := c.typeOf(fn.Recv.List[0].Type)
		if !feBad(t) && feIsPointer(t) {
			t = t.Elem
		}
		if !feBad(t) && t.Decl != nil && !own[t.Decl] {
			return unsupported(u.file.at(fn.Pos()), "a method of a type of another package")
		}
	}
	return nil
}

// outsideBodies reports whether an error is not in the body of a function that is
// not pure.
func (u *flowUnit) outsideBodies(issue RawTypeDiagnostic) bool {
	for _, d := range u.file.file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Body == nil || u.file.specs[fn] != nil && u.file.specs[fn].pure {
			continue
		}
		from, to := u.file.at(fn.Body.Pos()), u.file.at(fn.Body.End())
		if from.Filename == issue.Position.Filename && from.Offset <= issue.Position.Offset && issue.Position.Offset < to.Offset {
			return false
		}
	}
	return true
}

// distinctTypes refuses two packages that declare types of one name: lanes name
// what they make for a type after it.
func (l *flowLoader) distinctTypes() error {
	of := map[string]*flowUnit{}
	for _, u := range l.order {
		for _, d := range u.file.file.Decls {
			g, ok := d.(*ast.GenDecl)
			if !ok || g.Tok != token.TYPE {
				continue
			}
			for _, s := range g.Specs {
				id := s.(*ast.TypeSpec).Name
				if had := of[id.Name]; had != nil && had != u {
					return unsupported(u.file.at(id.Pos()), "a type %s in two packages", id.Name)
				}
				of[id.Name] = u
			}
		}
	}
	return nil
}

// ---- what a checker asks

// linked gives c the maps that all checkers of the run use. What is kept by name, by
// function or by lane stays its own: pkg, env, data, locals, labels.
func (c *feCheck) linked(links *flowLinks) {
	if c.links = links; links == nil {
		return
	}
	c.issues = slices.Clone(links.issues)
	a := links.tables.first
	if a == nil {
		links.tables.first = c
		return
	}
	c.types, c.want, c.asType, c.within, c.valid = a.types, a.want, a.asType, a.within, a.valid
	c.uses, c.meaning, c.nils, c.promoted, c.covered = a.uses, a.meaning, a.nils, a.promoted, a.covered
	c.values, c.methods, c.inside = a.values, a.methods, a.inside
}

// mine reports whether a position is in the package of c. A position that is in no
// file counts as such.
func (c *feCheck) mine(p token.Pos) bool {
	if c.links == nil || !p.IsValid() {
		return true
	}
	f := c.f.fset.File(p)
	return f == nil || slices.Contains(c.links.files, f)
}

// home is the package clause of a declared function.
func (c *feCheck) home(fn *ast.FuncDecl) string {
	if c.links != nil {
		if clause, ok := c.links.tables.home[fn]; ok {
			return clause
		}
		if !c.mine(fn.Pos()) {
			panic(feStop{unsupported(c.f.at(fn.Pos()), "a function of an unknown package")})
		}
	}
	return c.f.file.Name.Name
}

// unsealed stops the run if names may not be looked up any more.
func (c *feCheck) unsealed(name string) {
	if c.links != nil && c.links.sealed {
		panic(feStop{fmt.Errorf("native front: %s is looked up by its text after its package was checked", name)})
	}
}

// unqualified is the member called name of a package that is imported with a dot,
// or nil. Two such imports make it ambiguous, also of one package.
func (c *feCheck) unqualified(name string) (found *feEntity) {
	if c.links == nil {
		return nil
	}
	for _, imp := range c.links.imports {
		if imp.name != "." {
			continue
		}
		if imp.unit.broken {
			c.refuse(imp.pos, "%s may be a name of an import with errors", name)
			continue
		}
		n := imp.unit.check.pkg[name]
		if n == nil {
			continue
		}
		if found != nil {
			return &feEntity{kind: "multiple", id: n.id, typ: feInvalid}
		}
		found = n
	}
	return found
}

// qualifier gives the imports that e names in the file where it stands. That a local
// or a member of the package may hide them is not looked at.
func (c *feCheck) qualifier(e ast.Expr) (out []*flowImport) {
	id, ok := feUnparen(e).(*ast.Ident)
	if !ok || c.links == nil {
		return nil
	}
	for _, imp := range c.links.imports {
		if imp.name == id.Name && c.f.fset.File(imp.pos) == c.f.fset.File(id.Pos()) {
			out = append(out, imp)
		}
	}
	return out
}

// isQualifier reports whether e was found to name an import.
func (c *feCheck) isQualifier(e ast.Expr) bool {
	id, ok := feUnparen(e).(*ast.Ident)
	return ok && c.uses[id] != nil && c.uses[id].kind == "import"
}

// plain is e without parentheses, and only the name in it if e is q.name.
func (c *feCheck) plain(e ast.Expr) ast.Expr {
	e = feUnparen(e)
	if x, ok := e.(*ast.SelectorExpr); ok && c.isQualifier(x.X) {
		return x.Sel
	}
	return e
}

// qualified resolves x if it is q.name for an import q. n is nil after an error,
// which was reported here or at the import.
func (c *feCheck) qualified(x *ast.SelectorExpr) (n *feEntity, own bool) {
	if c.isQualifier(x.X) {
		return c.uses[x.Sel], true
	}
	imports := c.qualifier(x.X)
	if len(imports) == 0 {
		return nil, false
	}
	id := feUnparen(x.X).(*ast.Ident)
	c.unsealed(id.Name)
	for e := c.env; e != nil; e = e.up {
		if e.names[id.Name] != nil {
			return nil, false
		}
	}
	c.uses[id] = &feEntity{kind: "import", id: id, typ: feInvalid}
	switch unit := imports[0].unit; {
	case len(imports) > 1:
		c.report(id.Pos(), "import %q is not unique in this file", id.Name)
	case unit.broken: // reported at the import
	default:
		if n = unit.check.pkg[x.Sel.Name]; n == nil {
			c.report(x.Sel.Pos(), "got unknown identifier %s in package %s", x.Sel.Name, unit.clause)
			return nil, true
		}
		c.uses[x.Sel] = n
	}
	return n, true
}

// qualifiedType is the type that x is if it is q.name for an import q.
func (c *feCheck) qualifiedType(x *ast.SelectorExpr) (t *feType, own bool) {
	n, own := c.qualified(x)
	switch {
	case !own:
		return nil, false
	case n == nil:
		return feInvalid, true
	case n.kind != "type":
		c.report(x.Pos(), "expected type, but got %s", x.Sel.Name)
		return feInvalid, true
	case n.typ == nil:
		return feInvalid, true
	}
	c.types[x.Sel] = n.typ
	return n.typ, true
}

// qualifiedValue is the type of x if it is q.name for an import q. The checks of the
// other package have typed every constant and signature.
func (c *feCheck) qualifiedValue(x *ast.SelectorExpr) (t *feType, own bool) {
	n, own := c.qualified(x)
	switch {
	case !own:
		return nil, false
	case n == nil:
		return feInvalid, true
	case n.kind == "const":
		t = n.typ
	case n.kind == "func":
		t = c.signature(n)
	default:
		c.refuse(x.Pos(), "a %s of another package as a value", n.kind)
		return feUnknown, true
	}
	if t == nil {
		t = feInvalid
	}
	c.types[x.Sel] = t
	if want, ok := c.want[x]; ok {
		c.want[x.Sel] = want
	}
	return t, true
}

// ---- the program

// program lowers the verified package whole, and of the others what it needs.
func (l *flowLoader) program(main *flowUnit) (*Program, error) {
	lane := &jumpLane{fset: l.fset, exact: l.fset, several: true, asserts: map[int]jumpClause{}, loops: map[int][]jumpClause{}, specs: map[int][]jumpClause{}}
	p := &Program{Package: main.clause, Files: main.files}
	names := map[string]bool{}
	if err := main.check.lowerInto(p, lane, names); err != nil {
		return nil, err
	}
	if err := l.needed(p, main, lane, names); err != nil {
		return nil, err
	}
	for _, u := range l.order {
		if u != main {
			p.Imports = append(p.Imports, PackageImport{Path: importPath(l.L, &pkgPackage{dir: u.dir}), Name: u.clause, Dir: u.dir, Files: u.files})
		}
	}
	main.members(p)
	return p, nil
}

// needed adds the functions of imported packages: whole if a function in p uses it or
// it is pure, and otherwise its contract only. Gobra checks the contracts and the
// pure functions of an imported package too, whether or not they are used, so all of
// them are needed for the verdict.
func (l *flowLoader) needed(p *Program, main *flowUnit, lane *jumpLane, names map[string]bool) error {
	type declared struct {
		unit *flowUnit
		fn   *ast.FuncDecl
	}
	all, order, todo := map[string]declared{}, []string{}, []string{}
	for _, u := range l.order {
		if u == main {
			continue
		}
		// Checks that belong to no function, such as those of an outline, are made for
		// the verified package only. They may not be missing without a word.
		for _, more := range feLowerings.functions {
			fs, err := more(u.check, u.check.runs(lane))
			if err != nil {
				return err
			}
			if len(fs) != 0 {
				return unsupported(fs[0].Position, "%s, a check of an imported package", fs[0].Name)
			}
		}
		for _, d := range u.file.file.Decls {
			fn, ok := d.(*ast.FuncDecl)
			if !ok {
				continue
			}
			name := u.check.functionName(fn)
			if names[name] {
				return unsupported(u.file.at(fn.Pos()), "two functions named %s", name)
			}
			names[name], all[name] = true, declared{u, fn}
			order = append(order, name)
			if u.file.specs[fn].pure {
				todo = append(todo, name)
			}
		}
	}
	for _, f := range p.Functions {
		todo = append(todo, f.Dependencies...)
	}
	whole := map[string]bool{}
	add := func(name string) {
		d := all[name]
		f, err := d.unit.lower(lane, d.fn, name, whole[name])
		if whole[name] && l.dropped[d.fn] { // it would pass for a function without a body
			err = unsupported(d.unit.file.at(d.fn.Pos()), "a function that is used without being named")
		}
		if err != nil {
			p.Outside = append(p.Outside, OutsideFunction{Name: name, Imported: true, Needed: true, Package: d.unit.clause,
				File: d.unit.file.at(d.fn.Pos()).Filename, Position: d.unit.file.at(d.fn.Pos()), Reason: err.Error()})
			return
		}
		f.Imported, f.Needed, f.ContractOnly = true, true, !whole[name]
		p.Functions = append(p.Functions, f)
		todo = append(todo, f.Dependencies...)
	}
	for len(todo) != 0 {
		name := todo[0]
		todo = todo[1:]
		if _, imported := all[name]; imported && !whole[name] {
			whole[name] = true
			add(name)
		}
	}
	for _, name := range order {
		if !whole[name] {
			add(name)
		}
	}
	// A function of which only the contract was checked must not pass for proved.
	for _, f := range p.Functions {
		for _, dep := range f.Dependencies {
			if _, imported := all[dep]; imported && !whole[dep] {
				return unsupported(f.Position, "%s relies on %s, whose body was not checked", f.Name, dep)
			}
		}
	}
	return nil
}

// lower lowers one imported function, or its contract only.
func (u *flowUnit) lower(lane *jumpLane, fn *ast.FuncDecl, name string, whole bool) (Function, error) {
	c := u.check
	if err := c.clauses(lane, fn); err != nil {
		return Function{}, err
	}
	return c.lowerDeclared(c.runs(lane), fn, name, whole)
}

// members lists what of the package was checked by its types alone, and says whether
// it has no function. Whatever needs a proof is in p.Functions or refused the file.
func (u *flowUnit) members(p *Program) {
	add := func(kind, name string, at token.Pos) {
		p.Members = append(p.Members, PackageMember{Kind: kind, Name: name, Position: u.file.at(at)})
	}
	for _, imp := range u.links.imports {
		add("import", imp.path, imp.pos)
	}
	functions := false
	for _, d := range u.file.file.Decls {
		switch d := d.(type) {
		case *ast.FuncDecl:
			functions = true
		case *ast.GenDecl:
			for _, s := range d.Specs {
				switch s := s.(type) {
				case *ast.TypeSpec:
					add("type", s.Name.Name, s.Pos())
				case *ast.ValueSpec:
					for _, id := range s.Names {
						add("const", id.Name, id.Pos())
					}
				}
			}
		}
	}
	p.NoFunction = !functions && len(p.Outside) == 0
}
