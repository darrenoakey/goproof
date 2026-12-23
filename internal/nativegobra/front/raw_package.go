package front

import (
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"math/big"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// This lane verifies a package of several Gobra files together with the Gobra
// packages it imports: package constants, file-local imports, import
// qualifiers, unqualified imports and straight-line calls. docs/parity-packages
// states the rules and the one that is stricter than Gobra: a caller is proved
// only if every callee is proved. raw_package_check.go resolves the names and
// raw_package_exec.go lowers the functions.

// PackageOptions names the include directories and the integer mode.
type PackageOptions struct {
	RawOptions
	// Include directories are tried in order for each import path.
	Include []string
}

// PackageSource is one file of a package as the loader reads it.
type PackageSource struct {
	Name string // base name: a diagnostic label, never a path the loader opens
	Src  []byte
}

const (
	maxPkgFunctions = 256
	maxPkgFiles     = 64
	maxPkgSources   = 1 << 22 // every file of every package together
	maxRawFile      = 1 << 20 // the loader's limit for one snapshot
)

// ReadGobraDir lists the .gobra files of a directory in name order, with the
// package clause of each. A file that is not regular, too large, or whose
// package clause cannot be read, is an error naming it. Hidden files are not
// package files. A directory that does not exist is empty, as Gobra's resolver
// treats a missing include candidate.
func ReadGobraDir(dir string) ([]PackageSource, []string, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		if os.IsNotExist(err) {
			return nil, nil, nil
		}
		return nil, nil, err
	}
	var out []PackageSource
	var clauses []string
	for _, e := range entries {
		n := e.Name()
		if !strings.HasSuffix(n, ".gobra") || strings.HasPrefix(n, ".") {
			continue
		}
		info, err := e.Info()
		if err != nil {
			return nil, nil, err
		}
		if !info.Mode().IsRegular() {
			return nil, nil, fmt.Errorf("%s is not a regular file", filepath.Join(dir, n))
		}
		if info.Size() > maxRawFile {
			return nil, nil, fmt.Errorf("%s is larger than %d bytes", filepath.Join(dir, n), maxRawFile)
		}
		src, err := os.ReadFile(filepath.Join(dir, n))
		if err != nil {
			return nil, nil, err
		}
		clause, err := GobraPackageClause(n, src)
		if err != nil {
			return nil, nil, err
		}
		out = append(out, PackageSource{Name: n, Src: src})
		clauses = append(clauses, clause)
	}
	slices.SortFunc(out, func(a, b PackageSource) int { return strings.Compare(a.Name, b.Name) })
	return out, clauses, nil
}

// GobraPackageClause returns the name in the package clause of one Gobra file,
// after the limits that every raw lane applies.
func GobraPackageClause(name string, src []byte) (string, error) {
	if !fs.ValidPath(name) || strings.Contains(name, "/") || !strings.HasSuffix(name, ".gobra") || strings.HasPrefix(name, ".") {
		return "", fmt.Errorf("native front: invalid Gobra file name %q", name)
	}
	ts, err := lexGobra(name, src)
	if err != nil {
		return "", err
	}
	if len(ts) < 3 || ts[0].tok != token.PACKAGE || ts[1].tok != token.IDENT || !gobraIdentifier(ts[1].lit) {
		return "", unsupported(ts[0].pos, "the file does not start with a package clause")
	}
	return ts[1].lit, nil
}

// LoadGobraPackage lowers the package in sources, files of one directory with
// one package clause, and the Gobra packages it imports. An import path P is
// the first directory DIR/P below an include directory, in order, that holds at
// least one .gobra file; the .gobra files of that directory are the package.
// An import counts in its own file only. Nothing outside sources and the
// include directories is read.
//
// Type errors of the package are returned as *RawTypeErrors, one at the site
// of every definition and every use, as Gobra reports them. Anything else that
// stops the verification, including a type error in an imported package, is an
// ordinary error. An import that names no package is returned as *RawParseErrors
// where Gobra calls it a parser error. Every function the verifier knows is named PACKAGE.NAME.
func LoadGobraPackage(sources []PackageSource, options PackageOptions) (*Program, error) {
	if len(sources) == 0 {
		return nil, fmt.Errorf("native front: package has no file")
	}
	if len(sources) > maxPkgFiles {
		return nil, fmt.Errorf("native front: package has more than %d files", maxPkgFiles)
	}
	for _, d := range options.Include {
		if d == "" {
			return nil, fmt.Errorf("native front: empty include directory")
		}
	}
	L := &pkgLoader{inc: slices.Clone(options.Include), options: options, pkgs: map[string]*pkgPackage{}}
	main := &pkgPackage{loading: true}
	if err := L.read(main, sources); err != nil {
		return orShared(sources, options, nil, err)
	}
	if err := L.link(main); err != nil {
		var broken *pkgBroken
		if errors.As(err, &broken) {
			return nil, broken.rejected()
		}
		return orShared(sources, options, nil, err)
	}
	main.loading = false
	if len(main.issues) != 0 {
		// What was refused may have more errors, so the list is not complete.
		if at, what, ok := main.refused(); ok {
			return orShared(sources, options, nil, unsupported(main.at(at), "%s", what))
		}
		return nil, &RawTypeErrors{issues: slices.Clone(main.issues)}
	}
	if at, required := main.mainRequires(); required {
		return orShared(sources, options, nil, fmt.Errorf("%s: %w", main.at(at), ErrMainRequires))
	}
	p, err := L.lower(main)
	if err != nil || len(p.Outside) != 0 {
		return orShared(sources, options, p, err)
	}
	return p, nil
}

// sharedPackage reads a package with the one parser, checker and executor that
// all lanes contribute to (docs/parity-lanes/frontend/LOWERING.md). It returns
// refused itself for whatever it does not model. The front end lane sets it.
var sharedPackage func(sources []PackageSource, options PackageOptions, refused error) (*Program, error)

// withoutSharedPackage makes LoadGobraPackage answer with the package lane
// alone, without the shared path. Tests use it to tell which of the two
// decided a file; production never sets it.
var withoutSharedPackage bool

// LoadGobraPackageLane answers with the package lane alone: the verdict the
// shared path would give is not consulted. It is for tests and diagnosis.
func LoadGobraPackageLane(sources []PackageSource, options PackageOptions) (*Program, error) {
	withoutSharedPackage = true
	defer func() { withoutSharedPackage = false }()
	return LoadGobraPackage(sources, options)
}

// orShared is the answer of the shared path for a package that the package lane
// refused, wholly or in some functions, and p and err if that refuses it too.
func orShared(sources []PackageSource, options PackageOptions, p *Program, err error) (*Program, error) {
	if sharedPackage == nil || withoutSharedPackage {
		return p, err
	}
	refused := errors.New("refused")
	if q, other := sharedPackage(sources, options, refused); !errors.Is(other, refused) {
		return q, other
	}
	return p, err
}

type pkgLoader struct {
	inc     []string
	options PackageOptions
	pkgs    map[string]*pkgPackage // by directory
	bytes   int
}

// pkgImport is one import line of one file.
type pkgImport struct {
	pos  token.Pos // of the import specification
	name string    // explicit qualifier, the package clause, or "." for unqualified
	path string
	pkg  *pkgPackage
}

type pkgConst struct {
	file *pkgFile
	pos  token.Pos
	name string
	expr ast.Expr
	typ  string // int or bool, or "" when untyped
	kind string // int or bool, once evaluated, or what pkgCheck.value says
	bad  bool   // its value is not modelled
	num  *big.Int
	b    bool
}

type pkgFunc struct {
	file      *pkgFile
	decl      *ast.FuncDecl
	home      *pkgPackage
	name      string // the name the verifier knows it by: PACKAGE.NAME
	params    []string
	results   []string
	kinds     map[string]string // of parameters and results
	spec      []jumpClause
	outside   string // why the function is outside the fragment, when it is; set once
	outsideAt token.Pos
	run       *jumpRun // set while the function is lowered
	signed    bool     // its parameters and results were read
	// raw_flow_forms.go sets the rest: the variables that := declares, the body
	// that is run, the functions that it calls and where the results of a call go.
	declared map[*ast.Ident]bool
	body     *ast.BlockStmt
	calls    []*pkgFunc
	targets  map[*ast.CallExpr][]*ast.Ident
}

type pkgFile struct {
	name    string
	fset    *token.FileSet
	file    *ast.File
	lane    *jumpLane
	imports []*pkgImport
	named   map[string][]*pkgImport // by qualifier
	dots    []*pkgImport            // unqualified imports, in order
}

// pkgPackage is the files of one directory with one package clause.
type pkgPackage struct {
	name    string
	dir     string // "" for the package that is verified
	fset    *token.FileSet
	files   []*pkgFile
	own     map[string][]pkgOwner
	consts  map[string]*pkgConst
	funcs   map[string][]*pkgFunc
	issues  []RawTypeDiagnostic
	loading bool
}

// pkgOwner is where a package-level name is defined.
type pkgOwner struct {
	file *pkgFile
	pos  token.Pos
	c    *pkgConst
	f    *pkgFunc
}

// at is the position of pos. Each file has its own file set; a position that
// belongs to no file of p, or the zero position, is the zero position.
// at is the position of pos. All files of a package share one file set, so a
// position names its file.
func (p *pkgPackage) at(pos token.Pos) token.Position { return p.fset.PositionFor(pos, false) }

// read parses the files of p, in name order. Every file must have one package clause.
func (L *pkgLoader) read(p *pkgPackage, sources []PackageSource) error {
	src := slices.Clone(sources)
	slices.SortFunc(src, func(a, b PackageSource) int { return strings.Compare(a.Name, b.Name) })
	for _, s := range src {
		L.bytes += len(s.Src)
		if L.bytes > maxPkgSources {
			return fmt.Errorf("native front: the package and its imports exceed %d bytes", maxPkgSources)
		}
		f, err := L.parse(p, s.Name, s.Src)
		if err != nil {
			return err
		}
		if p.name == "" {
			p.name = f.file.Name.Name
		}
		if f.file.Name.Name != p.name {
			return fmt.Errorf("%s: native front: file declares package %s, the other files declare %s", s.Name, f.file.Name.Name, p.name)
		}
		p.files = append(p.files, f)
	}
	return nil
}

// parse applies the limits of the raw lanes and the scan of the jump lane to
// one file, parses the result and reads its imports. The tokens are those of
// the jump lane, and those of an import line, a constant declaration and a
// selector; every other token is refused by name.
func (L *pkgLoader) parse(p *pkgPackage, name string, src []byte) (*pkgFile, error) {
	ts, err := lexGobra(name, src)
	if err != nil {
		return nil, err
	}
	for _, t := range ts {
		switch t.tok {
		case token.IMPORT, token.CONST, token.PERIOD, token.STRING, token.EOF, token.SWITCH, token.CASE, token.DEFAULT,
			token.MUL_ASSIGN, token.QUO_ASSIGN, token.REM_ASSIGN:
			continue
		}
		if t.tok == token.IDENT && strings.HasPrefix(t.lit, flowPrefix) {
			return nil, unsupported(t.pos, "name %s is reserved", t.lit)
		}
		if !jumpTokens[t.tok] || t.tok == token.IDENT && !jumpClauses[t.lit] && t.lit != "true" && t.lit != "false" && t.lit != "_" && !gobraIdentifier(t.lit) {
			return nil, unsupported(t.pos, "token %s is outside the package fragment", t.tok)
		}
	}
	if p.fset == nil {
		p.fset = token.NewFileSet()
	}
	lane := &jumpLane{fset: p.fset, asserts: map[int]jumpClause{}, loops: map[int][]jumpClause{}, specs: map[int][]jumpClause{}, exact: p.fset}
	body, err := lane.scan(src, ts)
	if err != nil {
		return nil, err
	}
	file, err := parser.ParseFile(lane.fset, name, body, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	f := &pkgFile{name: name, fset: lane.fset, file: file, lane: lane, named: map[string][]*pkgImport{}}
	for _, d := range file.Decls {
		g, ok := d.(*ast.GenDecl)
		if !ok {
			continue
		}
		if g.Tok == token.CONST {
			continue
		}
		if g.Tok != token.IMPORT {
			return nil, unsupported(f.lane.at(g.Pos()), "%s is outside the package fragment", g.Tok)
		}
		for _, s := range g.Specs {
			i := s.(*ast.ImportSpec)
			if i.Path == nil || !gobraImportPath(i.Path.Value) {
				return nil, unsupported(f.lane.at(g.Pos()), "import path %s is outside the package fragment", i.Path.Value)
			}
			q := ""
			if i.Name != nil {
				q = i.Name.Name
				if q != "." && !gobraIdentifier(q) {
					return nil, unsupported(f.lane.at(i.Name.Pos()), "import qualifier %q", q)
				}
			}
			f.imports = append(f.imports, &pkgImport{pos: i.Pos(), name: q, path: strings.Trim(i.Path.Value, `"`)})
		}
	}
	return f, nil
}

// link resolves every import of p and of every package it reaches, then
// collects the names of p and resolves every use of them.
func (L *pkgLoader) link(p *pkgPackage) error {
	if err := L.resolve(p); err != nil {
		return err
	}
	p.own, p.consts, p.funcs = map[string][]pkgOwner{}, map[string]*pkgConst{}, map[string][]*pkgFunc{}
	for _, f := range p.files {
		for _, d := range f.file.Decls {
			switch x := d.(type) {
			case *ast.GenDecl:
				if x.Tok != token.CONST {
					continue // the imports were read above
				}
				for _, s := range x.Specs {
					v := s.(*ast.ValueSpec)
					if len(v.Values) != 1 || len(v.Names) != 1 { // without a value, it repeats the one above
						return unsupported(f.lane.at(v.Pos()), "a constant declaration without exactly one name and one value")
					}
					for _, n := range v.Names {
						if !gobraIdentifier(n.Name) {
							return unsupported(f.lane.at(n.Pos()), "constant name %q", n.Name)
						}
						c := &pkgConst{file: f, pos: n.Pos(), name: n.Name, expr: v.Values[0]}
						if v.Type != nil {
							id, ok := v.Type.(*ast.Ident)
							if !ok || id.Name != "int" && id.Name != "bool" {
								return unsupported(f.lane.at(v.Type.Pos()), "a constant is int or bool")
							}
							c.typ = id.Name
						}
						p.own[n.Name] = append(p.own[n.Name], pkgOwner{file: f, pos: n.Pos(), c: c})
						p.consts[n.Name] = c
					}
				}
			case *ast.FuncDecl:
				fn := x
				if fn.Recv != nil || fn.Body == nil || fn.Type.TypeParams != nil || !gobraIdentifier(fn.Name.Name) {
					return unsupported(f.lane.at(fn.Pos()), "the package fragment has ordinary functions with a body")
				}
				q := &pkgFunc{file: f, decl: fn, home: p, name: p.name + "." + fn.Name.Name, spec: f.lane.specs[f.lane.at(fn.Pos()).Offset]}
				p.own[fn.Name.Name] = append(p.own[fn.Name.Name], pkgOwner{file: f, pos: fn.Name.Pos(), f: q})
				p.funcs[fn.Name.Name] = append(p.funcs[fn.Name.Name], q)
			}
		}
	}
	if len(p.funcs) > maxPkgFunctions {
		return fmt.Errorf("native front: package %s has more than %d functions", p.name, maxPkgFunctions)
	}
	(&pkgCheck{p: p}).run()
	for _, f := range p.files { // before any error is reported: Gobra has one here too
		if err := f.lane.inRange(f.file, func(e ast.Expr) *big.Int { return f.constantNamed(p, e) }); err != nil {
			return err
		}
	}
	slices.SortStableFunc(p.issues, func(a, b RawTypeDiagnostic) int { return a.Position.Offset - b.Position.Offset })
	return nil
}

// find is the directory of an import path: the first DIR/PATH below an include
// directory, in order, that exists, as in Gobra. Gobra also reads .go files, which we
// do not, so a directory with one is refused.
func (L *pkgLoader) find(ipath string) (dir string, err error) {
	for _, inc := range L.inc {
		d := filepath.Join(inc, filepath.FromSlash(ipath))
		entries, err := os.ReadDir(d)
		if os.IsNotExist(err) {
			continue
		}
		if err != nil {
			return "", fmt.Errorf("import %q: %v", ipath, err)
		}
		gobra := false
		for _, e := range entries {
			n := e.Name()
			if strings.HasSuffix(n, ".go") && !strings.HasSuffix(n, "_test.go") && !e.IsDir() {
				return "", fmt.Errorf("import %q: %s is a Go file of the package, which is not read", ipath, n)
			}
			gobra = gobra || strings.HasSuffix(n, ".gobra")
		}
		if strings.Contains("/"+filepath.ToSlash(d)+"/", "/testdata/") {
			return "", fmt.Errorf("import %q: Gobra ignores files below testdata", ipath)
		}
		if !gobra {
			return "", &pkgUnresolved{fmt.Sprintf("import %q: %s has no file of a package", ipath, d)}
		}
		dir = d
		break
	}
	if dir == "" {
		if slices.Contains(gobraStubs, ipath) {
			return "", fmt.Errorf("import %q: a stub of Gobra's, which is not read", ipath)
		}
		return "", &pkgUnresolved{fmt.Sprintf("import %q: no directory of this name below the include directories", ipath)}
	}
	return dir, nil
}

// imported returns the package of an import path, loading it once.
func (L *pkgLoader) imported(ipath string) (*pkgPackage, error) {
	dir, err := L.find(ipath)
	if err != nil {
		return nil, err
	}
	if p, ok := L.pkgs[dir]; ok {
		if p.loading {
			return nil, &pkgBroken{} // a cycle
		}
		return p, nil
	}
	p := &pkgPackage{dir: dir, loading: true}
	L.pkgs[dir] = p
	sources, clauses, err := ReadGobraDir(dir)
	if err != nil {
		delete(L.pkgs, dir)
		return nil, fmt.Errorf("import %q: %v", ipath, err)
	}
	if slices.ContainsFunc(clauses, func(c string) bool { return c != clauses[0] }) {
		delete(L.pkgs, dir)
		return nil, &pkgUnresolved{fmt.Sprintf("import %q: %s has files of different packages", ipath, dir)}
	}
	if err := L.read(p, sources); err != nil {
		delete(L.pkgs, dir)
		return nil, fmt.Errorf("import %q: %v", ipath, err)
	}
	if err := L.link(p); err != nil {
		delete(L.pkgs, dir)
		return nil, fmt.Errorf("import %q: %w", ipath, err)
	}
	p.loading = false
	return p, nil
}
