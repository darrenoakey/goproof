package front

import (
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

func init() { sharedPackage = loadSharedPackage }

// loadSharedPackage reads a package of one file without imports with the shared
// parser, checker and executor. It returns the type errors of the file as
// *RawTypeErrors, and refused for whatever one of the three does not model.
func loadSharedPackage(sources []PackageSource, options PackageOptions, refused error) (*Program, error) {
	if len(sources) != 1 || options.Overflow || options.Int32 {
		return nil, refused
	}
	f, err := parseGobra(token.NewFileSet(), sources[0].Name, sources[0].Src)
	if err != nil {
		return nil, refused
	}
	c, err := feCheckFile(f)
	if err != nil {
		return nil, refused
	}
	if err := c.err(); err != nil {
		return nil, err
	}
	p, err := c.program()
	if err != nil {
		return nil, refused
	}
	return p, nil
}

// program lowers every function of a file without type errors.
func (c *feCheck) program() (*Program, error) {
	var err error
	needs := func(n ast.Node, what string) {
		if err == nil && !feLowerings.Members[what] {
			err = unsupported(c.f.at(n.Pos()), "%s has no meaning in the shared executor", what)
		}
	}
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		switch x := n.(type) {
		case *feMember:
			needs(x, x.Op)
		case *ast.InterfaceType:
			needs(x, "interface")
		}
		return true
	})
	for id := range c.f.shared {
		needs(id, "@")
	}
	if err != nil {
		return nil, err
	}
	if err := c.uniqueLocals(); err != nil {
		return nil, err
	}
	lane := &jumpLane{fset: c.f.fset, exact: c.f.fset, asserts: map[int]jumpClause{}, loops: map[int][]jumpClause{}, specs: map[int][]jumpClause{}}
	pkg := c.f.file.Name.Name
	p := &Program{Package: pkg, Files: []string{c.f.name}}
	names := map[string]bool{}
	run := func() *jumpRun {
		return &jumpRun{jumpLane: lane, quotient: map[string]sliceInt{}, meaning: map[string]sliceBool{}, deps: map[string]bool{}, lowering: feLowered{c}}
	}
	for _, d := range c.f.file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok {
			continue
		}
		name := pkg + "." + fn.Name.Name
		if names[name] {
			return nil, unsupported(c.f.at(fn.Pos()), "two functions named %s", name)
		}
		names[name] = true
		if err := c.clauses(lane, fn); err != nil {
			return nil, err
		}
		r := run()
		f, err := r.lowerFunction(fn, Function{Name: name, Position: c.f.at(fn.Pos()), Mathematical: true, PackageCalls: true})
		if err != nil {
			return nil, err
		}
		f.Dependencies = slices.Sorted(maps.Keys(r.deps))
		p.Functions = append(p.Functions, f)
	}
	for _, more := range feLowerings.functions {
		fs, err := more(c, run)
		if err != nil {
			return nil, err
		}
		for _, f := range fs {
			if names[f.Name] {
				return nil, unsupported(f.Position, "two functions named %s", f.Name)
			}
			names[f.Name] = true
			p.Functions = append(p.Functions, f)
		}
	}
	if err := c.uncovered(names); err != nil {
		return nil, err
	}
	return p, nil
}

// clauses files the specifications of a function and of its loops where the
// executor looks for them, and refuses what it would not check.
func (c *feCheck) clauses(lane *jumpLane, fn *ast.FuncDecl) error {
	at := c.f.at(fn.Pos())
	spec := c.f.specs[fn]
	switch {
	case fn.Recv != nil:
		return unsupported(at, "a method")
	case fn.Body == nil:
		return unsupported(at, "a function without a body") // Gobra checks its contract
	}
	var out []jumpClause
	for _, q := range spec.clauses {
		for _, kind := range map[string][]string{"requires": {"requires"}, "ensures": {"ensures"}, "preserves": {"requires", "ensures"}}[q.kind] {
			out = append(out, jumpClause{kind: kind, pos: c.f.at(q.pos), parts: []ast.Expr{q.expr}})
		}
	}
	lane.specs[at.Offset] = out
	for _, m := range spec.measures {
		if len(m.tuple) != 0 || m.cond != nil {
			return unsupported(c.f.at(m.pos), "a termination measure with an expression")
		}
	}
	var err error
	c.f.feWalk(fn.Body, func(n ast.Node) bool {
		x, ok := n.(*ast.ForStmt)
		if !ok || err != nil {
			return err == nil
		}
		s := c.f.specs[x]
		var qs []jumpClause
		for _, q := range s.clauses {
			qs = append(qs, jumpClause{kind: "invariant", pos: c.f.at(q.pos), parts: []ast.Expr{q.expr}})
		}
		for _, m := range s.measures {
			switch {
			case m.wildcard:
			case len(m.tuple) == 1 && feScalar(c.typeOf(m.tuple[0])) == "int":
				qs = append(qs, jumpClause{kind: "decreases", pos: c.f.at(m.pos), parts: m.tuple})
			default:
				err = unsupported(c.f.at(m.pos), "a loop measure that is not one integer")
			}
		}
		if len(s.measures) == 0 && len(spec.measures) != 0 {
			err = unsupported(c.f.at(x.Pos()), "a loop without a measure in a function with one")
		}
		lane.loops[c.f.at(x.Pos()).Offset] = qs
		return true
	})
	return err
}

// covers says that the function of this name has the checks of a member: a predicate,
// an implementation proof, or the *ast.Field of an interface method. The lane that
// returns the function from feLowering.Functions calls it.
func (c *feCheck) covers(member ast.Node, function string) {
	c.covered[member] = append(c.covered[member], function)
}

// uncovered refuses a file with a member whose checks are in no function of the
// program. A predicate without a body and a method without a contract have none.
func (c *feCheck) uncovered(functions map[string]bool) (err error) {
	need := func(n ast.Node, what string) {
		if err != nil {
			return
		}
		if len(c.covered[n]) == 0 {
			err = unsupported(c.f.at(n.Pos()), "%s was not turned into a check", what)
		}
		for _, name := range c.covered[n] {
			if !functions[name] {
				err = unsupported(c.f.at(n.Pos()), "%s relies on %s, which is not in the program", what, name)
			}
		}
	}
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		switch x := n.(type) {
		case *feMember:
			if x.Op != "pred" || x.Body != nil {
				need(x, "a member of kind "+x.Op)
			}
		case *ast.InterfaceType:
			for _, m := range x.Methods.List {
				if s := c.f.specs[m]; s != nil && !s.empty() {
					need(m, "the contract of an interface method")
				}
			}
		}
		return true
	})
	return err
}
