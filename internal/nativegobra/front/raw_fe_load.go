package front

import (
	"errors"
	"go/ast"
	"maps"
	"slices"
)

func init() { sharedPackage = loadSharedPackage }

// loadSharedPackage reads a package and its imports with the shared parser, checker
// and executor. It returns the errors of the package as *RawTypeErrors or
// *RawParseErrors, and refused for whatever one of the three does not model.
func loadSharedPackage(sources []PackageSource, options PackageOptions, refused error) (*Program, error) {
	if options.Overflow || options.Int32 {
		return nil, refused
	}
	p, err := flowLoad(sources, options)
	var typed *RawTypeErrors
	var parsed *RawParseErrors
	if err != nil && !errors.As(err, &typed) && !errors.As(err, &parsed) {
		return nil, refused
	}
	return p, err
}

// program lowers every function of a file without type errors.
func (c *feCheck) program() (*Program, error) {
	if err := c.prepare(); err != nil {
		return nil, err
	}
	lane := &jumpLane{fset: c.f.fset, exact: c.f.fset, asserts: map[int]jumpClause{}, loops: map[int][]jumpClause{}, specs: map[int][]jumpClause{}}
	p := &Program{Package: c.f.file.Name.Name, Files: []string{c.f.name}}
	if err := c.lowerInto(p, lane, map[string]bool{}); err != nil {
		return nil, err
	}
	return p, nil
}

// prepare gives the locals of a checked package names of their own and its functions
// the bodies that the executor runs. It refuses members that no lane lowers.
func (c *feCheck) prepare() error {
	if err := c.hyperRefusal(); err != nil {
		return err
	}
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
	if feLowerings.Declares == nil {
		for _, id := range c.sharedHere() {
			needs(id, "@")
		}
	}
	if err != nil {
		return err
	}
	if err := c.uniqueLocals(); err != nil {
		return err
	}
	c.nilTypes()
	if err := c.readOnlyContracts(); err != nil {
		return err
	}
	// In place, before any function is lowered: ends finds a cycle of calls by
	// comparing declarations.
	if err := flowSharedFunctions(c); err != nil {
		return err
	}
	if err := c.sharedNames(); err != nil {
		return err
	}
	if err := c.everyNodeTyped(); err != nil {
		return err
	}
	return nil
}

// runs makes the runs of the executor for one function each.
func (c *feCheck) runs(lane *jumpLane) func() *jumpRun {
	return func() *jumpRun {
		return &jumpRun{jumpLane: lane, quotient: map[string]sliceInt{}, meaning: map[string]sliceBool{}, deps: map[string]bool{}, lowering: feLowered{c: c}}
	}
}

// lowerInto adds every function of the package and the checks of its other members to
// p. names has the names that are taken.
func (c *feCheck) lowerInto(p *Program, lane *jumpLane, names map[string]bool) error {
	run := c.runs(lane)
	for _, d := range c.f.file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok {
			continue
		}
		name := c.functionName(fn)
		if names[name] {
			return unsupported(c.f.at(fn.Pos()), "two functions named %s", name)
		}
		names[name] = true
		if err := c.clauses(lane, fn); err != nil {
			return err
		}
		f, err := c.lowerDeclared(run, fn, name, true)
		if err != nil {
			return err
		}
		p.Functions = append(p.Functions, f)
	}
	for _, more := range feLowerings.functions {
		fs, err := more(c, run)
		if err != nil {
			return err
		}
		for _, f := range fs {
			if names[f.Name] {
				return unsupported(f.Position, "two functions named %s", f.Name)
			}
			names[f.Name] = true
			p.Functions = append(p.Functions, f)
		}
	}
	if err := c.uncovered(names); err != nil {
		return err
	}
	return nil
}

// clauses files the specifications of a function and of its loops where the
// executor looks for them, and refuses what it would not check.
func (c *feCheck) clauses(lane *jumpLane, fn *ast.FuncDecl) error {
	spec := c.f.specs[fn]
	var out []jumpClause
	for _, q := range spec.clauses {
		for _, kind := range map[string][]string{"requires": {"requires"}, "ensures": {"ensures"}, "preserves": {"requires", "ensures"}}[q.kind] {
			out = append(out, jumpClause{kind: kind, pos: c.f.at(q.pos), parts: []ast.Expr{q.expr}})
		}
	}
	lane.specs[lane.key(fn.Pos())] = out
	for _, m := range spec.measures {
		if m.cond != nil {
			return unsupported(c.f.at(m.pos), "a termination measure with a condition")
		}
	}
	if fn.Body == nil {
		return nil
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
		lane.loops[lane.key(x.Pos())] = qs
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

// lowerDeclared gives the checks of a function: that its contract has a meaning, and,
// if it has a body, that the body keeps the contract.
func (c *feCheck) lowerDeclared(run func() *jumpRun, fn *ast.FuncDecl, name string, whole bool) (Function, error) {
	f := Function{Name: name, Position: c.f.at(fn.Pos()), End: c.f.at(fn.End()), Mathematical: true, PackageCalls: true}
	exec := c.withReceiver(fn)
	l := feLowered{c: c, fn: fn}
	r := run()
	r.lowering = l
	entry, err := l.contract(r, exec)
	if err != nil {
		return f, err
	}
	out, err := r.finish(f, entry)
	if err != nil {
		return f, err
	}
	deps := maps.Clone(r.deps)
	if fn.Body != nil && whole { // else the contract only
		contract := out.Loops.Obligations
		r = run()
		r.lowering = l
		if out, err = r.lowerFunction(exec, f); err != nil {
			return f, err
		}
		out.Loops.Obligations = slices.Concat(contract, out.Loops.Obligations)
		maps.Copy(deps, r.deps)
	}
	out.Dependencies = slices.Sorted(maps.Keys(deps))
	// Each call uses the contract of the callee only, and ends checks the measure at
	// each. A pure function is used by its body, so it is never in a cycle.
	out.CycleRule = !c.f.specs[fn].pure
	return out, nil
}

// everyNodeTyped refuses a file with an expression, a type or a variable that has no
// type. The checker leaves none, but the bodies are rewritten after it, and a new
// node without a type must not be given a meaning by its form.
func (c *feCheck) everyNodeTyped() (err error) {
	plain := map[*ast.Ident]bool{}
	unknown := c.f.feWalk(c.f.file, func(n ast.Node) bool {
		c.plainNames(n, plain)
		e, ok := n.(ast.Expr)
		if !ok || err != nil {
			return err == nil
		}
		switch x := e.(type) {
		case *ast.KeyValueExpr, *ast.FuncType:
			return true
		case *ast.Ident:
			if plain[x] || c.uses[x] != nil && c.types[x] == nil {
				return true
			}
		}
		if feBad(c.typeOf(e)) {
			err = unsupported(c.f.at(e.Pos()), "an expression that has no type after the rewriting")
		}
		return err == nil
	})
	if err == nil && unknown != nil {
		err = unsupported(c.f.at(unknown.Pos()), "a construct that is not known after the rewriting")
	}
	return err
}
