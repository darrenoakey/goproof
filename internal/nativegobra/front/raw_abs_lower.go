package front

import (
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// absLocations moves permission to locations in predicate bodies and assertions.
var absLocations absCells = heapCells{}

// absOf is the run with this lane's additions. The checker recorded what each
// call of a predicate means; r.resolved gives it back.
func absOf(r *jumpRun) *absRun {
	return &absRun{jumpRun: r, cells: absLocations, resolve: func(call *ast.CallExpr) (absCall, bool) {
		c, ok := r.resolved(call).(absCall)
		return c, ok
	}}
}

func init() {
	inhale := func(r *jumpRun, e ast.Expr, s jumpState) jumpState { return absOf(r).inhaleInstance(e, s) }
	exhale := func(r *jumpRun, e ast.Expr, read, s jumpState, site string, at token.Position) (jumpState, bool) {
		return absOf(r).exhaleInstance(e, read, s, site, at)
	}
	feAddLowering("abstraction", feLowering{
		// absFunctions makes every check that these members need, or refuses the file.
		Members:   map[string]bool{"pred": true, "interface": true, "implements": true},
		Functions: absFunctions,
		Through:   absThrough,
		Writes: map[string]func(*feCheck, ast.Stmt) ([]string, bool){
			"stmt:fold":   func(*feCheck, ast.Stmt) ([]string, bool) { return nil, true },
			"stmt:unfold": func(*feCheck, ast.Stmt) ([]string, bool) { return nil, true },
		},
		Entry: func(_ *jumpRun, s jumpState) jumpState { return absStore{}.in(s) },
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			"form:unfolding": func(r *jumpRun, e ast.Expr, s jumpState) any {
				x := e.(*feForm)
				return absOf(r).unfolding(x.Args[0], x.Args[1], s, r.at(x.Pos()))
			},
		},
		Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){
			"stmt:fold": func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
				if s, ok := absOf(r).fold(st.(*feStmt).Args[0], s, r.at(st.Pos())); ok {
					next(s)
				}
			},
			"stmt:unfold": func(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
				r.site = "unfold_error"
				if s, _, ok := absOf(r).unfold(st.(*feStmt).Args[0], s, "unfold_error", r.at(st.Pos())); ok {
					next(s)
				}
			},
		},
		Inhale: map[string]func(*jumpRun, ast.Expr, jumpState) jumpState{"call:pred": inhale, "form:acc:pred": inhale},
		Exhale: map[string]func(*jumpRun, ast.Expr, jumpState, jumpState, string, token.Position) (jumpState, bool){"call:pred": exhale, "form:acc:pred": exhale},
	})
}

// absFunctions gives the checks that belong to no function: of every predicate body,
// of every contract in an interface, and that types implement interfaces. Whatever opens a
// predicate depends on the one of its name, see relies.
func absFunctions(c *feCheck, run func() *jumpRun) ([]Function, error) {
	var out []Function
	var failed error
	absMembers(c, "pred", func(m *feMember) {
		d, _ := c.uses[m.Name].data.(*absDeclared)
		if failed != nil || m.Body == nil {
			return
		}
		at := c.f.at(m.Pos())
		if d == nil || d.pred == nil {
			failed = unsupported(at, "a predicate that was not checked")
			return
		}
		a := absOf(run())
		s := jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}}
		if a.lowering != nil {
			s = a.lowering.entry(a.jumpRun, s)
		}
		var names []string
		var values []any
		for _, l := range []*ast.FieldList{m.Recv, m.Args} {
			next, ns, vs, err := a.arbitrary(s, l, "parameter")
			if err != nil {
				failed = err
				return
			}
			s, names, values = next, append(names, ns...), append(values, vs...)
		}
		s = absBind(s, names, values)
		a.wellFormed(d.pred, s)
		f, err := a.finish(Function{Name: d.pred.formed(), Position: at, Mathematical: true, PackageCalls: true}, s)
		if err != nil {
			failed = err
			return
		}
		f.Dependencies = slices.Sorted(maps.Keys(a.deps))
		c.covers(m, f.Name)
		out = append(out, f)
	})
	if failed != nil {
		return nil, failed
	}
	for _, more := range []func(*feCheck, func() *jumpRun) ([]Function, error){absContracts, absProofs} {
		fs, err := more(c, run)
		if err != nil {
			return nil, err
		}
		out = append(out, fs...)
	}
	return out, nil
}
