package front

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"sort"
)

// Loops are verified by invariant induction, never by unrolling. A loop
// specification follows the pinned Gobra grammar (loopSpec: invariant clauses,
// then at most one decreases clause, immediately before `for`). Here each
// clause is a standalone `// @ invariant e` or `// @ decreases e` line, and the
// clauses occupy the consecutive lines directly above the line that starts
// with `for`. Other placements are rejected rather than ignored.
//
// For each incoming state s (after the init statement):
//  1. Establishment: every invariant holds in s.
//  2. The loop head is an arbitrary state h. Each pre-loop variable that the
//     loop assigns (in its body or post statement) gets a fresh input; every
//     other variable keeps its pre-loop term, and the pre-loop path condition
//     still holds. The invariants are assumed in h only on this path, never
//     as function-wide assumptions, so a false or unsatisfiable invariant
//     cannot make the establishment goal or unrelated goals vacuous.
//  3. Preservation: from h with the condition true, the body and then the post
//     statement re-establish every invariant on each fall-through path.
//     A return in the body checks the postcondition from h.
//  4. Exit: execution continues from h with the condition false. A loop
//     without a condition has no exit path.
//
// With `decreases e` (one integer expression), every fall-through iteration
// must start with e >= 0 and end with a strictly smaller e (Viper's integer
// well-founded order). Without it, as in Gobra, only partial correctness is
// proved. Lexicographic, conditional and wildcard measures are rejected.
//
// The head assumption is a cut: a falsified goal that depends on it may be an
// unreachable state, so such goals are Abstract and never reported as source
// counterexamples. Invariants are restricted to comparisons and Boolean
// connectives over variables and constants: no arithmetic or conversion is
// evaluated in them, so the finite term is exactly the logical one and the
// cut never depends on discarded model-boundary checks. (A measure is not a
// cut; its arithmetic keeps all of its checks.)
type loopSpec struct {
	invariants []clause
	decreases  *clause
}

type loopLine struct {
	cmd, arg string
	pos      token.Pos
	p        token.Position
}

func attachLoopSpecs(fset *token.FileSet, pkg *types.Package, file *ast.File, src []byte) (map[*ast.ForStmt]loopSpec, error) {
	heads := make(map[int][]*ast.ForStmt)
	for _, decl := range file.Decls {
		if fn, ok := decl.(*ast.FuncDecl); ok && fn.Body != nil {
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				if f, ok := n.(*ast.ForStmt); ok {
					line := fset.PositionFor(f.For, false).Line
					heads[line] = append(heads[line], f)
				}
				return true
			})
		}
	}
	var lines []loopLine
	for _, group := range file.Comments {
		for _, c := range group.List {
			text, ok := specText(c.Text)
			if !ok {
				continue
			}
			cmd, arg := splitClause(text)
			if cmd != "invariant" && cmd != "decreases" {
				continue
			}
			p := fset.PositionFor(c.Pos(), false)
			start := bytes.LastIndexByte(src[:p.Offset], '\n') + 1
			if len(bytes.Trim(src[start:p.Offset], " \t\r")) != 0 {
				return nil, unsupported(p, "loop specification must be on a standalone line")
			}
			if arg == "" {
				return nil, unsupported(p, "%s requires an expression", cmd)
			}
			lines = append(lines, loopLine{cmd: cmd, arg: arg, pos: c.Pos(), p: p})
		}
	}
	sort.Slice(lines, func(i, j int) bool { return lines[i].pos < lines[j].pos })
	specs := make(map[*ast.ForStmt]loopSpec)
	for i := 0; i < len(lines); {
		j := i + 1
		for j < len(lines) && lines[j].p.Line == lines[j-1].p.Line+1 {
			j++
		}
		run := lines[i:j]
		i = j
		last := run[len(run)-1].p
		loops := heads[last.Line+1]
		if len(loops) != 1 {
			return nil, unsupported(last, "loop specification is not directly above a single for statement")
		}
		f := loops[0]
		fp := fset.PositionFor(f.For, false)
		start := bytes.LastIndexByte(src[:fp.Offset], '\n') + 1
		if len(bytes.Trim(src[start:fp.Offset], " \t")) != 0 {
			return nil, unsupported(fp, "annotated for statement must start its line")
		}
		var spec loopSpec
		for k, ln := range run {
			if ln.cmd == "decreases" {
				if k != len(run)-1 {
					return nil, unsupported(ln.p, "decreases must be the last loop specification clause")
				}
				q, err := parseTerm(fset, pkg, f.Body.Lbrace, ln.p, ln.arg, nil, false)
				if err != nil {
					return nil, err
				}
				if s, _ := scalar(q.info.Types[q.expr].Type); s.width == 0 {
					return nil, unsupported(ln.p, "termination measure must be an integer")
				}
				spec.decreases = &q
				continue
			}
			// Invariants see the init statement's variables but no body
			// locals, as in Gobra; old(...) is not supported here.
			q, err := parseClause(fset, pkg, f.Body.Lbrace, ln.p, ln.arg, nil)
			if err != nil {
				return nil, err
			}
			if err := cutFree(q); err != nil {
				return nil, err
			}
			spec.invariants = append(spec.invariants, q)
		}
		specs[f] = spec
	}
	return specs, nil
}

// specValue evaluates a loop specification expression with logical
// arithmetic. record receives its finite-model checks.
func (l *lowerer) specValue(c clause, s state, record func(*Expr, Goal) error) (*Expr, error) {
	ev := evaluation{intWidth: l.intWidth, info: c.info, values: s.values, position: func(token.Pos) token.Position { return c.pos }, record: record, logical: true}
	return ev.expr(c.expr, s.path)
}

func (l *lowerer) loop(x *ast.ForStmt, s state) ([]state, error) {
	pos := l.position(x.For)
	spec := l.loops[x]
	if x.Init != nil {
		paths, err := l.statement(x.Init, s)
		if err != nil {
			return nil, err
		}
		if len(paths) != 1 {
			return nil, unsupported(pos, "unsupported loop init statement")
		}
		s = paths[0]
	}
	for _, c := range spec.invariants {
		inv, err := l.specValue(c, s, l.goal)
		if err != nil {
			return nil, err
		}
		if err := l.goal(s.path, Goal{Condition: inv, Reason: "loop invariant establishment", Position: c.pos}); err != nil {
			return nil, err
		}
	}

	// Raw checked mode places the guard's overflow obligations exactly as the
	// pinned Gobra OverflowChecksTransform does (While case, lines 92-96):
	// the condition's bounds Assert is hoisted OUT of the While, onto the
	// pre-loop state, and the While itself receives the raw condition with no
	// head check. Native/ordinary Go loops keep the generic cut, which checks
	// the wrapped guard on the arbitrary head.
	if l.rawChecked && x.Cond != nil {
		if err := l.checkedGuardBeforeLoop(x.Cond, s); err != nil {
			return nil, err
		}
	}

	head := state{path: s.path, values: maps.Clone(s.values)}
	havocked := make(map[types.Object]bool)
	for _, v := range assignedIn(l.info, x) {
		old := s.values[v]
		if old == nil || havocked[v] {
			continue // declared inside the loop, or already fresh
		}
		havocked[v] = true
		l.fresh++
		e := term("var", old.shape())
		e.Name = fmt.Sprintf("%s#%d", v.Name(), l.fresh)
		e.MathInt = l.mathematical && e.Width != 0
		l.havoc[e] = true
		l.function.Inputs = append(l.function.Inputs, e)
		head.values[v] = e
	}
	// cutFree guarantees no checked operation here; fail closed regardless.
	refuse := func(_ *Expr, g Goal) error {
		return unsupported(g.Position, "checked operation in a loop invariant")
	}
	for _, c := range spec.invariants {
		inv, err := l.specValue(c, head, refuse)
		if err != nil {
			return nil, err
		}
		head.path = and(head.path, inv)
	}
	cond := truth(true)
	if x.Cond != nil {
		var err error
		if l.rawChecked {
			// Gobra's While tests an unbounded (mathematical) condition on the
			// cut head. The body path therefore assumes the Exact guard, so a
			// head such as MaxInt32 satisfies x+1 > 0 and the body obligation is
			// reachable exactly as upstream. No overflow goal is recorded here.
			cond, err = l.mathematicalGuard(x.Cond, head)
		} else {
			cond, err = l.evaluation(head).expr(x.Cond, head.path)
		}
		if err != nil {
			return nil, err
		}
	}

	body := state{path: and(head.path, cond), values: maps.Clone(head.values)}
	// Gobra's transform places the body's overflow Asserts inside the While,
	// under invariant && cond for an arbitrary head. When the guard holds
	// exact arithmetic, every goal recorded in the body (and post statement)
	// is such a loop-head obligation; stamp it here, at creation, so an
	// after-loop goal that merely mentions the same guard term on the exit
	// path is never mistaken for one. Saved and restored explicitly so
	// nested loops each restore the enclosing loop's state.
	savedCut := l.headCut
	if l.rawChecked && x.Cond != nil && holdsExactArithmetic(cond) {
		l.headCut = true
	}
	defer func() { l.headCut = savedCut }()
	var measure *Expr
	if spec.decreases != nil {
		var err error
		if measure, err = l.specValue(*spec.decreases, body, l.goal); err != nil {
			return nil, err
		}
	}
	ends, err := l.block(x.Body.List, []state{body})
	if err != nil {
		return nil, err
	}
	if x.Post != nil {
		var next []state
		for _, e := range ends {
			after, err := l.statement(x.Post, e)
			if err != nil {
				return nil, err
			}
			next = append(next, after...)
		}
		ends = next
	}
	// The body and post statement are lowered; nothing after this is a
	// Gobra body Assert of this loop. Restore the enclosing state now so the
	// invariant preservation and measure goals below are not stamped.
	l.headCut = savedCut
	for _, e := range ends {
		// Fail closed if the lowered iteration changed a variable that was
		// not havocked: the head state would then be unsound.
		for v, value := range head.values {
			if !havocked[v] && e.values[v] != value {
				return nil, unsupported(pos, "loop modifies %q outside its recognized assignments", v.Name())
			}
		}
		for _, c := range spec.invariants {
			inv, err := l.specValue(c, e, l.goal)
			if err != nil {
				return nil, err
			}
			if err := l.goal(e.path, Goal{Condition: inv, Reason: "loop invariant preservation", Position: c.pos}); err != nil {
				return nil, err
			}
		}
		if measure != nil {
			after, err := l.specValue(*spec.decreases, e, l.goal)
			if err != nil {
				return nil, err
			}
			zero := term("const", measure.shape())
			ok := and(boolean("lt", after, measure), boolean("ge", measure, zero))
			if err := l.goal(e.path, Goal{Condition: ok, Reason: "loop termination measure", Position: spec.decreases.pos}); err != nil {
				return nil, err
			}
		}
	}
	if x.Cond == nil {
		return nil, nil
	}
	return []state{{path: and(head.path, not(cond)), values: head.values}}, nil
}

// assignedIn lists, in source order, the variables a loop's condition, body
// or post statement may assign. The frame check in loop rejects any lowered
// change this syntactic pass misses.
func assignedIn(info *types.Info, x *ast.ForStmt) []types.Object {
	var objs []types.Object
	add := func(e ast.Expr, define bool) {
		id, ok := ast.Unparen(e).(*ast.Ident)
		if !ok {
			return // not a supported target; lowering rejects it
		}
		var v types.Object
		if define {
			v = info.Defs[id]
		}
		if v == nil {
			v = info.Uses[id]
		}
		if v != nil {
			objs = append(objs, v)
		}
	}
	for _, n := range []ast.Node{x.Cond, x.Body, x.Post} {
		if n == nil {
			continue // absent condition or post statement
		}
		ast.Inspect(n, func(n ast.Node) bool {
			switch y := n.(type) {
			case *ast.AssignStmt:
				for _, lhs := range y.Lhs {
					add(lhs, y.Tok == token.DEFINE)
				}
			case *ast.IncDecStmt:
				add(y.X, false)
			}
			return true
		})
	}
	return objs
}

// dependsOnHavoc reports whether a term mentions a fresh loop-head input.
// Terms are immutable, so the memo is valid for the whole function.
func (l *lowerer) dependsOnHavoc(e *Expr) bool {
	if v, ok := l.abstract[e]; ok {
		return v
	}
	r := l.havoc[e]
	for _, arg := range e.Args {
		if l.dependsOnHavoc(arg) {
			r = true
		}
	}
	l.abstract[e] = r
	return r
}

// cutFree rejects any non-constant arithmetic, conversion or call in an invariant.
// Constant subexpressions are folded exactly by Go and checked on lowering.
func cutFree(c clause) error {
	var bad ast.Node
	ast.Inspect(c.expr, func(n ast.Node) bool {
		e, ok := n.(ast.Expr)
		if bad != nil || !ok || c.info.Types[e].Value != nil {
			return false
		}
		switch x := e.(type) {
		case *ast.BinaryExpr:
			if x.Op == token.ADD || x.Op == token.SUB || x.Op == token.MUL {
				bad = x
			}
		case *ast.UnaryExpr:
			if x.Op == token.SUB {
				bad = x
			}
		case *ast.CallExpr:
			bad = x
		}
		return bad == nil
	})
	if bad != nil {
		return unsupported(c.pos, "arithmetic, conversions and calls are not supported in loop invariants")
	}
	return nil
}
