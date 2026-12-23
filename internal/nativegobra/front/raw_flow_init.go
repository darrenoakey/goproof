package front

import (
	"errors"
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// What Gobra asks of the start of a program. docs/parity-lanes/flow/PACKAGES.md,
// Initialization and package invariants, has the rules with upstream's lines.

func init() { feAddLowering("flow", feLowering{Functions: flowMainFunction}) }

const flowMainReason = "main function precondition"

// ErrMainRequires is the reason of a lane that does not check what func main requires.
var ErrMainRequires = errors.New("native front: the precondition of func main is not checked by this lane")

// flowMainFunction checks that what func main of the verified package main requires
// holds when the program starts (generateMainFuncProofObligation, Desugar.scala:3758).
// Gobra assumes the invariants of all packages there, those without dup. A package with
// an invariant, an init or a global variable is refused before, verified or imported,
// so nothing is assumed here.
func flowMainFunction(c *feCheck, run func() *jumpRun) ([]Function, error) {
	if c.links != nil && c.links.imported || c.f.file.Name.Name != "main" {
		return nil, nil
	}
	for _, d := range c.f.file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Name.Name != "main" {
			continue
		}
		var required []jumpClause
		for _, q := range c.f.specs[fn].clauses {
			if q.kind == "requires" || q.kind == "preserves" {
				required = append(required, jumpClause{kind: "ensures", pos: c.f.at(q.expr.Pos()), parts: []ast.Expr{q.expr}})
			}
		}
		if len(required) == 0 {
			return nil, nil
		}
		name := c.functionName(fn)
		f := Function{Name: name + ".requires", Position: c.f.at(fn.Pos()), Mathematical: true, PackageCalls: true}
		r := run()
		s := r.lowering.entry(r, jumpState{ints: map[string]sliceInt{}, bools: map[string]sliceBool{}})
		r.entry = s
		for _, q := range required {
			if s, ok = r.demand(q, r.entry.stores, s, flowMainReason); !ok {
				break
			}
		}
		// That the clauses have a value is checked with the contract of main.
		r.demandsOnly(0, token.Position{})
		r.deps[name] = true
		f, err := r.finish(f, r.entry)
		f.Dependencies = slices.Sorted(maps.Keys(r.deps))
		return []Function{f}, err
	}
	return nil, nil
}

// mainRequires reports whether p is a package main whose func main requires something.
func (p *pkgPackage) mainRequires() (at token.Pos, required bool) {
	if p.name != "main" {
		return token.NoPos, false
	}
	for _, q := range p.funcs["main"] {
		if q.decl.Recv == nil && slices.ContainsFunc(q.spec, func(k jumpClause) bool { return k.kind == "requires" || k.kind == "preserves" }) {
			return q.decl.Pos(), true
		}
	}
	return token.NoPos, false
}

// rawMainRequires is the same for the lanes that read one file from its tokens. A clause
// belongs to the next declaration. What looks like one but is not counts for main as
// well, which can only refuse more.
func rawMainRequires(ts []rawToken) (at token.Position, required bool) {
	is := func(i int, tok token.Token, lit string) bool {
		return i < len(ts) && ts[i].tok == tok && (lit == "" || ts[i].lit == lit)
	}
	if !is(0, token.PACKAGE, "") || !is(1, token.IDENT, "main") {
		return token.Position{}, false
	}
	// method reports whether the func at i has a receiver and a name after it.
	method := func(i int) bool {
		if i++; !is(i, token.LPAREN, "") {
			return false
		}
		for open := 0; i < len(ts); i++ {
			switch ts[i].tok {
			case token.LPAREN:
				open++
			case token.RPAREN:
				if open--; open == 0 {
					return is(i+1, token.IDENT, "") && is(i+2, token.LPAREN, "")
				}
			}
		}
		return false
	}
	depth, clause := 0, false
	for i, t := range ts {
		switch {
		case t.tok == token.LBRACE:
			depth++
		case t.tok == token.RBRACE:
			depth--
		case depth != 0:
		case is(i, token.IDENT, "requires"), is(i, token.IDENT, "preserves"):
			clause = true
		case is(i, token.FUNC, "") && is(i+1, token.IDENT, ""):
			if clause && ts[i+1].lit == "main" {
				return t.pos, true
			}
			clause = false
		case is(i, token.FUNC, "") && method(i):
			clause = false
		}
	}
	return token.Position{}, false
}
