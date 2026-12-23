package front

import (
	"go/ast"
	"math/big"
)

// Hyper properties, the typing that Gobra has of low, lowContext and rel. The
// encoding is not here: a file in a hyper mode that needs low guards is refused
// by the typing itself (hyperRefusal, below). Config.scala:73, 120-141 and
// GhostExprTyping.scala:131-135, 313-314:
//
//	case PLow(e) => isExpr(e).out                 -- typed, BooleanT (:313)
//	case _: PLowContext => noMessages             -- typed, BooleanT (:313)
//	case n: PRel =>
//	  error(n, "rel expressions are currently only supported if hyperMode 'extended' and the
//	          'enableExperimentalHyperFeatures' flag are used.", hyperModeOrDefault != EnabledExtended || !experimental) ++
//	  error(n, "currently, only 0 and 1 are valid execution identifiers, but ${n.lit.lit} was provided. ", n.lit.lit < 0 || 1 < n.lit.lit)
//	case PRel(exp, _) => exprType(exp)            -- typed as its expression (:314)
//
// rel takes a literal in the grammar (PParser: PRel(expr, lit)), so the second
// argument is read as the integer that it is; a negative one the parser refuses.

func init() {
	feAddTyping("hyper", feTyping{
		Exprs: map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
			"form:low":        hyperTyped,
			"form:lowContext": hyperLowContext,
			"form:rel":        hyperRel,
		},
	})
}

// hyperTyped is low(e): the type of e, checked as an expression, and Boolean
// (GhostExprTyping:131, :313).
func hyperTyped(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, ok := feUnparen(e).(*feForm)
	if !ok || f.Op != "low" || len(f.Args) != 1 {
		c.report(e.Pos(), "low of something that is not one expression")
		return feInvalid
	}
	if t := c.typeOf(f.Args[0]); feBad(t) {
		return feInvalid
	}
	return feBool
}

// hyperLowContext is lowContext: Boolean, with no argument to check
// (GhostExprTyping:132, :313). It is a form without arguments in the grammar,
// so an argument is a refusal by the parser before this rule sees one.
func hyperLowContext(c *feCheck, _ *feScope, e ast.Expr) *feType {
	if f, ok := feUnparen(e).(*feForm); !ok || len(f.Args) != 0 {
		c.report(e.Pos(), "lowContext takes no argument")
		return feInvalid
	}
	return feBool
}

// hyperRel is rel(e, i): the type of e, and the two errors of GhostExprTyping:133-135,
// each reported on the whole expression, with the text of Gobra.
func hyperRel(c *feCheck, sc *feScope, e ast.Expr) *feType {
	f, ok := feUnparen(e).(*feForm)
	if !ok || f.Op != "rel" || len(f.Args) != 2 {
		c.report(e.Pos(), "rel of something that is not an expression and an execution identifier")
		return feInvalid
	}
	t := c.typeOf(f.Args[0])
	if !c.f.hyper.HyperExtended() {
		c.report(e.Pos(), "rel expressions are currently only supported if hyperMode 'extended' and the '%s' flag are used.", hyperExperimentalOption)
	}
	if n := c.constInt(f.Args[1]); n == nil || n.Sign() < 0 || n.Cmp(big1) > 0 {
		lit := "none"
		if n != nil {
			lit = n.String()
		}
		c.report(e.Pos(), "currently, only 0 and 1 are valid execution identifiers, but %s was provided. ", lit)
	}
	if feBad(t) {
		return feInvalid
	}
	return t
}

var big1 = big.NewInt(1)

// hyperRefusal keeps a package undecided whose hyper mode is not off, or that
// uses low, lowContext or rel. Gobra's reading of these is a product of two runs
// (Config.scala:120-141, SIFLowGuardTransformer:315, :453, :464), and in the mode
// on each condition of an if and of a loop is asserted to be low, without one
// low in the file: ignoring the option could prove what Gobra refutes. In the
// mode off, low in a member with proof obligations is a consistency error
// (SIFLowGuardTransformer:497-527), which is not modelled here either; that file
// stays undecided, not refuted. It runs after typing, so a type error is reported
// first, and for every package that is loaded: the options are those of the
// verified package alone, as Gobra reads ##(..) only from its files
// (Gobra.scala:274) and types the imported ones under the same mode
// (Info.check, one Config); so a low or rel in an imported file is refused under
// the verified package's mode, whatever the imported file asks for.
func (c *feCheck) hyperRefusal() error {
	if mode := c.f.hyper.Mode; mode != "" && mode != "off" {
		return unsupported(c.f.at(c.f.file.Pos()), "the package asks for hyper mode %s, which reads a product of two runs; the native verifier has no meaning for it, so it stays undecided", mode)
	}
	var first *feForm
	c.f.feWalk(c.f.file, func(n ast.Node) bool {
		if f, ok := n.(*feForm); ok && first == nil && (f.Op == "low" || f.Op == "lowContext" || f.Op == "rel") {
			first = f
			return false
		}
		return true
	})
	if first != nil {
		return unsupported(c.f.at(first.Pos()), "%s is a hyper property, which the native verifier has no meaning for; the file stays undecided", first.Op)
	}
	return nil
}
