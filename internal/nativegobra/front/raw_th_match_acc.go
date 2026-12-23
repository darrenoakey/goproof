package front

import (
	"go/ast"
	"go/token"
	"math/big"
	"slices"
)

// A match as an assertion whose cases may hold permissions. AdtEncoding.scala:466-508
// of v26.09 makes a chain of conditions of it: a case counts if it is the first that
// fits, a default if none does, and without a default some case has to fit.
//
// Which case it is need not be known, so every case is moved into the state, or out
// of it, under its condition: a permission with the amount 0 where that is false. The
// abstraction lane does the same with the conditions in the body of a predicate.

func init() {
	feAddLowering("match assertions", feLowering{
		Inhale: map[string]func(*jumpRun, ast.Expr, jumpState) jumpState{"form:match": thMatchInhale},
		Exhale: map[string]func(*jumpRun, ast.Expr, jumpState, jumpState, string, token.Position) (jumpState, bool){"form:match": thMatchExhale},
	})
}

// thGuarded is one case of an assertion: what it says, when it counts, and the state
// that it is read in, with the variables of its pattern.
type thGuarded struct {
	says ast.Expr
	when sliceBool
	in   jumpState
}

// thGuardedCases are the cases that may count. fits is false if there is no default
// and something else has to show that one of them fits.
func thGuardedCases(r *jumpRun, x *feForm, read jumpState) (out []thGuarded, cases []thTaken, fits bool) {
	clauses := x.Extra.([]feMatchClause)
	last := func(m feMatchClause) bool { return m.pattern == nil || thWildcard(m.pattern) }
	cases, fits = thCases(r, x.Args[0], clauses, last, read)
	none := sliceTrue // no case up to here fits
	for _, k := range cases {
		out = append(out, thGuarded{clauses[k.index].value, sliceAll(none, k.when), k.in})
		none = sliceAll(none, sliceNot(k.when))
	}
	if i := slices.IndexFunc(clauses, last); i >= 0 && !fits {
		out, fits = append(out, thGuarded{clauses[i].value, none, read}), true
	}
	return out, cases, fits
}

// thMatchWalk moves the cases. The name of its values is that of no predicate.
func thMatchWalk(r *jumpRun, x *feForm) *absWalk {
	a := absOf(r)
	return &absWalk{absRun: a, pred: "match at " + r.at(x.Pos()).String(), snap: a.logic().Fresh("snapshot", absSnapshot),
		scale: a.logic().Rat(big.NewRat(1, 1)), at: r.at(x.Pos())}
}

func thMatchInhale(r *jumpRun, e ast.Expr, s jumpState) jumpState {
	x := feUnparen(e).(*feForm)
	if feScalar(feTypeOf(r, x)) == "bool" {
		return s.knowing(r.bool(x, s))
	}
	guarded, cases, fits := thGuardedCases(r, x, s)
	if r.err != nil {
		return s
	}
	if !fits {
		var ok bool
		if s, ok = thSomeCase(r, x.Pos(), cases, s); !ok {
			return s
		}
	}
	w := thMatchWalk(r, x)
	for _, k := range guarded {
		here := k.in // the variables of the pattern, what is held and known by now
		here.facts, here.stores = s.facts, s.stores
		out, ok := w.walk(k.says, here, k.when)
		if !ok || r.err != nil {
			return s
		}
		s = s.after(out)
	}
	return s
}

func thMatchExhale(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (jumpState, bool) {
	x := feUnparen(e).(*feForm)
	if feScalar(feTypeOf(r, x)) == "bool" {
		return r.check(s, r.bool(x, read), reason, at)
	}
	guarded, cases, fits := thGuardedCases(r, x, read)
	if r.err != nil {
		return s, false
	}
	if !fits {
		var ok bool
		if s, ok = thSomeCase(r, x.Pos(), cases, s); !ok {
			return s, false
		}
	}
	w := thMatchWalk(r, x)
	w.out, w.goes, w.at = true, reason, at
	for _, k := range guarded {
		w.before = k.in // walk takes the facts from s
		var ok bool
		if s, ok = w.walk(k.says, s, k.when); !ok || r.err != nil {
			return s, false
		}
	}
	return s, true
}
