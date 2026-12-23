package front

import (
	"go/ast"
	"strings"
)

// var x T :| P, lane types. AssertionEncoding.scala:133-157:
//
//	assert exists x' : T :: P[x -> x']
//	inhale P
//
// So P has to have a value for every x', and a true one for some x'. Whatever fails in
// that assert is reported as assign_such_that_error:assign_such_that_no_witness_error: the
// encoding does not look at Viper's reason. Only the call of a pure function whose
// requires fails is another error of Viper, and keeps its id. x is a new variable, also in
// each round of a loop, so there is nothing of it to forget; the core's Writes
// (raw_fe_lower.go writes) sees that P assigns nothing. The core types the statement
// (raw_fe_control.go special). Not compiled.

func init() {
	feAddLowering("types such that", feLowering{
		Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){"stmt::|": tySuchThat},
	})
}

const tySuchThatSite = "assign_such_that_error"

func tySuchThat(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	x := st.(*feStmt)
	l, ok := r.lowering.(feLowered)
	id, name := x.Args[0].(*ast.Ident)
	if !ok || !name || len(x.Args) != 3 {
		r.stop(r.fail(st.Pos(), "a choice in a form of its own"))
		return
	}
	typ, cond := x.Args[1], x.Args[2]
	reason := failure(tySuchThatSite, "assign_such_that_no_witness_error")
	// Gobra's assert has the position of P, without the parentheses around it
	// (ViperWriter.scala:423, ParseTreeTranslator.scala:1120), whatever fails in it.
	at := r.at(feUnparen(cond).Pos())

	// The quantifier evaluates P for a value of which only the type is known, and
	// records there what P needs to have a value.
	first := len(r.points)
	r.site = tySuchThatSite
	some, ok := thQuantifier(r, &feForm{
		BadExpr: ast.BadExpr{From: cond.Pos(), To: cond.End()},
		Op:      "exists",
		Args:    []ast.Expr{cond},
		Vars:    []*ast.Field{{Names: []*ast.Ident{id}, Type: typ}},
	}, s).(sliceBool)
	if r.err != nil || !ok {
		r.stop(r.fail(st.Pos(), "this choice"))
		return
	}
	for i := first; i < len(r.points); i++ {
		if strings.HasPrefix(r.points[i].Reason, gobraReason+tySuchThatSite+":") {
			r.points[i].Reason, r.points[i].Position = reason, at
		}
	}
	if s, ok = r.check(s, some, reason, at); !ok || r.err != nil {
		return
	}

	// Then P holds for the variable. That it has a value was asked for all of them.
	if id.Name != "_" {
		if s, ok = l.fresh(r, id.Name, typ, s); !ok {
			r.stop(r.fail(typ.Pos(), "a choice of a value of type %s", l.c.typeOf(typ)))
		}
	}
	p, ok := r.silently(func() any { return r.bool(cond, s) }).(sliceBool)
	if r.err != nil || !ok || p.op == "false" {
		return
	}
	next(s.knowing(p))
}
