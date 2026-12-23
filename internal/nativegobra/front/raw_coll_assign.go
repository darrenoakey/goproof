package front

import (
	"go/ast"
	"go/token"
)

// Assignment to an element of a sequence or a dictionary, lane collections. Not compiled.

// collAssign is e[i] = v for a sequence or a dictionary e. Gobra makes it
// e = e[i = v] (SequenceEncoding.scala:58-62, MathematicalMapEncoding.scala:41), and
// so does this, as a statement: e may itself be an element or a field, whose lane then
// assigns to it, and the update has the checks of every update. e[i] += v is
// e[i] = e[i] + v (Desugar.scala:1735-1755).
func collAssign(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	r.site = "assignment_error"
	x, value, ok := collStored(r, st)
	if !ok {
		return
	}
	c := tyChecker(r).c
	update := &feForm{BadExpr: ast.BadExpr{From: st.Pos(), To: st.End()}, Op: "update", Args: []ast.Expr{x.X, x.Index, value}}
	c.types[update] = feSingle(c.typeOf(x.X))
	r.statement(&ast.AssignStmt{Lhs: []ast.Expr{feUnparen(x.X)}, TokPos: st.Pos(), Tok: token.ASSIGN, Rhs: []ast.Expr{update}}, "", s, nil, next)
}

// collStored is an assignment to an element: the element, and the value that it gets.
// For +=, -=, ++ and -- that is a sum of the old value, made here with its type. ok is
// false when the run was stopped.
func collStored(r *jumpRun, st ast.Stmt) (x *ast.IndexExpr, value ast.Expr, ok bool) {
	target, value, sign, ok := heapAssignment(st)
	if ok {
		x, ok = feUnparen(target).(*ast.IndexExpr)
	}
	if !ok {
		r.stop(unsupported(r.at(st.Pos()), "an assignment to an element in a form of its own"))
		return nil, nil, false
	}
	if sign == 0 {
		return x, value, true
	}
	c := tyChecker(r).c
	t := feSingle(c.typeOf(x))
	if feScalar(t) != "int" {
		r.stop(unsupported(r.at(st.Pos()), "+= or -= of an element that is not an int"))
		return nil, nil, false
	}
	if value == nil {
		one := &ast.BasicLit{ValuePos: st.Pos(), Kind: token.INT, Value: "1"}
		c.types[one], value = feUntyped, one
	}
	op := token.ADD
	if sign < 0 {
		op = token.SUB
	}
	sum := &ast.BinaryExpr{X: x, OpPos: st.Pos(), Op: op, Y: value}
	c.types[sum] = t
	return x, sum, true
}

func init() {
	feAddLowering("collection assignments", feLowering{
		Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){
			"assign:index:seq":  collAssign,
			"assign:index:dict": collAssign,
		},
	})
}
