package front

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Operations on bits in code. Gobra has a function without a body for each, so all that is
// known is that equal operands give equal results (IntEncoding.scala:87-94, 108-198). Only
// a constant that is declared has the computed value, see constInCode.

func init() {
	values := map[string]func(*jumpRun, ast.Expr, jumpState) any{"un:^": feBits}
	for _, op := range []token.Token{token.AND, token.OR, token.XOR, token.AND_NOT, token.SHL, token.SHR} {
		values["bin:"+op.String()] = feBits
	}
	feAddLowering("frontend", feLowering{Values: values})
}

func feBits(r *jumpRun, e ast.Expr, s jumpState) any {
	l := r.lowering.(feLowered)
	if want := l.c.context(e); feScalar(l.c.typeOf(e)) != "int" || want != nil && feScalar(want) != "int" {
		return l.stop(r, e, "an operation on bits in the place of another type", "int")
	}
	apply := func(op string, operands ...ast.Expr) any {
		b := r.logic()
		var args []*logic.Term
		var sorts []*logic.Sort
		for i, o := range operands {
			v := r.int(o, s)
			if i == 1 && (op == "<<" || op == ">>") {
				// The precondition of shiftLeft and shiftRight, which has an error of its own.
				r.check(s, sliceRel("ge", v, sliceNum(0)), gobraReason+"shift_precondition_error", r.at(e.Pos()))
			}
			args, sorts = append(args, r.intTerm(v)), append(sorts, logic.IntSort())
		}
		if r.err != nil {
			return sliceNum(0)
		}
		return r.termInt(b.Apply(b.Func("bits "+op, sorts, logic.IntSort()), args...))
	}
	switch x := e.(type) {
	case *ast.UnaryExpr:
		return apply("not", x.X)
	case *ast.BinaryExpr:
		return apply(x.Op.String(), x.X, x.Y)
	}
	return l.stop(r, e, feExprStem(e), "int")
}

// withoutOperator is x = x op e for x op= e, which is what Gobra makes of it
// (Desugar.scala:1735-1753). += and -= of integers stay, as every lane reads them. The
// place is evaluated twice, which gives the same place, as no operand has an effect.
func (l feLowered) withoutOperator(st ast.Stmt) ast.Stmt {
	x, ok := st.(*ast.AssignStmt)
	if !ok || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return st
	}
	op, ok := flowOps[x.Tok]
	t := l.c.typeOf(x.Lhs[0])
	if !ok || feBad(t) || (op == token.ADD || op == token.SUB) && feScalar(t) == "int" {
		return st
	}
	e := &ast.BinaryExpr{X: x.Lhs[0], OpPos: x.TokPos, Op: op, Y: x.Rhs[0]}
	l.c.types[e] = feSingle(t)
	return &ast.AssignStmt{Lhs: x.Lhs, TokPos: x.TokPos, Tok: token.ASSIGN, Rhs: []ast.Expr{e}}
}
