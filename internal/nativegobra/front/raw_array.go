package front

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
)

const maxRawArray = 8

func rawArraySyntax(a *ast.ArrayType) bool {
	lenExpr, ok := a.Len.(*ast.BasicLit)
	item, scalar := a.Elt.(*ast.Ident)
	return ok && lenExpr.Kind == token.INT && scalar && gobraScalarType(item.Name, true) && item.Name != "bool"
}

// Arrays are by-value here. One independent binding for each entry cell
// represents all possible arrays, not a test suite or a representative index.
// Any non-read use (copy/indirect call, mutation, slicing) still fails closed.
func (l *lowerer) arrayInput(v *types.Var) ([]*Expr, bool) {
	a, ok := v.Type().(*types.Array)
	if !ok || a.Len() < 1 || a.Len() > maxRawArray {
		return nil, false
	}
	s, ok := scalarWidth(a.Elem(), l.intWidth)
	if !ok || s.width == 0 {
		return nil, false
	}
	values := make([]*Expr, int(a.Len()))
	for i := range values {
		values[i] = term("var", s)
		values[i].Name = fmt.Sprintf("%s[%d]", v.Name(), i)
		values[i].MathInt = l.mathematical
	}
	if l.arrays == nil {
		l.arrays = make(map[types.Object][]*Expr)
	}
	l.arrays[v] = values
	return values, true
}

func (ev evaluation) indexArrayInput(x *ast.IndexExpr, path *Expr) (*Expr, error) {
	id, ok := ast.Unparen(x.X).(*ast.Ident)
	if !ok || !ev.rawChecked || ev.record == nil {
		return nil, unsupported(ev.position(x.Pos()), "indexed access requires a checked array parameter")
	}
	values := ev.arrays[ev.info.Uses[id]]
	i := ev.info.Types[x.Index].Value
	if len(values) == 0 || i == nil || i.Kind() != constant.Int {
		return nil, unsupported(ev.position(x.Pos()), "raw array access requires a fixed constant index into an input array")
	}
	n, ok := constant.Int64Val(i)
	if err := validateConst(ev.info, x.Index); err != nil || !ok || n < 0 || n >= int64(len(values)) {
		return nil, unsupported(ev.position(x.Index.Pos()), "raw array index is not a supported in-range integer constant")
	}
	index, limit := term("const", shape{width: 64, signed: true}), term("const", shape{width: 64, signed: true})
	index.Bits, limit.Bits = uint64(n), uint64(len(values))
	if err := ev.record(path, Goal{Condition: boolean("lt", index, limit), Position: ev.position(x.Pos()), Reason: "raw array index bounds"}); err != nil {
		return nil, err
	}
	return values[n], nil
}
