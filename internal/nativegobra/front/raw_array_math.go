package front

import (
	"go/ast"
	"go/token"
	"go/types"
)

func hasRawArrayType(ts []rawToken) bool {
	for i := 0; i+3 < len(ts); i++ {
		if ts[i].tok == token.LBRACK && ts[i+1].tok == token.INT && ts[i+2].tok == token.RBRACK && ts[i+3].tok == token.IDENT && ts[i+3].lit == "int" {
			return true
		}
	}
	return false
}

// The mathematical array lane is strictly read-only and first-order. A
// local initialized by a read may be unused in raw Gobra. Let the compiler
// see a read of exactly that binding (not an error filter); restore before
// proof lowering. The original RHS and its definedness goal always remain.
func prepareRawArrayMath(fset *token.FileSet, file *ast.File) (func(), error) {
	saved := map[*ast.BlockStmt][]ast.Stmt{}
	undo := func() {
		for block, list := range saved {
			block.List = list
		}
	}
	pos := func(p token.Pos) token.Position { return fset.PositionFor(p, false) }
	for _, d := range file.Decls {
		fn, ok := d.(*ast.FuncDecl)
		if !ok || fn.Recv != nil || fn.Body == nil {
			return undo, unsupported(pos(d.Pos()), "raw mathematical arrays require ordinary body-bearing functions")
		}
		for _, f := range fn.Type.Params.List {
			switch t := f.Type.(type) {
			case *ast.Ident:
				if t.Name == "int" || t.Name == "bool" {
					continue
				}
			case *ast.ArrayType:
				if elem, ok := t.Elt.(*ast.Ident); ok && elem.Name == "int" && rawArraySyntax(t) {
					continue
				}
			}
			return undo, unsupported(pos(f.Pos()), "mathematical array parameters must be int, bool, or fixed int arrays")
		}
		if fn.Type.Results != nil {
			for _, f := range fn.Type.Results.List {
				id, ok := f.Type.(*ast.Ident)
				if !ok || id.Name != "int" && id.Name != "bool" {
					return undo, unsupported(pos(f.Pos()), "mathematical array read results must be scalar int or bool")
				}
			}
		}
		var err error
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			if err != nil {
				return false
			}
			switch x := n.(type) {
			case *ast.CallExpr:
				if !rawFixedArrayLenSyntax(x) {
					err = unsupported(pos(x.Pos()), "effectful constructs are unsupported in raw mathematical array reads")
				}
			case *ast.ForStmt, *ast.DeferStmt, *ast.SelectorExpr:
				err = unsupported(pos(n.Pos()), "effectful constructs are unsupported in raw mathematical array reads")
			case *ast.ArrayType:
				item, ok := x.Elt.(*ast.Ident)
				if !ok || item.Name != "int" || !rawArraySyntax(x) {
					err = unsupported(pos(n.Pos()), "only fixed int array values are supported in raw mathematical mode")
				}
			case *ast.BlockStmt:
				var list []ast.Stmt
				for _, st := range x.List {
					list = append(list, st)
					a, ok := st.(*ast.AssignStmt)
					if !ok || a.Tok != token.DEFINE || len(a.Lhs) != 1 || len(a.Rhs) != 1 {
						continue
					}
					if _, ok := ast.Unparen(a.Rhs[0]).(*ast.IndexExpr); !ok {
						continue
					}
					id, ok := a.Lhs[0].(*ast.Ident)
					if ok && id.Name != "_" {
						list = append(list, &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{Name: "_", NamePos: a.End()}}, Tok: token.ASSIGN, TokPos: a.End(), Rhs: []ast.Expr{&ast.Ident{Name: id.Name, NamePos: a.End()}}})
					}
				}
				if len(list) > len(x.List) {
					saved[x], x.List = x.List, list
				}
			}
			return err == nil
		})
		if err != nil {
			return undo, err
		}
	}
	return undo, nil
}

func (ev evaluation) indexMathematicalArray(x *ast.IndexExpr, path *Expr) (*Expr, error) {
	if ev.record == nil {
		return nil, unsupported(ev.position(x.Pos()), "raw symbolic index requires a checked executable read site")
	}
	arr, ok := ev.info.TypeOf(x.X).(*types.Array)
	if !ok || arr.Len() < 1 || arr.Len() > maxRawArray || arr.Elem() != types.Typ[types.Int] {
		return nil, unsupported(ev.position(x.Pos()), "raw symbolic read requires a fixed int array of length 1 to 8")
	}
	var cells []*Expr
	switch a := ast.Unparen(x.X).(type) {
	case *ast.Ident:
		cells = ev.arrays[ev.info.Uses[a]]
	case *ast.CompositeLit:
		if len(a.Elts) != int(arr.Len()) {
			return nil, unsupported(ev.position(a.Pos()), "raw array literal requires every positional element")
		}
		for _, el := range a.Elts {
			if _, keyed := el.(*ast.KeyValueExpr); keyed {
				return nil, unsupported(ev.position(el.Pos()), "keyed raw array literal is unsupported")
			}
			v, err := ev.expr(el, path)
			if err != nil {
				return nil, err
			}
			if v.Width != ev.intWidth || !v.Signed {
				return nil, unsupported(ev.position(el.Pos()), "raw array element must be int")
			}
			cells = append(cells, v)
		}
	}
	if len(cells) != int(arr.Len()) {
		return nil, unsupported(ev.position(x.Pos()), "raw symbolic read requires an input array or a full literal")
	}
	i, err := ev.expr(x.Index, path)
	if err != nil {
		return nil, err
	}
	if i.Width != ev.intWidth || !i.Signed || ev.info.TypeOf(x.Index) != types.Typ[types.Int] {
		return nil, unsupported(ev.position(x.Index.Pos()), "raw symbolic array index must be int")
	}
	zero := term("const", i.shape())
	length := term("const", i.shape())
	length.Bits = uint64(len(cells))
	prefix := "raw array read"
	if ev.assignmentIndex {
		prefix = "raw array assignment"
	}
	for _, g := range []Goal{
		{Condition: boolean("ge", i, zero), Position: ev.position(x.Pos()), Reason: prefix + ": negative index"},
		{Condition: boolean("lt", i, length), Position: ev.position(x.Pos()), Reason: prefix + ": index exceeds length"},
	} {
		if err := ev.record(path, g); err != nil {
			return nil, err
		}
	}
	v := term("array-select", i.shape(), append([]*Expr{i}, cells...)...)
	v.Exact = true
	return v, nil
}

func rawFixedArrayLenSyntax(x *ast.CallExpr) bool {
	id, ok := x.Fun.(*ast.Ident)
	if !ok || id.Name != "len" || len(x.Args) != 1 || x.Ellipsis.IsValid() {
		return false
	}
	_, ok = ast.Unparen(x.Args[0]).(*ast.Ident)
	return ok
}

// Length of a by-value array parameter is its static type length. Require
// the builtin and the actual input binding; a shadowing function or a
// different len operand cannot introduce effects into a guard.
func (ev evaluation) mathematicalArrayLen(x *ast.CallExpr) (*Expr, error) {
	id := x.Fun.(*ast.Ident)
	a := ast.Unparen(x.Args[0]).(*ast.Ident)
	cells := ev.arrays[ev.info.Uses[a]]
	if ev.info.Uses[id] != types.Universe.Lookup("len") || len(cells) == 0 {
		return nil, unsupported(ev.position(x.Pos()), "raw mathematical len requires the builtin on a fixed array parameter")
	}
	v := term("const", shape{width: ev.intWidth, signed: true})
	v.Bits = uint64(len(cells))
	return v, nil
}
