package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// sliceObject is one array: a shared local of known size, or the array behind
// the slice parameter, whose size is unknown (-1).
type sliceObject struct{ size int64 }

type sliceView struct {
	obj *sliceObject
	off int64
	len sliceInt
}

// sliceHeap is the contents of each array and the permission held to it: one
// flag per cell, or one for the whole of the slice parameter.
type sliceHeap struct {
	arr  map[*sliceObject]*sliceArray
	held map[*sliceObject][]bool
}

func (h sliceHeap) clone() sliceHeap {
	out := sliceHeap{maps.Clone(h.arr), make(map[*sliceObject][]bool, len(h.held))}
	for o, x := range h.held {
		out.held[o] = slices.Clone(x)
	}
	return out
}

// readable is the condition for permission to cell e of v.
func (h sliceHeap) readable(v sliceView, e sliceInt) sliceBool {
	in := sliceAll(sliceRel("ge", e, sliceNum(0)), sliceRel("lt", e, v.len))
	if v.obj.size < 0 {
		if !h.held[v.obj][0] {
			return sliceFalse
		}
		return in
	}
	for i, held := range h.held[v.obj] {
		if !held {
			in = sliceAll(in, sliceRel("ne", e.add(v.off), sliceNum(int64(i))))
		}
	}
	return in
}

// whole is the condition for permission to every cell of v, at an arbitrary k.
func (h sliceHeap) whole(v sliceView, k sliceInt) sliceBool {
	if v.obj.size < 0 && h.held[v.obj][0] {
		return sliceTrue
	}
	if n, ok := v.len.known(); ok && v.obj.size >= 0 {
		for i := v.off; i < v.off+n; i++ {
			if !h.held[v.obj][i] {
				return sliceFalse
			}
		}
		return sliceTrue
	}
	return sliceImplies(sliceAll(sliceRel("ge", k, sliceNum(0)), sliceRel("lt", k, v.len)), h.readable(v, k))
}

// set marks every cell of v as held or not.
func (h sliceHeap) set(v sliceView, held bool) {
	if v.obj.size < 0 {
		h.held[v.obj][0] = held
		return
	}
	n, _ := v.len.known()
	for i := v.off; i < v.off+n; i++ {
		h.held[v.obj][i] = held
	}
}

// sliceEnv is what one expression may mention. Each read adds the condition it
// needs to need, under what the expression has already established.
type sliceEnv struct {
	terms  *sliceTerms
	ints   map[string]sliceInt
	views  map[string]sliceView
	now    sliceHeap
	old    *sliceHeap // nil where old is not allowed
	noRead bool
	under  sliceBool
	need   []sliceBool
}

func (e *sliceEnv) read(h sliceHeap, v sliceView, at sliceInt) (sliceInt, error) {
	if e.noRead {
		return sliceInt{}, fmt.Errorf("a slice element is unsupported here")
	}
	e.need = append(e.need, sliceImplies(e.under, h.readable(v, at)))
	return e.terms.read(h.arr[v.obj], at.add(v.off)), nil
}

func (e *sliceEnv) view(x ast.Expr) (sliceView, error) {
	switch x := ast.Unparen(x).(type) {
	case *ast.Ident:
		if v, ok := e.views[x.Name]; ok {
			return v, nil
		}
	case *ast.SliceExpr:
		id, ok := ast.Unparen(x.X).(*ast.Ident)
		if !ok || x.Slice3 {
			break
		}
		v, ok := e.views[id.Name]
		n, fixed := v.len.known()
		if !ok || !fixed || v.obj.size < 0 {
			break
		}
		lo, hi := int64(0), n
		if x.Low != nil {
			if lo, ok = initializerIntLiteral(x.Low); !ok {
				break
			}
		}
		if x.High != nil {
			if hi, ok = initializerIntLiteral(x.High); !ok {
				break
			}
		}
		if lo < 0 || lo > hi || hi > n {
			return sliceView{}, fmt.Errorf("slice bounds are outside the array")
		}
		return sliceView{v.obj, v.off + lo, sliceNum(hi - lo)}, nil
	}
	return sliceView{}, fmt.Errorf("only a slice parameter, a shared array, or one cut at constants is supported")
}

func (e *sliceEnv) int(x ast.Expr) (sliceInt, error) {
	switch x := ast.Unparen(x).(type) {
	case *ast.BasicLit:
		if n, ok := initializerIntLiteral(x); ok && len(x.Value) <= 9 {
			return sliceNum(n), nil
		}
	case *ast.Ident:
		if v, ok := e.ints[x.Name]; ok {
			return v, nil
		}
		return sliceInt{}, fmt.Errorf("undefined or unsupported integer %q", x.Name)
	case *ast.UnaryExpr:
		if x.Op == token.SUB {
			v, err := e.int(x.X)
			return sliceNum(0).minus(v), err
		}
	case *ast.BinaryExpr:
		if x.Op != token.ADD && x.Op != token.SUB {
			break
		}
		a, err := e.int(x.X)
		if err != nil {
			return a, err
		}
		b, err := e.int(x.Y)
		if err != nil {
			return b, err
		}
		if x.Op == token.ADD {
			return a.plus(b, 1), nil
		}
		return a.minus(b), nil
	case *ast.IndexExpr:
		return e.element(e.now, x)
	case *ast.CallExpr:
		id, ok := x.Fun.(*ast.Ident)
		if !ok || len(x.Args) != 1 || x.Ellipsis.IsValid() {
			break
		}
		if id.Name == "len" {
			v, err := e.view(x.Args[0])
			return v.len, err
		}
		if idx, ok := ast.Unparen(x.Args[0]).(*ast.IndexExpr); ok && id.Name == "old" && e.old != nil {
			return e.element(*e.old, idx)
		}
	}
	return sliceInt{}, fmt.Errorf("unsupported integer expression")
}

func (e *sliceEnv) element(h sliceHeap, x *ast.IndexExpr) (sliceInt, error) {
	v, err := e.view(x.X)
	if err != nil {
		return sliceInt{}, err
	}
	at, err := e.int(x.Index)
	if err != nil {
		return at, err
	}
	return e.read(h, v, at)
}

// array reads a whole array value, for equality.
func (e *sliceEnv) array(x ast.Expr) ([]sliceInt, bool, error) {
	switch x := ast.Unparen(x).(type) {
	case *ast.Ident:
		v, ok := e.views[x.Name]
		if !ok || v.obj.size < 0 {
			return nil, false, nil
		}
		out := make([]sliceInt, v.obj.size)
		for i := range out {
			c, err := e.read(e.now, v, sliceNum(int64(i)))
			if err != nil {
				return nil, true, err
			}
			out[i] = c
		}
		return out, true, nil
	case *ast.CompositeLit:
		cells, err := e.literal(x)
		return cells, true, err
	}
	return nil, false, nil
}

func (e *sliceEnv) literal(x *ast.CompositeLit) ([]sliceInt, error) {
	t, ok := x.Type.(*ast.ArrayType)
	if !ok || t.Len == nil || !identNamed(t.Elt, "int") {
		return nil, fmt.Errorf("only [N]int literals are supported")
	}
	n, ok := initializerIntLiteral(t.Len)
	if !ok || n < 1 || n > maxRawArray || int64(len(x.Elts)) != n {
		return nil, fmt.Errorf("an array literal needs one element per index, at most %d", maxRawArray)
	}
	out := make([]sliceInt, n)
	for i, el := range x.Elts {
		v, err := e.int(el)
		if err != nil {
			return nil, err
		}
		out[i] = v
	}
	return out, nil
}

func (e *sliceEnv) bool(x ast.Expr) (sliceBool, error) {
	switch x := ast.Unparen(x).(type) {
	case *ast.Ident:
		if x.Name == "true" || x.Name == "false" {
			return sliceBool{op: x.Name}, nil
		}
	case *ast.UnaryExpr:
		if x.Op == token.NOT {
			v, err := e.bool(x.X)
			return sliceNot(v), err
		}
	case *ast.BinaryExpr:
		if x.Op == token.LAND || x.Op == token.LOR {
			a, err := e.bool(x.X)
			if err != nil {
				return a, err
			}
			under := e.under
			if e.under = sliceAll(under, a); x.Op == token.LOR {
				e.under = sliceAll(under, sliceNot(a))
			}
			b, err := e.bool(x.Y)
			e.under = under
			if x.Op == token.LOR {
				return sliceAny(a, b), err
			}
			return sliceAll(a, b), err
		}
		op := binaryOps[x.Op]
		if !slices.Contains([]string{"eq", "ne", "lt", "le", "gt", "ge"}, op) {
			break
		}
		if op == "eq" || op == "ne" {
			a, isArray, err := e.array(x.X)
			if err != nil {
				return sliceFalse, err
			}
			b, both, err := e.array(x.Y)
			if err != nil {
				return sliceFalse, err
			}
			if isArray || both {
				if len(a) != len(b) {
					return sliceFalse, fmt.Errorf("array equality needs two arrays of one type")
				}
				same := sliceTrue
				for i := range a {
					same = sliceAll(same, sliceRel("eq", a[i], b[i]))
				}
				if op == "ne" {
					same = sliceNot(same)
				}
				return same, nil
			}
		}
		a, err := e.int(x.X)
		if err != nil {
			return sliceFalse, err
		}
		b, err := e.int(x.Y)
		return sliceRel(op, a, b), err
	}
	return sliceFalse, fmt.Errorf("unsupported condition")
}

// quantified evaluates a clause body and guard at index k.
func (e sliceEnv) quantified(q sliceClause, k sliceInt) (guard, body, need sliceBool, err error) {
	e.ints = maps.Clone(e.ints)
	e.ints[q.bound] = k
	e.under, e.need, e.noRead = sliceTrue, nil, true
	if guard, err = e.bool(q.guard); err != nil {
		return
	}
	e.noRead, e.under = false, guard
	body, err = e.bool(q.body)
	return guard, body, sliceAll(e.need...), err
}

// ownership recognizes exactly `forall k int :: 0 <= k && k < len(s) ==>
// acc(&s[k])`: full permission to all of s.
func (e sliceEnv) ownership(q sliceClause) (view sliceView, is bool, err error) {
	call, ok := ast.Unparen(q.body).(*ast.CallExpr)
	if !ok || !identNamed(call.Fun, "acc") {
		return view, false, nil
	}
	bad := fmt.Errorf("only `forall k int :: 0 <= k && k < len(s) ==> acc(&s[k])` is supported")
	if q.guard == nil || len(call.Args) != 1 {
		return view, true, bad
	}
	ref, ok := ast.Unparen(call.Args[0]).(*ast.UnaryExpr)
	if !ok || ref.Op != token.AND {
		return view, true, bad
	}
	idx, ok := ast.Unparen(ref.X).(*ast.IndexExpr)
	if !ok || !identNamed(ast.Unparen(idx.Index), q.bound) || q.bound == "" {
		return view, true, bad
	}
	if view, err = e.view(idx.X); err != nil {
		return view, true, err
	}
	k := sliceAtom("(bound)")
	e.ints = maps.Clone(e.ints)
	e.ints[q.bound], e.noRead, e.under = k, true, sliceTrue
	guard, err := e.bool(q.guard)
	if err != nil {
		return view, true, err
	}
	low, high := sliceRel("ge", k, sliceNum(0)), sliceRel("lt", k, view.len)
	if high.op != "le" || guard.op != "and" || len(guard.args) != 2 {
		return view, true, bad
	}
	has := func(w sliceBool) bool {
		return slices.ContainsFunc(guard.args, func(g sliceBool) bool { return g.op == w.op && g.x.String() == w.x.String() })
	}
	if !has(low) || !has(high) {
		return view, true, bad
	}
	return view, true, nil
}
