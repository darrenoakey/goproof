package front

import (
	"go/ast"
	"go/token"
	"math/big"
	"slices"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Lowering of struct and array values, lane types: literals, fields, elements, equality,
// length, and assignment to a part. The values are in raw_ty_lower_value.go.
// Not compiled.
//
// The key sel:struct or index:array also comes for a place in memory whose base is a
// struct or an array, such as p.in.a. That is a cell and heap's: tyMemory hands the
// whole expression or statement to what heap has registered for mem:sel and mem:index.

func init() {
	same := map[string]func(*jumpRun, ast.Expr, jumpState) any{
		"lit:struct":             tyStructValue,
		"lit:array":              tyArrayValue,
		"sel:struct":             tyPartValue,
		"index:array":            tyPartValue,
		"call:len:array":         tyLengthValue,
		"call:cap:array":         tyLengthValue,
		"call:conversion:struct": tyConversionValue,
		"call:conversion:array":  tyConversionValue,
	}
	for _, op := range []string{"==", "!=", "===", "!=="} {
		for _, kind := range []string{"struct", "array"} {
			same["bin:"+op+":"+kind] = tyEqualValue
		}
	}
	feAddLowering("types", feLowering{
		Values: same,
		Stmts: map[string]func(*jumpRun, ast.Stmt, jumpState, func(jumpState)){
			"assign:sel:struct":  tyAssign,
			"assign:index:array": tyAssign,
		},
		Fresh: map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){
			"struct": tyFreshStruct,
			"array":  tyFreshArray,
		},
		Zero: map[string]func(*jumpRun, *feType) any{
			"struct": tyZeroStruct,
			"array":  tyZeroArray,
		},
	})
}

// tyRefuse stops the run and gives no value.
func tyRefuse(r *jumpRun, at token.Pos, format string, a ...any) any {
	r.stop(unsupported(r.at(at), format, a...))
	return nil
}

// tyChecker is the checker of the file. The keys above come from feLowered only.
func tyChecker(r *jumpRun) feLowered {
	l, _ := r.lowering.(feLowered)
	return l
}

// tyInto is the value of e for a place of type to.
func tyInto(r *jumpRun, e ast.Expr, to *feType, s jumpState) any {
	l, v := tyChecker(r), r.value(e, s)
	if r.err == nil && !l.fits(e, to) {
		v = r.converted(v, l.c.typeOf(e), to, e.Pos())
	}
	return v
}

// ---- literals

// tyStructValue is T{..}. What is not given is zero (structLitLikeArguments,
// Desugar.scala).
func tyStructValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.CompositeLit)
	t := feTypeOf(r, x)
	fields := feUnder(feSingle(t)).Fields
	out := tyStruct{t: t, parts: make([]any, len(fields))}
	for i, el := range x.Elts {
		value := el
		if kv, keyed := el.(*ast.KeyValueExpr); keyed {
			id, name := kv.Key.(*ast.Ident)
			if !name {
				return tyRefuse(r, el.Pos(), "a key that is not the name of a field")
			}
			i, value = tyFieldIndex(fields, id.Name), kv.Value
		}
		if i < 0 || i >= len(fields) || out.parts[i] != nil {
			return tyRefuse(r, el.Pos(), "an element without a field of its own")
		}
		if out.parts[i] = tyInto(r, value, fields[i].Type, s); r.err != nil {
			return nil
		}
	}
	for i, f := range fields {
		if out.parts[i] == nil {
			if out.parts[i] = tyZeroOf(r, f.Type); r.err != nil {
				return nil
			}
		}
	}
	return out
}

// tyFieldIndex is the place of a field in a struct, or -1.
func tyFieldIndex(fields []feFieldType, name string) int {
	return slices.IndexFunc(fields, func(f feFieldType) bool { return f.Name == name })
}

// tyArrayValue is [n]T{..}. An element without a key has its position in the literal as
// its index in Gobra (keyElementIndices, Assignability.scala:347-354), and one more than
// the element before it in Go. Where they differ the literal is refused.
func tyArrayValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.CompositeLit)
	t := feTypeOf(r, x)
	n, ok := tyLength(t)
	if !ok {
		return tyRefuse(r, x.Pos(), "a literal of %s, which is too large", t)
	}
	elem := feUnder(feSingle(t)).Elem
	elems := make([]any, n)
	next := 0 // the index in Go
	for i, el := range x.Elts {
		at, value := i, el
		if kv, keyed := el.(*ast.KeyValueExpr); keyed {
			k := feConstOf(r, kv.Key)
			if k == nil || k.Sign() < 0 || k.Cmp(big.NewInt(int64(n))) >= 0 {
				return tyRefuse(r, el.Pos(), "a key that is no index of the array")
			}
			at, value = int(k.Int64()), kv.Value
		} else if at != next {
			return tyRefuse(r, el.Pos(), "an element after one with a key, where Gobra and Go differ")
		}
		if at >= n || elems[at] != nil {
			return tyRefuse(r, el.Pos(), "an element without an index of its own")
		}
		if elems[at], next = tyInto(r, value, elem, s), at+1; r.err != nil {
			return nil
		}
	}
	var zero any
	for i := range elems {
		if elems[i] != nil {
			continue
		}
		if zero == nil {
			if zero = tyZeroOf(r, elem); r.err != nil {
				return nil
			}
		}
		elems[i] = zero
	}
	v, ok := tyColumns(r, t, elems, x.Pos())
	if !ok {
		return nil
	}
	return v
}

// ---- reading a part

// tyMemory is the key of a place in memory, mem:sel or mem:index, or "" for a part of a
// value. ok is false if it is neither to this lane, and the run is then stopped: a field
// behind an embedded pointer.
func tyMemory(r *jumpRun, e ast.Expr) (key string, ok bool) {
	c := tyChecker(r).c
	if !c.shared(e) {
		return "", true
	}
	if x, sel := e.(*ast.SelectorExpr); sel {
		if c.throughPointer(c.typeOf(x.X), x.Sel.Name) {
			tyRefuse(r, e.Pos(), "a field of an embedded pointer")
			return "", false
		}
		return "mem:sel", true
	}
	return "mem:index", true
}

// tyPartValue is x.f and a[i].
func tyPartValue(r *jumpRun, e ast.Expr, s jumpState) any {
	v, _ := tyPart(r, e, s)
	return v
}

// tyPart is the value of e, and s with what reading it has shown: that each index is in
// range. So an assignment to a[i].f asks for the bounds of i once.
func tyPart(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
	e = feUnparen(e)
	l := tyChecker(r)
	var base ast.Expr
	switch x := e.(type) {
	case *ast.SelectorExpr:
		if l.c.kindOf(l.c.typeOf(x.X)) == "struct" {
			base = x.X
		}
	case *ast.IndexExpr:
		if l.c.kindOf(l.c.typeOf(x.X)) == "array" {
			base = x.X
		}
	}
	if base == nil {
		return r.value(e, s), s
	}
	switch key, ok := tyMemory(r, e); {
	case !ok:
		return nil, s
	case key != "":
		f := feLowerings.Values[key]
		if f == nil {
			return tyRefuse(r, e.Pos(), "a part of a struct or array in memory"), s
		}
		return f(r, e, s), s
	}
	v, s := tyPart(r, base, s)
	if r.err != nil {
		return nil, s
	}
	if x, sel := e.(*ast.SelectorExpr); sel {
		path, ok := tyPath(r, x)
		if !ok {
			return nil, s
		}
		for _, i := range path {
			in, ok := v.(tyStruct)
			if !ok || i >= len(in.parts) {
				return tyRefuse(r, x.Pos(), "a field of a struct in a form of its own"), s
			}
			v = in.parts[i]
		}
		return v, s
	}
	x := e.(*ast.IndexExpr)
	a, ok := v.(tyArray)
	if !ok {
		return tyRefuse(r, x.Pos(), "an element of an array in a form of its own"), s
	}
	i := tyIndexOf(r, x.Index, s)
	if s = tyInRange(r, i, a.t, x.Index, s); r.err != nil {
		return nil, s
	}
	return a.at(r, i), s
}

// tyPath is the indices of the fields that x.f goes through, those of embedded structs
// first.
func tyPath(r *jumpRun, x *ast.SelectorExpr) (path []int, ok bool) {
	c := tyChecker(r).c
	if n := c.uses[x.Sel]; n == nil || n.kind != "field" {
		tyRefuse(r, x.Pos(), "a method as a value")
		return nil, false
	}
	t := c.typeOf(x.X)
	names := []string{x.Sel.Name}
	if tyFieldIndex(feUnder(feSingle(t)).Fields, x.Sel.Name) < 0 {
		chains := tyChains(t, tyHasField(x.Sel.Name))
		if len(chains) != 1 {
			tyRefuse(r, x.Pos(), "a field that is not found through one chain of embedded structs")
			return nil, false
		}
		names = nil
		for _, f := range chains[0] {
			names = append(names, f.Name)
		}
		names = append(names, x.Sel.Name)
	}
	for _, name := range names {
		u := feUnder(feSingle(t))
		i := -1
		if u != nil && u.Kind == "struct" {
			i = tyFieldIndex(u.Fields, name)
		}
		if i < 0 {
			tyRefuse(r, x.Pos(), "a field behind an embedded pointer")
			return nil, false
		}
		path, t = append(path, i), u.Fields[i].Type
	}
	return path, true
}

// tyIndexOf is the value of an index. A constant may be of any integer type.
func tyIndexOf(r *jumpRun, e ast.Expr, s jumpState) sliceInt {
	if n := feConstOf(r, e); n != nil {
		return sliceInt{c: new(big.Int).Set(n)}
	}
	return r.int(e, s)
}

// tyInRange asks for 0 <= i and then i < n: an exclusive array is a sequence, so
// Gobra reports what it does for one (array-index-fail7).
func tyInRange(r *jumpRun, i sliceInt, t *feType, index ast.Expr, s jumpState) jumpState {
	n := sliceInt{c: new(big.Int).Set(feUnder(feSingle(t)).Len)}
	for _, q := range []struct {
		goal sliceBool
		why  string
	}{
		{sliceRel("ge", i, sliceNum(0)), "seq_index_negative_error"},
		{sliceRel("lt", i, n), "seq_index_exceeds_length_error"},
	} {
		known := func(f sliceBool) bool { return feSameLinear(f, q.goal) }
		if r.err == nil && q.goal.op != "true" && !slices.ContainsFunc(s.facts, known) {
			// After a failed bound the path is over; the point is recorded and decides.
			s, _ = r.defined(s, q.goal, q.why, r.at(index.Pos()))
		}
	}
	return s
}

// at is the element at i, which is in range.
func (v tyArray) at(r *jumpRun, i sliceInt) any {
	var ts []*logic.Term
	for _, c := range v.cols {
		if n, known := i.known(); known && c.Op() == logic.OpSeqLit && 0 <= n && n < int64(len(c.Args())) {
			ts = append(ts, c.Args()[n])
			continue
		}
		ts = append(ts, r.logic().SeqAt(c, r.intTerm(i)))
	}
	out, _ := tyBuilt(r, feUnder(feSingle(v.t)).Elem, ts)
	return out
}

// put is the array with the element at i replaced. i is in range.
func (v tyArray) put(r *jumpRun, i sliceInt, elem any, at token.Pos) any {
	ts, ok := tyFlat(r, elem)
	if !ok || len(ts) != len(v.cols) {
		return tyRefuse(r, at, "an element of an array in a form of its own")
	}
	out := tyArray{t: v.t}
	for k, c := range v.cols {
		out.cols = append(out.cols, r.logic().SeqUpdate(c, r.intTerm(i), ts[k]))
	}
	return out
}

// ---- operators

// tyEqualValue is ==, !=, === and !== on two structs or two arrays.
func tyEqualValue(r *jumpRun, e ast.Expr, s jumpState) any {
	var a, b ast.Expr
	op := ""
	switch x := feUnparen(e).(type) {
	case *ast.BinaryExpr:
		a, b, op = x.X, x.Y, x.Op.String()
	case *feForm:
		a, b, op = x.Args[0], x.Args[1], x.Op
	}
	t := feTypeOf(r, a)
	if !feSameForm(t, feTypeOf(r, b)) {
		return tyRefuse(r, e.Pos(), "a comparison of %s with %s", t, feTypeOf(r, b))
	}
	if c := tyChecker(r).c; heapHasArray(t) && (c.shared(a) || c.shared(b)) {
		// Gobra compares the elements in memory (copyArray, ArrayEncoding.scala:420-446), so
		// a missing permission is an error of the statement and not of a load (P19).
		return tyRefuse(r, e.Pos(), "a comparison of %s in memory", t)
	}
	x := r.value(a, s)
	y := r.value(b, s)
	if r.err != nil {
		return sliceFalse
	}
	same := tyEqual(r, x, y, t, op == "===" || op == "!==", e.Pos())
	if op == "!=" || op == "!==" {
		return sliceNot(same)
	}
	return same
}

// tyLengthValue is len(a) and cap(a), the length in the type. The operand is evaluated
// too, since Gobra asks for its indices to be in range. Of an array in memory it needs
// only the reference, which a variable declared with @ and its fields have.
func tyLengthValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.CallExpr)
	a, c := feUnparen(x.Args[0]), tyChecker(r).c
	if c.shared(a) {
		base := a
		for {
			sel, ok := base.(*ast.SelectorExpr)
			if !ok {
				break
			}
			base = feUnparen(sel.X)
		}
		if _, name := base.(*ast.Ident); !name || c.memory(a) == "" {
			return tyRefuse(r, a.Pos(), "the length of an array in memory behind a pointer or an index")
		}
	} else if r.value(a, s); r.err != nil {
		return sliceNum(0)
	}
	return sliceInt{c: new(big.Int).Set(feUnder(feSingle(c.typeOf(a))).Len)}
}

// tyConversionValue is T(v) for two types of the same form, which changes nothing.
func tyConversionValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x := feUnparen(e).(*ast.CallExpr)
	if len(x.Args) != 1 || !feSameForm(feTypeOf(r, x.Args[0]), feTypeOf(r, x)) {
		return tyRefuse(r, e.Pos(), "a conversion to %s", feTypeOf(r, x))
	}
	return r.value(x.Args[0], s)
}

// ---- assignment to a part

// tyAssign is x.f = v and a[i] = v, at any depth, with += and -= on integers and with ++
// and --. As in Gobra the variable gets a new value, in which only that part differs
// (StructEncoding.scala:105-106, ArrayEncoding.scala:104-106).
func tyAssign(r *jumpRun, st ast.Stmt, s jumpState, next func(jumpState)) {
	r.site = "assignment_error"
	var place, value ast.Expr
	sign := int64(0)
	switch x := st.(type) {
	case *ast.AssignStmt:
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			tyRefuse(r, st.Pos(), "an assignment of several values")
			return
		}
		place, value = feUnparen(x.Lhs[0]), x.Rhs[0]
		switch x.Tok {
		case token.ASSIGN:
		case token.ADD_ASSIGN:
			sign = 1
		case token.SUB_ASSIGN:
			sign = -1
		default:
			tyRefuse(r, st.Pos(), "unsupported operator %s", x.Tok)
			return
		}
	case *ast.IncDecStmt:
		place, sign = feUnparen(x.X), 1
		if x.Tok == token.DEC {
			sign = -1
		}
	default:
		tyRefuse(r, st.Pos(), "an assignment in a form of its own")
		return
	}
	switch key, ok := tyMemory(r, place); {
	case !ok:
		return
	case key != "":
		f := feLowerings.Stmts["assign:"+key]
		if f == nil {
			tyRefuse(r, st.Pos(), "an assignment to a part of a struct or array in memory")
			return
		}
		f(r, st, s, next)
		return
	}
	to := feTypeOf(r, place)
	if sign != 0 && feScalar(to) != "int" {
		tyRefuse(r, st.Pos(), "+= or -= on a part of type %s", to)
		return
	}
	// With +=, old is the part before the assignment.
	name, v, s := tyReplaced(r, place, s, func(old any, s jumpState) any {
		switch {
		case sign == 0:
			return tyInto(r, value, to, s)
		case value == nil:
			return old.(sliceInt).add(sign)
		}
		return old.(sliceInt).plus(r.int(value, s), sign)
	})
	if r.err != nil {
		return
	}
	if s, ok := r.set(s, name, v, st.Pos()); ok {
		next(s)
	}
}

// tyReplaced is the variable in which the place e is, and its value with that part
// replaced by what give makes of the old one. The indices of outer elements are
// evaluated and checked before those of inner ones, and the new value after them all.
func tyReplaced(r *jumpRun, e ast.Expr, s jumpState, give func(old any, s jumpState) any) (name string, v any, out jumpState) {
	e = feUnparen(e)
	l := tyChecker(r)
	switch x := e.(type) {
	case *ast.Ident:
		old := r.value(x, s)
		if r.err != nil {
			return "", nil, s
		}
		return x.Name, give(old, s), s
	case *ast.SelectorExpr:
		if l.c.kindOf(l.c.typeOf(x.X)) != "struct" {
			break
		}
		path, ok := tyPath(r, x)
		if !ok {
			return "", nil, s
		}
		return tyReplaced(r, x.X, s, func(old any, s jumpState) any {
			return tyWith(r, old, path, x.Pos(), func(old any) any { return give(old, s) })
		})
	case *ast.IndexExpr:
		if l.c.kindOf(l.c.typeOf(x.X)) != "array" {
			break
		}
		return tyReplaced(r, x.X, s, func(old any, s jumpState) any {
			a, ok := old.(tyArray)
			if !ok {
				return tyRefuse(r, x.Pos(), "an element of an array in a form of its own")
			}
			i := tyIndexOf(r, x.Index, s)
			if s = tyInRange(r, i, a.t, x.Index, s); r.err != nil {
				return nil
			}
			elem := give(a.at(r, i), s)
			if r.err != nil {
				return nil
			}
			return a.put(r, i, elem, x.Pos())
		})
	}
	return "", tyRefuse(r, e.Pos(), "an assignment to a part of something that is not a variable"), s
}

// tyWith is the struct v with the part at path replaced.
func tyWith(r *jumpRun, v any, path []int, at token.Pos, give func(old any) any) any {
	if len(path) == 0 {
		return give(v)
	}
	in, ok := v.(tyStruct)
	if !ok || path[0] >= len(in.parts) {
		return tyRefuse(r, at, "a field of a struct in a form of its own")
	}
	part := tyWith(r, in.parts[path[0]], path[1:], at, give)
	if r.err != nil {
		return nil
	}
	parts := slices.Clone(in.parts)
	parts[path[0]] = part
	return tyStruct{in.t, parts}
}
