package front

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Lowering of the collection expressions, lane collections. Written against
// the feLowering registry (raw_fe_lower.go), INTEGRATION.md (terms are
// *logic.Term; a lane's value also gives its term) and solver/API.md. The
// rules and meanings are in docs/parity-lanes/collections/OPERATIONS.md.
// Not compiled.
//
// Keys are those of the typing registry: raw_fe_lower.go looks up stem:kind,
// then stem, the kind being that of the first operand (for a form, Args[0]).
// For `x elem m` the first operand is `x`, so only the stem identifies the
// construct: one handler per stem, which reads its operands' types itself.
// Where the first operand is the collection (a literal, an index, a slice,
// an update, len), the key with the kind is registered too.
//
// What may have no value is recorded before it is used, with Gobra's ids
// (INTEGRATION.md section 6): a sequence index and each update clause carry
// two checks, negative then beyond the length; a dictionary lookup d[k]
// carries the check that k is a key (map_key_not_contained; Viper's
// MapLookup has that condition, review F34). get(none) carries none: Gobra
// reports nothing for it (OPERATIONS.md, Options).

// collMaxLiteral is the longest sequence literal the lowering builds from its
// positions. Gobra chunks a wide gap into emptySequence(n); this lane writes
// the default values out, so a literal above the bound is refused and stays
// undecided rather than rest on a term the solver cannot replay. The widest
// in the corpus is 1001 (seq-literal-simple2 test5).
const collMaxLiteral = 1 << 16

// collValue is a collection, option or dictionary as one term. Two values
// with one term have one key, which is what the executor needs to end a path
// that returns to a state it was in (INTEGRATION.md section 2).
type collValue struct{ t *logic.Term }

func (v collValue) key() string { return "coll:" + v.t.Key() }

// term is the value as a term, for a lane that quantifies over it or uses it
// in a trigger (INTEGRATION.md section 2).
func (v collValue) term(r *jumpRun) *logic.Term { return v.t }

// collFresh gives the variable an arbitrary value of its collection type: at
// a loop head nothing is known about a collection the body writes. Each call
// is a new constant of the value's sort, named after the variable. It states
// nothing about the value: no length, no members.
func (v collValue) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, collValue{r.logic().Fresh(name, v.t.Sort())})
}

// collTerm is the term of a value this lane produced, or nil.
func collTerm(v any) *logic.Term {
	if c, ok := v.(collValue); ok {
		return c.t
	}
	return nil
}

func collKind(t *feType) string {
	c := collOf(t)
	if c == nil {
		return ""
	}
	return c.Kind
}

// collSort is the solver sort of a collection type, or nil for a type that
// needs more than its name, such as a struct: see collSortIn.
func collSort(t *feType) *logic.Sort {
	u := feUnder(t)
	if u == nil {
		return nil
	}
	switch u.Kind {
	case "bool":
		return logic.BoolSort()
	case "int", "untypedint", "int8", "int16", "int32", "int64", "rune",
		"uint", "uint8", "byte", "uint16", "uint32", "uint64", "uintptr":
		// Gobra's integers are mathematical integers in Viper; a bounded Go
		// integer is the same sort (IntEncoding.scala, without --overflow).
		return logic.IntSort()
	case "string":
		return logic.Opaque("string")
	case "perm":
		return logic.RatSort()
	case collSeq:
		return seqOf(u)
	case collSet:
		return setOf(u)
	case collMset:
		return bagOf(u)
	case collOption:
		return optionOf(u)
	case collDict:
		k, v := collSort(u.Key), collSort(u.Elem)
		if k == nil || v == nil {
			return nil
		}
		return logic.DictOf(k, v)
	case "pointer", "gpointer":
		// The reference that the heap lane's pointer is.
		return heapRefSort()
	}
	return nil
}

func seqOf(u *feType) *logic.Sort {
	if e := collSort(u.Elem); e != nil {
		return logic.SeqOf(e)
	}
	return nil
}

func setOf(u *feType) *logic.Sort {
	if e := collSort(u.Elem); e != nil {
		return logic.SetOf(e)
	}
	return nil
}

func bagOf(u *feType) *logic.Sort {
	if e := collSort(u.Elem); e != nil {
		return logic.MultisetOf(e)
	}
	return nil
}

func optionOf(u *feType) *logic.Sort {
	if e := collSort(u.Elem); e != nil {
		return logic.OptionOf(e)
	}
	return nil
}

// ---- operands

// collIntTerm is the term of an integer operand: a sliceInt from the
// executor, or a collection lane integer such as x # m or len(c).
func (r *jumpRun) collIntTerm(v any, at token.Pos) *logic.Term {
	switch x := v.(type) {
	case sliceInt:
		return r.intTerm(x)
	case collValue:
		if x.t.Sort().Equal(logic.IntSort()) {
			return x.t
		}
	}
	r.stop(unsupported(r.at(at), "an integer was expected"))
	return nil
}

// collOperand is the term of any operand, evaluated through the executor so
// that an integer or Boolean expression keeps its own evaluation.
func (r *jumpRun) collOperand(e ast.Expr, s jumpState) *logic.Term {
	v := r.value(e, s)
	if r.err != nil {
		return nil
	}
	if t := collTerm(v); t != nil {
		return t
	}
	switch x := v.(type) {
	case sliceInt:
		return r.intTerm(x)
	case sliceBool:
		return r.boolTerm(x)
	}
	r.stop(unsupported(r.at(e.Pos()), "an operand of a collection expression is not modelled"))
	return nil
}

// collArray is the value of an array that is not in memory (lane types, tyArray).
// sequence is ex_array_toSeq of it, or nil if its elements are no terms of this lane.
type collArray interface{ sequence() *logic.Term }

// collContainer is the operand that a conversion, elem or # looks into, and the kind
// of its term. An array counts as the sequence of its elements, for all of them
// (ArrayEncoding.scala:200-228). Programs have that only in seq(a): set(a), mset(a),
// x elem a and x # a are type errors (GhostExprTyping.scala:168-181, 226-233).
//
// Only here is an array a sequence. In collOperand, some(a) would become an option of
// a sequence, and its fresh value at a loop head would lose the array's length.
func (r *jumpRun) collContainer(e ast.Expr, s jumpState) (*logic.Term, string) {
	t := collChecked(r, e)
	if r.err != nil {
		return nil, ""
	}
	if u := feUnder(feSingle(t)); u == nil || u.Kind != "array" {
		return r.collOperand(e, s), collKind(t)
	}
	v := r.value(e, s)
	if r.err != nil {
		return nil, ""
	}
	if a, ok := v.(collArray); ok {
		if seq := a.sequence(); seq != nil {
			return seq, collSeq
		}
	}
	r.stop(unsupported(r.at(e.Pos()), "the sequence of an array in memory, or of one whose elements are not int or bool"))
	return nil, ""
}

// collChecked is the checked type of a node. feTypeOf gives feUnknown for a
// node the checker did not see; the run stops then, as the dispatcher does.
// The comma-ok type of a lookup such as d[k] counts as its single value, which is what
// an operand is (maps/maps-nested: domain(mm[1])).
func collChecked(r *jumpRun, e ast.Expr) *feType {
	t := feTypeOf(r, e)
	if feBad(t) {
		r.stop(unsupported(r.at(e.Pos()), "a collection expression that was not checked"))
		return nil
	}
	if one := feSingle(t); one != nil {
		return one
	}
	return t
}

// ---- results

// collOut is the executor's value for a built term: a Boolean as sliceBool,
// an integer as sliceInt, anything else as collValue.
func collOut(r *jumpRun, t *logic.Term) any {
	switch {
	case t.Sort().Equal(logic.BoolSort()):
		return termBool(t)
	case t.Sort().Equal(logic.IntSort()):
		return r.termInt(t)
	}
	return collValue{t}
}

// collBuilt runs one of this lane's constructions and converts its result.
// A nil term stops the run: solver/logic records a badly sorted call and
// goes on, so Err is read here, at the expression that caused it.
func collBuilt(r *jumpRun, e ast.Expr, build func() *logic.Term) any {
	t := build()
	if r.err != nil {
		return nil
	}
	if t == nil {
		r.stop(unsupported(r.at(e.Pos()), "a collection expression built no term"))
		return nil
	}
	if err := r.logic().Err(); err != nil {
		r.stop(unsupported(r.at(e.Pos()), "a collection term is not well formed: %v", err))
		return nil
	}
	return collOut(r, t)
}

func collFeForm(e ast.Expr) *feForm {
	f, _ := feUnparen(e).(*feForm)
	return f
}

func collArgs(f *feForm, n int) bool { return f != nil && len(f.Args) == n }

func init() {
	feAddLowering("collections", feLowering{
		Several: map[string]func(*jumpRun, ast.Expr, jumpState) ([]any, jumpState){"index:dict": collDictSeveral},
		Zero: map[string]func(*jumpRun, *feType) any{
			collSeq: collZero, collSet: collZero, collMset: collZero, collOption: collZero, collDict: collZero,
		},
		Fresh: map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){
			collSeq: collFreshValue, collSet: collFreshValue, collMset: collFreshValue, collOption: collFreshValue, collDict: collFreshValue,
		},
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			// The first operand is the collection: both keys.
			"lit:seq": collLitValue(collSeq), "lit:set": collLitValue(collSet), "lit:mset": collLitValue(collMset), "lit:dict": collDictLitValue,
			"index:seq": collIndexValue, "index:dict": collDictIndexValue,
			"slice:seq":   collSliceValue,
			"form:update": collUpdateValue, "form:update:seq": collUpdateValue, "form:update:dict": collUpdateValue,
			"call:len:seq": collLenValue, "call:len:set": collLenValue, "call:len:mset": collLenValue, "call:len:dict": collLenValue,
			// The first operand is not the collection: the stem, which reads
			// the operands' types itself.
			"form:seq range":   collRangeValue(func(b *logic.Builder, lo, hi *logic.Term) *logic.Term { return b.SeqRange(lo, hi) }),
			"form:set range":   collRangeValue(func(b *logic.Builder, lo, hi *logic.Term) *logic.Term { return b.SetRange(lo, hi) }),
			"form:mset range":  collRangeValue(func(b *logic.Builder, lo, hi *logic.Term) *logic.Term { return b.SeqToBag(b.SeqRange(lo, hi)) }),
			"bin:elem":         collElemValue,
			"bin:#":            collMultiplicityValue,
			"bin:union":        collBinValue(collUnion),
			"bin:intersection": collBinValue(collIntersection),
			"bin:setminus":     collBinValue(collSetminus),
			"bin:subset":       collBinValue(collSubset),
			"bin:++":           collAppendValue,
			"bin:==:seq":       collEqualValue, "bin:==:set": collEqualValue, "bin:==:mset": collEqualValue, "bin:==:dict": collEqualValue, "bin:==:option": collEqualValue,
			"bin:!=:seq": collEqualValue, "bin:!=:set": collEqualValue, "bin:!=:mset": collEqualValue, "bin:!=:dict": collEqualValue, "bin:!=:option": collEqualValue,
			"form:to seq": collConvertValue(collSeq), "form:to set": collConvertValue(collSet), "form:to mset": collConvertValue(collMset), "form:to dict": collConvertValue(collDict),
			"form:none": collNoneValue, "form:some": collSomeValue, "form:get": collGetValue,
			"form:old:seq": collOldValue, "form:old:set": collOldValue, "form:old:mset": collOldValue, "form:old:dict": collOldValue, "form:old:option": collOldValue,
			"form:domain of": collDomainValue,
			"form:range of":  collRangeOfValue,
		},
	})
}

// ---- the handlers, one per key above

// collDictSeveral is v, ok := d[k]. Unlike d[k] alone it needs no key: without it v is
// the zero value of the type (Desugar.scala:2118-2135).
func collDictSeveral(r *jumpRun, e ast.Expr, s jumpState) ([]any, jumpState) {
	x := feUnparen(e).(*ast.IndexExpr)
	d := r.collOperand(x.X, s)
	k := r.collItem(x.Index, collKeyOf(r, x.X), true, s)
	t := collElemOf(r, x.X)
	if r.err != nil {
		return nil, s
	}
	b := r.logic()
	there := b.SetHas(b.DictKeys(d), k)
	v := collItemValue(r, e, t, func() *logic.Term {
		absent := r.collDefaultOf(t, b.DictGet(d, k).Sort(), e.Pos())
		if absent == nil {
			return nil
		}
		return b.Ite(there, b.DictGet(d, k), absent)
	})
	return []any{v, termBool(there)}, s
}

// collOldValue is old(e) of a collection. What old means is the core's: the stores of
// the function's entry, and the variables as they are.
func collOldValue(r *jumpRun, e ast.Expr, s jumpState) any {
	return tyChecker(r).formValue(r, feUnparen(e).(*feForm), s, "")
}

func collLitValue(kind string) func(*jumpRun, ast.Expr, jumpState) any {
	return func(r *jumpRun, e ast.Expr, s jumpState) any {
		l, _ := feUnparen(e).(*ast.CompositeLit)
		if l == nil {
			return nil
		}
		return collBuilt(r, e, func() *logic.Term { return r.collLiteralTerm(l, s, kind) })
	}
}

// collDictLitValue lowers dict[K]V{k: v, ..} and checks that the keys are
// distinct, as MathematicalMapEncoding does in front of an explicit map; a
// failure is assert_error:repeated_map_key_reason at the statement's site.
func collDictLitValue(r *jumpRun, e ast.Expr, s jumpState) any {
	l, _ := feUnparen(e).(*ast.CompositeLit)
	if l == nil {
		return nil
	}
	t := r.collLiteralTerm(l, s, collDict)
	if r.err != nil || t == nil {
		return nil
	}
	if n := len(l.Elts); n > 1 {
		b := r.logic()
		goal := termBool(b.Eq(b.SetCard(b.DictKeys(t)), b.Int(int64(n))))
		// The path is over at a failed check; the point is recorded and decides.
		s, _ = r.check(s, goal, failure("assert_error", "repeated_map_key_reason"), r.at(l.Pos()))
		if r.err != nil {
			return nil
		}
	}
	return collBuilt(r, e, func() *logic.Term { return t })
}

// collIndexValue lowers xs[i]: 0 <= i, then i < len(xs), each recorded before
// the value is used, so the first failing bound names the error.
func collIndexValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x, _ := feUnparen(e).(*ast.IndexExpr)
	if x == nil {
		return nil
	}
	base := r.collOperand(x.X, s)
	idx := r.collOperand(x.Index, s)
	if r.err != nil {
		return nil
	}
	b := r.logic()
	// After a failed bound the path is over: the point that failed is recorded
	// and decides. Going on gives the solver's unspecified value to a path the
	// executor ends; returning here lost the point (review F36).
	s, _ = r.defined(s, termBool(b.Le(b.Int(0), idx)), "seq_index_negative_error", r.at(e.Pos()))
	s, _ = r.defined(s, termBool(b.Lt(idx, b.SeqLen(base))), "seq_index_exceeds_length_error", r.at(e.Pos()))
	if r.err != nil {
		return nil
	}
	return collItemValue(r, e, collElemOf(r, x.X), func() *logic.Term { return b.SeqAt(base, idx) })
}

// collDictIndexValue lowers d[k]. Gobra lowers it to Viper's MapLookup,
// whose condition is k in domain(d) (Expressions.scala:298 in Silver); a call
// without it is map_key_not_contained (math-maps-fail1:16). Recorded before
// the value is used, like a sequence index (review F34: without it
// `x := d[1]` was proved). An update d[k := v] has no such condition.
func collDictIndexValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x, _ := feUnparen(e).(*ast.IndexExpr)
	if x == nil {
		return nil
	}
	base := r.collOperand(x.X, s)
	idx := r.collItem(x.Index, collKeyOf(r, x.X), true, s)
	if r.err != nil {
		return nil
	}
	b := r.logic()
	s, _ = r.defined(s, termBool(b.SetHas(b.DictKeys(base), idx)), "map_key_not_contained", r.at(e.Pos()))
	if r.err != nil {
		return nil
	}
	return collItemValue(r, e, collElemOf(r, x.X), func() *logic.Term { return b.DictGet(base, idx) })
}

func collSliceValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x, _ := feUnparen(e).(*ast.SliceExpr)
	if x == nil {
		return nil
	}
	base := r.collOperand(x.X, s)
	if r.err != nil {
		return nil
	}
	lo, hi := (*logic.Term)(nil), (*logic.Term)(nil)
	if x.Low != nil {
		lo = r.collIntTerm(r.value(x.Low, s), x.Low.Pos())
	}
	if x.High != nil {
		hi = r.collIntTerm(r.value(x.High, s), x.High.Pos())
	}
	if r.err != nil {
		return nil
	}
	b := r.logic()
	return collBuilt(r, e, func() *logic.Term { return collSliceTerm(b, base, lo, hi) })
}

// collSliceTerm is xs[a:b] for a sequence, exactly as Desugar.scala:2886-2891:
// with both bounds take(drop(xs, a), b - a); with one, that operation; with
// none, xs. A nil bound is absent. This is the one place the order lives, so
// that TestCollectionsSliceDropsFirst checks the term the lowering builds
// (review finding F12).
func collSliceTerm(b *logic.Builder, base, lo, hi *logic.Term) *logic.Term {
	switch {
	case lo != nil && hi != nil:
		return b.SeqTake(b.SeqDrop(base, lo), b.Sub(hi, lo))
	case lo != nil:
		return b.SeqDrop(base, lo)
	case hi != nil:
		return b.SeqTake(base, hi)
	}
	return base
}

// collUpdateValue lowers xs[i := v, j := w]: clauses nest from the left,
// and each index carries the two checks before its value is used.
// They are recorded at the start of the expression. Gobra reports the statement, which
// starts there for an assignment to an element (raw_coll_assign.go; review S3).
func collUpdateValue(r *jumpRun, e ast.Expr, s jumpState) any {
	f := collFeForm(e)
	if f == nil || len(f.Args) < 3 || len(f.Args)%2 != 1 {
		return nil
	}
	t := r.collOperand(f.Args[0], s)
	if r.err != nil {
		return nil
	}
	dict := collIs(collChecked(r, f.Args[0]), collDict)
	b := r.logic()
	for i := 1; i < len(f.Args) && r.err == nil; i += 2 {
		var idx *logic.Term
		if dict {
			idx = r.collItem(f.Args[i], collKeyOf(r, f.Args[0]), false, s)
		} else {
			idx = r.collOperand(f.Args[i], s)
		}
		val := r.collItem(f.Args[i+1], collElemOf(r, f.Args[0]), false, s)
		if r.err != nil {
			return nil
		}
		if dict {
			t = b.DictPut(t, idx, val)
			continue
		}
		s, _ = r.defined(s, termBool(b.Le(b.Int(0), idx)), "seq_index_negative_error", r.at(e.Pos()))
		s, _ = r.defined(s, termBool(b.Lt(idx, b.SeqLen(t))), "seq_index_exceeds_length_error", r.at(e.Pos()))
		if r.err != nil {
			return nil
		}
		t = b.SeqUpdate(t, idx, val)
	}
	final := t
	return collBuilt(r, e, func() *logic.Term { return final })
}

func collLenValue(r *jumpRun, e ast.Expr, s jumpState) any {
	call, _ := feUnparen(e).(*ast.CallExpr)
	if call == nil || len(call.Args) != 1 {
		return nil
	}
	c := r.collOperand(call.Args[0], s)
	if r.err != nil {
		return nil
	}
	t := collChecked(r, call.Args[0])
	return collBuilt(r, e, func() *logic.Term { return r.collLenTerm(t, c) })
}

// collLenTerm is len(c) for the four collection kinds. No check: Gobra
// requires only purity, which the typing settled.
func (r *jumpRun) collLenTerm(t *feType, c *logic.Term) *logic.Term {
	b := r.logic()
	switch collKind(t) {
	case collSeq:
		return b.SeqLen(c)
	case collSet:
		return b.SetCard(c)
	case collMset:
		return b.BagCard(c)
	case collDict:
		return b.SetCard(b.DictKeys(c))
	}
	return nil
}

// collRangeValue lowers seq[a..b], set[a..b] and mset[a..b] through build.
func collRangeValue(build func(*logic.Builder, *logic.Term, *logic.Term) *logic.Term) func(*jumpRun, ast.Expr, jumpState) any {
	return func(r *jumpRun, e ast.Expr, s jumpState) any {
		f := collFeForm(e)
		if !collArgs(f, 2) {
			return nil
		}
		lo := r.collOperand(f.Args[0], s)
		hi := r.collOperand(f.Args[1], s)
		if r.err != nil {
			return nil
		}
		return collBuilt(r, e, func() *logic.Term { return build(r.logic(), lo, hi) })
	}
}

// collElemValue lowers x elem s: SeqHas, SetHas, or for a multiset
// 0 < x # m (Desugar.scala).
func collElemValue(r *jumpRun, e ast.Expr, s jumpState) any {
	f := collFeForm(e)
	if !collArgs(f, 2) {
		return nil
	}
	if tyChecker(r).c.kindOf(collChecked(r, f.Args[1])) == "gomap" {
		return collMapElem(r, f, s)
	}
	left := r.collItem(f.Args[0], collElemOf(r, f.Args[1]), true, s)
	right, kind := r.collContainer(f.Args[1], s)
	if r.err != nil {
		return nil
	}
	b := r.logic()
	return collBuilt(r, e, func() *logic.Term {
		switch kind {
		case collSeq:
			return b.SeqHas(right, left)
		case collSet:
			return b.SetHas(right, left)
		default:
			return b.Lt(b.Int(0), b.BagCount(right, left))
		}
	})
}

// collMultiplicityValue lowers x # m: the count of x in a sequence or a
// multiset, and x elem s ? 1 : 0 for a set (SetEncoding.scala).
func collMultiplicityValue(r *jumpRun, e ast.Expr, s jumpState) any {
	f := collFeForm(e)
	if !collArgs(f, 2) {
		return nil
	}
	left := r.collItem(f.Args[0], collElemOf(r, f.Args[1]), false, s)
	right, kind := r.collContainer(f.Args[1], s)
	if r.err != nil {
		return nil
	}
	b := r.logic()
	return collBuilt(r, e, func() *logic.Term {
		switch kind {
		case collSeq:
			return b.BagCount(b.SeqToBag(right), left)
		case collSet:
			return b.Ite(b.SetHas(right, left), b.Int(1), b.Int(0))
		default:
			return b.BagCount(right, left)
		}
	})
}

// collBinValue lowers union, intersection, setminus and subset: the set
// operation or the multiset one, by the left operand's kind.
func collBinValue(op int) func(*jumpRun, ast.Expr, jumpState) any {
	return func(r *jumpRun, e ast.Expr, s jumpState) any {
		f := collFeForm(e)
		if !collArgs(f, 2) {
			return nil
		}
		l := r.collOperand(f.Args[0], s)
		rt := r.collOperand(f.Args[1], s)
		if r.err != nil {
			return nil
		}
		bag := collIs(collChecked(r, f.Args[0]), collMset)
		b := r.logic()
		return collBuilt(r, e, func() *logic.Term {
			pair := func(set, bags func(a, c *logic.Term) *logic.Term) *logic.Term {
				if bag {
					return bags(l, rt)
				}
				return set(l, rt)
			}
			switch op {
			case collUnion:
				return pair(b.SetUnion, b.BagUnion)
			case collIntersection:
				return pair(b.SetInter, b.BagInter)
			case collSetminus:
				return pair(b.SetMinus, b.BagMinus)
			default:
				return pair(b.SetSubset, b.BagSubset)
			}
		})
	}
}

func collAppendValue(r *jumpRun, e ast.Expr, s jumpState) any {
	f := collFeForm(e)
	if !collArgs(f, 2) {
		return nil
	}
	l := r.collOperand(f.Args[0], s)
	rt := r.collOperand(f.Args[1], s)
	if r.err != nil {
		return nil
	}
	return collBuilt(r, e, func() *logic.Term { return r.logic().SeqConcat(l, rt) })
}

// collEqualValue lowers xs == ys and xs != ys with a collection on the left:
// the solver's extensional equality of the two terms.
func collEqualValue(r *jumpRun, e ast.Expr, s jumpState) any {
	x, _ := feUnparen(e).(*ast.BinaryExpr)
	if x == nil {
		return nil
	}
	l := r.collOperand(x.X, s)
	rt := r.collOperand(x.Y, s)
	if r.err != nil {
		return nil
	}
	return collBuilt(r, e, func() *logic.Term {
		t := r.logic().Eq(l, rt)
		if x.Op == token.NEQ {
			t = r.logic().Not(t)
		}
		return t
	})
}

// collDomainValue lowers domain(m) of a dict: its key set
// (MathematicalMapEncoding: MapDomain). No check. That of a Go map is
// collMapDomainValue.
func collDomainValue(r *jumpRun, e ast.Expr, s jumpState) any {
	f := collFeForm(e)
	if !collArgs(f, 1) {
		return nil
	}
	if !collIs(collChecked(r, f.Args[0]), collDict) {
		r.stop(unsupported(r.at(e.Pos()), "domain of something that is not a dictionary"))
		return nil
	}
	m := r.collOperand(f.Args[0], s)
	if r.err != nil {
		return nil
	}
	return collBuilt(r, e, func() *logic.Term { return r.logic().DictKeys(m) })
}

// collRangeOfValue: range(m) is Viper's MapRange, which solver/logic does not
// have (OpDictKeys only). Typed, and refused here as undecided until the
// solver lane adds it (REQUESTS.md section 10).
func collRangeOfValue(r *jumpRun, e ast.Expr, s jumpState) any {
	r.stop(unsupported(r.at(e.Pos()), "range of a dictionary: solver/logic has no value set of a map yet"))
	return nil
}

func collConvertValue(kind string) func(*jumpRun, ast.Expr, jumpState) any {
	return func(r *jumpRun, e ast.Expr, s jumpState) any {
		f := collFeForm(e)
		if !collArgs(f, 1) {
			return nil
		}
		return collBuilt(r, e, func() *logic.Term { return r.collConvertTerm(f, kind, s) })
	}
}

// collOptionToSeq is opt2seq(o) for an option operand of type t, the element
// sort taken from t, which the checker recorded. nil stops the run.
func (r *jumpRun) collOptionToSeq(o *logic.Term, t *feType) *logic.Term {
	c := collOf(t)
	if c == nil || c.Kind != collOption {
		r.stop(unsupported(r.at(token.NoPos), "seq of something that is not an option"))
		return nil
	}
	elem := collSortIn(r, c.Elem, token.NoPos)
	if elem == nil {
		r.stop(unsupported(r.at(token.NoPos), "an element type that has no solver sort"))
		return nil
	}
	b := r.logic()
	return b.Ite(b.Not(b.IsSome(o)), b.SeqLit(elem), b.SeqLit(elem, b.Get(o)))
}

// collConvertTerm is seq(x), set(x), mset(x) and dict(m) as a term.
func (r *jumpRun) collConvertTerm(f *feForm, kind string, s jumpState) *logic.Term {
	x, from := r.collContainer(f.Args[0], s)
	if r.err != nil {
		return nil
	}
	b := r.logic()
	switch kind {
	case collSeq:
		switch from {
		case collSeq:
			return x
		case collOption:
			// opt2seq(o) == optIsNone(o) ? Seq() : Seq(optGet(o))
			// (OptionToSeqImpl.scala).
			// The element sort is the operand's: a node made here was never
			// checked (review F35).
			return r.collOptionToSeq(x, collChecked(r, f.Args[0]))
		}
	case collSet:
		switch from {
		case collSet:
			return x
		case collSeq:
			return b.SeqToSet(x)
		case collOption:
			if t := r.collOptionToSeq(x, collChecked(r, f.Args[0])); t != nil {
				return b.SeqToSet(t)
			}
		}
	case collMset:
		switch from {
		case collMset:
			return x
		case collSeq:
			return b.SeqToBag(x)
		case collOption:
			if t := r.collOptionToSeq(x, collChecked(r, f.Args[0])); t != nil {
				return b.SeqToBag(t)
			}
		}
	case collDict:
		// dict(m) of a Go map is collMapDictValue. There is no other.
		r.stop(unsupported(r.at(f.Pos()), "dict of something that is not a Go map"))
	}
	r.stop(unsupported(r.at(f.Pos()), "a conversion from %s to %s that is not modelled", from, kind))
	return nil
}

func collNoneValue(r *jumpRun, e ast.Expr, s jumpState) any {
	// T of none[T] is in Type; Args is empty (review T28).
	f := collFeForm(e)
	if f == nil || f.Type == nil {
		return nil
	}
	t := collChecked(r, f.Type)
	if t == nil {
		return nil
	}
	sort := collSortIn(r, t, e.Pos())
	if sort == nil {
		r.stop(unsupported(r.at(e.Pos()), "an element type that has no solver sort"))
		return nil
	}
	return collBuilt(r, e, func() *logic.Term { return r.logic().None(sort) })
}

func collSomeValue(r *jumpRun, e ast.Expr, s jumpState) any {
	f := collFeForm(e)
	if !collArgs(f, 1) {
		return nil
	}
	v := r.collItem(f.Args[0], feTypeOf(r, f.Args[0]), false, s)
	if r.err != nil {
		return nil
	}
	return collBuilt(r, e, func() *logic.Term { return r.logic().Some(v) })
}

// collGetValue lowers get(o). No well-definedness check: Gobra reports none
// for get(none); the value is unspecified and proves nothing by itself.
func collGetValue(r *jumpRun, e ast.Expr, s jumpState) any {
	f := collFeForm(e)
	if !collArgs(f, 1) {
		return nil
	}
	o := r.collOperand(f.Args[0], s)
	if r.err != nil {
		return nil
	}
	return collItemValue(r, e, collElemOf(r, f.Args[0]), func() *logic.Term { return r.logic().Get(o) })
}

// ---- literals, zero, fresh

// collLiteralTerm is seq[T]{..}, set[T]{..}, mset[T]{..} or dict[K]V{..} as
// a term. A sequence literal's length is 1 + its greatest key; a position
// without an element holds the element type's default value
// (Desugar.scala:3266-3274; SequenceEncoding emptySequence).
func (r *jumpRun) collLiteralTerm(l *ast.CompositeLit, s jumpState, kind string) *logic.Term {
	// The recorded type of the literal itself: a literal nested in another
	// has no Type of its own (review T43, in the lowering too).
	t := collChecked(r, l)
	c := collOf(t)
	if c == nil || c.Kind != kind {
		r.stop(unsupported(r.at(l.Pos()), "a %s literal whose checked type is not one", kind))
		return nil
	}
	elem := collSortIn(r, c.Elem, l.Pos())
	if elem == nil {
		r.stop(unsupported(r.at(l.Pos()), "an element type that has no solver sort"))
		return nil
	}
	b := r.logic()
	if kind == collSet || kind == collMset {
		items := make([]*logic.Term, 0, len(l.Elts))
		for _, it := range l.Elts {
			items = append(items, r.collItem(it, c.Elem, true, s))
		}
		if r.err != nil {
			return nil
		}
		if kind == collSet {
			return b.SetLit(elem, items...)
		}
		return b.BagLit(elem, items...)
	}
	if kind == collDict {
		key := collSortIn(r, c.Key, l.Pos())
		if key == nil {
			r.stop(unsupported(r.at(l.Pos()), "a key type that has no solver sort"))
			return nil
		}
		d := b.DictEmpty(key, elem)
		for _, it := range l.Elts {
			kv, _ := it.(*ast.KeyValueExpr) // the typing refused an unkeyed one
			k := r.collItem(kv.Key, c.Key, true, s)
			v := r.collItem(kv.Value, c.Elem, true, s)
			if r.err != nil {
				return nil
			}
			d = b.DictPut(d, k, v)
		}
		return d
	}
	// Sequence. Unkeyed elements are positions 0..n-1; keyed ones their key.
	positions := make(map[int64]*logic.Term, len(l.Elts))
	var top int64 = -1
	for n, it := range l.Elts {
		var at int64
		var val ast.Expr
		if kv, ok := it.(*ast.KeyValueExpr); ok {
			k := feConstOf(r, kv.Key) // the typing made it constant
			if k == nil || !k.IsInt64() || k.Sign() < 0 {
				r.stop(unsupported(r.at(kv.Key.Pos()), "a sequence literal key outside the checked range"))
				return nil
			}
			at = k.Int64()
			val = kv.Value
		} else {
			at = int64(n)
			val = it
		}
		positions[at] = r.collItem(val, c.Elem, true, s)
		if at > top {
			top = at
		}
	}
	if r.err != nil {
		return nil
	}
	if top < 0 {
		return b.SeqLit(elem)
	}
	// Gobra chunks a gap into emptySequence(n) (SequenceEncoding chunkify).
	// Here a run of absent positions is one SeqLit of n default values, so
	// the term stays finite and its positions are known one by one. The
	// widest gap in the corpus is below 1000 (seq-literal-simple2 test5).
	// A literal longer than this is refused (review F36): seq[int]{1000000000: 1}
	// would make a term of that many positions.
	if top+1 > collMaxLiteral {
		r.stop(unsupported(r.at(l.Pos()), "a sequence literal of length %d, above %d", top+1, collMaxLiteral))
		return nil
	}
	seq := (*logic.Term)(nil)
	for i := int64(0); i <= top; {
		if v, ok := positions[i]; ok {
			seq = collConcat(b, seq, b.SeqLit(elem, v))
			i++
			continue
		}
		j := i
		for j <= top {
			if _, ok := positions[j]; ok {
				break
			}
			j++
		}
		absent := r.collDefaultOf(c.Elem, elem, l.Pos())
		if r.err != nil {
			return nil
		}
		items := make([]*logic.Term, j-i)
		for k := range items {
			items[k] = absent
		}
		seq = collConcat(b, seq, b.SeqLit(elem, items...))
		i = j
	}
	return seq
}

func collConcat(b *logic.Builder, l, rt *logic.Term) *logic.Term {
	switch {
	case l == nil:
		return rt
	case rt == nil:
		return l
	}
	return b.SeqConcat(l, rt)
}

// collDefault is the default value of an element sort: 0, false, none, empty.
func (r *jumpRun) collDefault(elem *logic.Sort, at token.Pos) *logic.Term {
	b := r.logic()
	switch {
	case elem.Equal(logic.IntSort()):
		return b.Int(0)
	case elem.Equal(logic.BoolSort()):
		return b.False()
	}
	switch elem.Kind() {
	case logic.KindSeq:
		return b.SeqLit(elem.Elem())
	case logic.KindSet:
		return b.SetLit(elem.Elem())
	case logic.KindBag:
		return b.BagLit(elem.Elem())
	case logic.KindOption:
		return b.None(elem.Elem())
	}
	r.stop(unsupported(r.at(at), "an element type with no default value that is modelled"))
	return nil
}

// collZero is the zero value of a collection type: every collection starts
// empty, and an option starts as none (multiset-literal-simple1 example4,
// options-simple2 test5). The term comes from the run's one builder: terms
// of two builders are never mixed (solver/API.md).
func collZero(r *jumpRun, t *feType) any {
	c := collOf(t)
	if c == nil {
		return nil
	}
	elem := collSortIn(r, c.Elem, token.NoPos)
	if elem == nil {
		r.stop(unsupported(r.at(token.NoPos), "a collection element type that has no solver sort"))
		return nil
	}
	b := r.logic()
	switch c.Kind {
	case collSeq:
		return collValue{b.SeqLit(elem)}
	case collSet:
		return collValue{b.SetLit(elem)}
	case collMset:
		return collValue{b.BagLit(elem)}
	case collOption:
		return collValue{b.None(elem)}
	case collDict:
		key := collSortIn(r, c.Key, token.NoPos)
		if key == nil {
			return nil
		}
		return collValue{b.DictEmpty(key, elem)}
	}
	return nil
}

// collFreshValue gives name an arbitrary value of a collection type.
func collFreshValue(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState) {
	sort := collSortIn(r, t, token.NoPos)
	if sort == nil {
		r.stop(unsupported(r.at(token.NoPos), "a collection type that has no solver sort"))
		return nil, s
	}
	c := r.logic().Fresh(name, sort)
	if collLosesType(tyChecker(r).c, t) {
		r.define(c, r.logic().True()) // says nothing, but thBound refuses a defined constant
	}
	return collValue{c}, s
}
