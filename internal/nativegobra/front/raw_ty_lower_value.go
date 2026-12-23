package front

import (
	"fmt"
	"go/token"
	"math/big"
	"slices"
	"strings"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Values of struct and array types that are not in memory, lane types. Upstream:
// StructEncoding.scala, ArrayEncoding.scala and ExclusiveArrayComponentImpl.scala.
// Not compiled.
//
// Gobra makes an exclusive struct a tuple of its fields and an exclusive [n]T a
// sequence of length n. Here a struct is the values of its fields, whatever lane they
// belong to. An array is one sequence for each scalar that an element consists of: a
// [2]Pair is the sequence of the a and the sequence of the b. So the solver sees only
// sequences and scalars, no axiom about structs is needed, and a solution of a query
// is a real one.

// tyStruct is a value of a struct type. parts has one value for each of the Fields of
// the reduced type, in that order, embedded and ghost ones too: a sliceInt, a
// sliceBool or a jumpValue. It is never changed in place.
type tyStruct struct {
	t     *feType
	parts []any
}

// tyArray is a value of an array type. cols has one sequence for each of the scalars
// of the element type (tyLeaves), each of the length of the array.
type tyArray struct {
	t    *feType
	cols []*logic.Term
}

func (v tyStruct) key() string {
	var out []string
	for _, p := range v.parts {
		if p, ok := p.(jumpValue); ok {
			out = append(out, p.key())
			continue
		}
		out = append(out, fmt.Sprint(p))
	}
	return "struct(" + strings.Join(out, ", ") + ")"
}

func (v tyArray) key() string {
	var out []string
	for _, c := range v.cols {
		out = append(out, c.Key())
	}
	return "array(" + strings.Join(out, ", ") + ")"
}

func (v tyStruct) fresh(r *jumpRun, name string, s jumpState) jumpState {
	out, s := tyFreshOf(r, name, v.t, s)
	return s.with(name, out)
}

func (v tyArray) fresh(r *jumpRun, name string, s jumpState) jumpState {
	out, s := tyFreshOf(r, name, v.t, s)
	return s.with(name, out)
}

// term is the value as one term, for a lane that hands it to a function or predicate.
// It is not what a memory cell holds: a struct in memory is a reference (heap).
func (v tyStruct) term(r *jumpRun) *logic.Term { return tyPacked(r, v) }

// term of an array of scalars is its sequence, which is also seq(a).
func (v tyArray) term(r *jumpRun) *logic.Term {
	if len(v.cols) == 1 {
		return v.cols[0]
	}
	return tyPacked(r, v)
}

// sequence is seq(a) for an array of integers or Booleans, and nil for any other, whose
// elements are no terms of the lane of collections.
func (v tyArray) sequence() *logic.Term {
	if feScalar(feUnder(feSingle(v.t)).Elem) == "" {
		return nil
	}
	return v.cols[0]
}

// tyPacked is a constructor applied to the scalars of v. That each scalar can be read
// back is true in every execution, and makes two such terms equal exactly if all
// their scalars are. Nothing else makes terms of these sorts.
func tyPacked(r *jumpRun, v any) *logic.Term {
	ts, ok := tyFlat(r, v)
	if !ok {
		r.stop(fmt.Errorf("native front: a struct or array with a part that has no term"))
		return nil
	}
	b := r.logic()
	var sorts []*logic.Sort
	var names []string
	for _, t := range ts {
		sorts, names = append(sorts, t.Sort()), append(names, t.Sort().String())
	}
	name := "value(" + strings.Join(names, ",") + ")"
	sort := logic.Opaque(name)
	if len(ts) == 0 {
		return b.Const(name, sort)
	}
	out := b.Apply(b.Func(name, sorts, sort), ts...)
	for i, t := range ts {
		part := b.Func(fmt.Sprintf("part %d of %s", i, name), []*logic.Sort{sort}, t.Sort())
		r.always(b.Eq(b.Apply(part, out), t))
	}
	return out
}

// ---- the scalars of a type

// tyLeaf is one scalar of a type. Inside arrays it is a sequence for each of them, of
// the lengths in dims, the outermost first.
type tyLeaf struct {
	sort *logic.Sort
	dims []*big.Int
}

// tyLeaves lists the scalars of a type in the order of its fields. ok is false for a
// type with a part that is not one term, or that no lane represents.
func tyLeaves(t *feType) (out []tyLeaf, ok bool) {
	switch feScalar(t) {
	case "int":
		return []tyLeaf{{sort: logic.IntSort()}}, true
	case "bool":
		return []tyLeaf{{sort: logic.BoolSort()}}, true
	}
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) {
		return nil, false
	}
	switch u.Kind {
	case "struct":
		for _, f := range u.Fields {
			in, ok := tyLeaves(f.Type)
			if !ok {
				return nil, false
			}
			out = append(out, in...)
		}
		return out, true
	case "array":
		in, ok := tyLeaves(u.Elem)
		if !ok || u.Len == nil {
			return nil, false
		}
		for _, l := range in {
			out = append(out, tyLeaf{logic.SeqOf(l.sort), append([]*big.Int{u.Len}, l.dims...)})
		}
		return out, true
	case "pointer", "gpointer":
		return []tyLeaf{{sort: heapRefSort()}}, true
	case "string":
		return []tyLeaf{{sort: tyStringSort}}, true
	}
	if collKind(u) != "" {
		if sort := collSort(u); sort != nil {
			return []tyLeaf{{sort: sort}}, true
		}
	}
	return nil, false
}

// tyFlat is the scalars of a value as terms, in the order of tyLeaves.
func tyFlat(r *jumpRun, v any) (out []*logic.Term, ok bool) {
	switch v := v.(type) {
	case tyStruct:
		for _, p := range v.parts {
			in, ok := tyFlat(r, p)
			if !ok {
				return nil, false
			}
			out = append(out, in...)
		}
		return out, true
	case tyArray:
		return v.cols, true
	case sliceInt, sliceBool, heapPointer, collValue:
		if t := r.feTerm(v); t != nil {
			return []*logic.Term{t}, true
		}
	}
	return nil, false
}

// tyBuilt is the value of type t with the scalars ts, and the rest of ts. The type has
// leaves.
func tyBuilt(r *jumpRun, t *feType, ts []*logic.Term) (v any, rest []*logic.Term) {
	switch feScalar(t) {
	case "int":
		return r.termInt(ts[0]), ts[1:]
	case "bool":
		return termBool(ts[0]), ts[1:]
	}
	u := feUnder(feSingle(t))
	switch u.Kind {
	case "struct":
		out := tyStruct{t: t}
		for _, f := range u.Fields {
			v, ts = tyBuilt(r, f.Type, ts)
			out.parts = append(out.parts, v)
		}
		return out, ts
	case "array":
		in, _ := tyLeaves(u.Elem)
		return tyArray{t, slices.Clone(ts[:len(in)])}, ts[len(in):]
	case "pointer", "gpointer":
		return heapPointer{ref: HeapRef{t: ts[0]}}, ts[1:]
	}
	return collValue{ts[0]}, ts[1:]
}

// tyColumns are the sequences of an array with the given elements.
func tyColumns(r *jumpRun, t *feType, elems []any, at token.Pos) (v tyArray, ok bool) {
	leaves, ok := tyLeaves(feUnder(feSingle(t)).Elem)
	if !ok {
		r.stop(unsupported(r.at(at), "an array with elements of type %s", feUnder(feSingle(t)).Elem))
		return tyArray{}, false
	}
	items := make([][]*logic.Term, len(leaves))
	for _, e := range elems {
		ts, ok := tyFlat(r, e)
		if ok = ok && tyFits(ts, leaves); !ok {
			r.stop(unsupported(r.at(at), "an element of an array in a form of its own"))
			return tyArray{}, false
		}
		for i, t := range ts {
			items[i] = append(items[i], t)
		}
	}
	v = tyArray{t: t}
	for i, l := range leaves {
		v.cols = append(v.cols, r.logic().SeqLit(l.sort, items[i]...))
	}
	return v, true
}

func tyFits(ts []*logic.Term, leaves []tyLeaf) bool {
	return slices.EqualFunc(ts, leaves, func(t *logic.Term, l tyLeaf) bool { return t.Sort().Equal(l.sort) })
}

// tyLength is the length of an array type that is written out element by element.
func tyLength(t *feType) (n int, ok bool) {
	u := feUnder(feSingle(t))
	if u.Len == nil || !u.Len.IsInt64() || u.Len.Sign() < 0 || u.Len.Int64() > collMaxLiteral {
		return 0, false
	}
	return int(u.Len.Int64()), true
}

// ---- zero and arbitrary values

// tyZeroOf is the zero value of any type, by the lane that has it.
func tyZeroOf(r *jumpRun, t *feType) any {
	switch feScalar(t) {
	case "int":
		return sliceNum(0)
	case "bool":
		return sliceFalse
	}
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) || feLowerings.Zero[u.Kind] == nil {
		r.stop(fmt.Errorf("native front: the zero value of %s has no meaning in the shared executor", t))
		return nil
	}
	return feLowerings.Zero[u.Kind](r, t)
}

func tyZeroStruct(r *jumpRun, t *feType) any {
	out := tyStruct{t: t}
	for _, f := range feUnder(feSingle(t)).Fields {
		if r.err != nil {
			return nil
		}
		out.parts = append(out.parts, tyZeroOf(r, f.Type))
	}
	return out
}

func tyZeroArray(r *jumpRun, t *feType) any {
	n, ok := tyLength(t)
	if !ok {
		r.stop(fmt.Errorf("native front: the zero value of %s is too large", t))
		return nil
	}
	zero := tyZeroOf(r, feUnder(feSingle(t)).Elem)
	if r.err != nil {
		return nil
	}
	v, ok := tyColumns(r, t, slices.Repeat([]any{zero}, n), token.NoPos)
	if !ok {
		return nil
	}
	return v
}

// tyFreshOf is an arbitrary value of any type, by the lane that has it. For the
// executor's own kinds it is what jumpRun.unknown gives a variable.
func tyFreshOf(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState) {
	switch feScalar(t) {
	case "int":
		return r.terms.fresh(name), s
	case "bool":
		return sliceRel("eq", r.terms.fresh(name), sliceNum(1)), s
	}
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) || feLowerings.Fresh[u.Kind] == nil {
		r.stop(fmt.Errorf("native front: a value of type %s has no meaning in the shared executor", t))
		return nil, s
	}
	return feLowerings.Fresh[u.Kind](r, name, t, s)
}

// tyFreshStruct gives every field an arbitrary value of its own.
func tyFreshStruct(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState) {
	out := tyStruct{t: t}
	for _, f := range feUnder(feSingle(t)).Fields {
		var v any
		if v, s = tyFreshOf(r, name+"."+f.Name, f.Type, s); r.err != nil {
			return nil, s
		}
		out.parts = append(out.parts, v)
	}
	return out, s
}

// tyMaxShape bounds the lengths that are stated for the arrays inside an array.
const tyMaxShape = 1 << 10

// tyFreshArray is any array of the type. Its sequences are new constants, of which
// only the lengths are known. They are facts of the state and not of define, because a
// quantifier over arrays takes from the state what the type says of its variable.
func tyFreshArray(r *jumpRun, name string, t *feType, s jumpState) (any, jumpState) {
	leaves, ok := tyLeaves(t)
	if !ok {
		r.stop(fmt.Errorf("native front: %s: an array with elements of type %s", name, feUnder(feSingle(t)).Elem))
		return nil, s
	}
	b := r.logic()
	out := tyArray{t: t}
	for _, l := range leaves {
		c := b.Fresh(name, l.sort)
		facts, left := tyShape(b, c, l.dims, tyMaxShape)
		if left < 0 {
			r.stop(fmt.Errorf("native front: %s: %s has too many arrays inside", name, t))
			return nil, s
		}
		for _, f := range facts {
			s = s.knowing(termBool(f))
		}
		out.cols = append(out.cols, c)
	}
	return out, s
}

// tyShape says that c is an array of arrays of the lengths dims. left is how many more
// facts are allowed, negative if there were too many.
func tyShape(b *logic.Builder, c *logic.Term, dims []*big.Int, left int) ([]*logic.Term, int) {
	if len(dims) == 0 {
		return nil, left
	}
	if left--; left < 0 {
		return nil, left
	}
	facts := []*logic.Term{b.Eq(b.SeqLen(c), b.BigInt(dims[0]))}
	if len(dims) == 1 {
		return facts, left
	}
	for i := int64(0); big.NewInt(i).Cmp(dims[0]) < 0 && left >= 0; i++ {
		var in []*logic.Term
		in, left = tyShape(b, b.SeqAt(c, b.Int(i)), dims[1:], left)
		facts = append(facts, in...)
	}
	return facts, left
}

// ---- equality

// tyEqual is a == b for two values of type t. In Go's == (goEqual) a struct is compared
// by its actual fields, unless its type is a ghost struct. With ghost it is === (equal),
// by all of them (StructEncoding.scala:138-180). ArrayEncoding has no goEqual of its own, so
// elements are always compared as by ===, ghost fields too (TypeEncoding.scala:231,
// ArrayEncoding.scala:109-120). Go's == leaves ghost and blank fields out, so where an
// element has one the two differ and the comparison is refused.
//
// A pointer to a type of size zero has an unknown == unless one side is nil
// (TypeEncoding.scala:198-213). It is refused unless one side is the nil itself: another
// term may be nil too, but then nothing here says so (review T54).
//
// A kind for which == is more than equality of terms, such as an interface, whose
// comparison Gobra checks first, is refused.
func tyEqual(r *jumpRun, x, y any, t *feType, ghost bool, at token.Pos) sliceBool {
	stop := func(why string) sliceBool {
		r.stop(unsupported(r.at(at), "a comparison of %s: %s", t, why))
		return sliceFalse
	}
	switch a := x.(type) {
	case sliceInt:
		if b, ok := y.(sliceInt); ok {
			return sliceRel("eq", a, b)
		}
		return stop("two forms of one type")
	case sliceBool:
		if b, ok := y.(sliceBool); ok {
			return sliceAny(sliceAll(a, b), sliceAll(sliceNot(a), sliceNot(b)))
		}
		return stop("two forms of one type")
	case tyStruct:
		b, ok := y.(tyStruct)
		u := feUnder(feSingle(t))
		if !ok || u.Kind != "struct" || len(a.parts) != len(u.Fields) || len(b.parts) != len(u.Fields) {
			return stop("two forms of one type")
		}
		same := sliceTrue
		for i, f := range u.Fields {
			if f.Ghost && !ghost && !u.Ghost {
				continue
			}
			if f.Name == "_" {
				return stop("a field without a name")
			}
			same = sliceAll(same, tyEqual(r, a.parts[i], b.parts[i], f.Type, ghost || u.Ghost, at))
		}
		return same
	case tyArray:
		b, ok := y.(tyArray)
		if !ok || len(a.cols) != len(b.cols) {
			return stop("two forms of one type")
		}
		if tyUnlike(feUnder(feSingle(t)).Elem, ghost) {
			return stop("elements with a ghost or blank field, where Gobra and Go differ")
		}
		if tyOpenPointers(t) {
			return stop("elements with a pointer to a type of size zero")
		}
		same := sliceTrue
		for i := range a.cols {
			same = sliceAll(same, termBool(r.logic().Eq(a.cols[i], b.cols[i])))
		}
		return same
	case heapPointer:
		b, ok := y.(heapPointer)
		u := feUnder(feSingle(t))
		if !ok || !feIsPointer(u) {
			return stop("two forms of one type")
		}
		if none := HeapNilRef(r.logic()).t; tySizeZero(u.Elem) && a.ref.t != none && b.ref.t != none {
			return stop("a pointer to a type of size zero, for which Go leaves it open")
		}
		return termBool(r.logic().Eq(a.ref.t, b.ref.t))
	case collValue:
		p, q := r.feTerm(a), r.feTerm(y)
		if p != nil && q != nil && p.Sort().Equal(q.Sort()) {
			return termBool(r.logic().Eq(p, q))
		}
	}
	return stop("a part that this lane cannot compare")
}

// tySizeZero reports whether every value of type t has size zero: a struct whose fields
// all have it, ghost ones too, or an array of no elements or of such elements
// (isZeroSize, TypeHead.scala:198-205). Two pointers to such a type may or may not be equal
// in Go, whatever they point to. t is the type that is pointed to. For a type that was not
// checked the answer is yes, so that a caller refuses the comparison.
func tySizeZero(t *feType) bool {
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) {
		return true
	}
	switch u.Kind {
	case "struct":
		for _, f := range u.Fields {
			if !tySizeZero(f.Type) {
				return false
			}
		}
		return true
	case "array":
		return u.Len == nil || u.Len.Sign() == 0 || tySizeZero(u.Elem)
	}
	return false
}

// tyOpenPointers reports whether a value of type t has in it a pointer to a type of size
// zero. An array of no elements has none.
func tyOpenPointers(t *feType) bool {
	u := feUnder(feSingle(t))
	switch {
	case feIsPointer(u):
		return tySizeZero(u.Elem)
	case u.Kind == "array":
		return u.Len.Sign() != 0 && tyOpenPointers(u.Elem)
	case u.Kind == "struct":
		return slices.ContainsFunc(u.Fields, func(f feFieldType) bool { return tyOpenPointers(f.Type) })
	}
	return false
}

// tyUnlike reports whether two values of type t can differ in a field that Go's == does
// not look at: a blank one, or a ghost one unless ghost says that those count.
func tyUnlike(t *feType, ghost bool) bool {
	u := feUnder(feSingle(t))
	switch u.Kind {
	case "array":
		return tyUnlike(u.Elem, ghost)
	case "struct":
		return slices.ContainsFunc(u.Fields, func(f feFieldType) bool {
			return f.Name == "_" || f.Ghost && !ghost && !u.Ghost || tyUnlike(f.Type, ghost || u.Ghost)
		})
	}
	return false
}
