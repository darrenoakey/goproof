package front

// Permission under forall, acc of a whole slice, and make of a length that is
// not known, on the chunks of raw_heap_quantified.go. RESOURCES.md section 11,
// Quantified permission.
//
// An assertion forall x :: c ==> A && B is A for every x and then B for every x,
// as Viper takes it apart, so B is read in the state with A. A part without
// permission is an ordinary quantifier of the solver lane. Of a part with
// permission the condition, the references and the amount are read once, for
// constants that nothing else mentions; then every name that was made while
// they were read is replaced by what it names (thExpand), and what r.always
// learned is closed (thCloseFacts). So the chunk has terms over these constants
// alone, or the assertion is refused (PROOFS2.md, P23).
//
// Goals are quantifiers themselves, so what was recorded is known for every
// index from there on. Predicate bodies and assume go through heapCells, which
// refuses all of this (P24).
// Nothing here is compiled yet: the hold in CONTRACT.md forbids it.

import (
	"go/ast"
	"go/token"
	"slices"

	"github.com/darrenoakey/goproof/solver/logic"
)

func init() {
	feAddLowering("heap", feLowering{
		Makes: map[string]func(*jumpRun, ast.Expr, jumpState) (any, jumpState){"call:conversion:slice": heapToSlice},
		Inhale: map[string]func(*jumpRun, ast.Expr, jumpState) jumpState{
			"form:forall:assertion": heapInhaleForall,
			"form:acc:slice":        heapInhaleSlice,
		},
		Exhale: map[string]func(*jumpRun, ast.Expr, jumpState, jumpState, string, token.Position) (jumpState, bool){
			"form:forall:assertion": heapExhaleForall,
			"form:acc:slice":        heapExhaleSlice,
		},
	})
}

// heapPart is one conjunct of a quantified assertion.
type heapPart struct {
	vars  []*ast.Field
	conds []ast.Expr // the premises, outermost first
	e     ast.Expr
	pure  bool // e is a condition; otherwise it is an acc
}

// heapParts takes a quantified assertion apart. ok is false if it has a part
// that is not modelled; the run has then stopped.
func heapParts(r *jumpRun, e ast.Expr) (parts []heapPart, ok bool) {
	var split func(e ast.Expr, vars []*ast.Field, conds []ast.Expr) bool
	split = func(e ast.Expr, vars []*ast.Field, conds []ast.Expr) bool {
		e = feUnparen(e)
		if feScalar(feTypeOf(r, e)) == "bool" {
			parts = append(parts, heapPart{vars: vars, conds: conds, e: e, pure: true})
			return true
		}
		switch x := e.(type) {
		case *ast.BinaryExpr:
			if x.Op == token.LAND {
				return split(x.X, vars, conds) && split(x.Y, vars, conds)
			}
		case *feForm:
			switch x.Op {
			case "==>":
				return split(x.Args[1], vars, append(slices.Clip(conds), x.Args[0]))
			case "forall": // locals have names of their own, so none is hidden
				return split(x.Args[0], append(slices.Clip(vars), x.Vars...), conds)
			case "acc":
				if call, is := feUnparen(x.Args[0]).(*ast.CallExpr); is && tyChecker(r).c.predicate(call) != nil {
					break
				}
				parts = append(parts, heapPart{vars: vars, conds: conds, e: e})
				return true
			}
		}
		heapRefuse(r, e.Pos(), "%s under a quantifier", feExprStem(e))
		return false
	}
	ok = split(e, nil, nil) && r.err == nil
	return parts, ok
}

// heapPure is a part without permission, as the quantifier that it is. The
// solver lane reads it; the nodes that join it again are new to the checker.
func heapPure(r *jumpRun, whole ast.Expr, p heapPart, s jumpState) sliceBool {
	l := tyChecker(r)
	span := feSpan(p.e.Pos(), p.e.End())
	node := func(x *feForm) ast.Expr {
		x.BadExpr = span
		l.c.types[x] = feBool
		return x
	}
	body := p.e
	for _, c := range slices.Backward(p.conds) {
		body = node(&feForm{Op: "==>", Args: []ast.Expr{c, body}})
	}
	var triggers any
	if x, ok := feUnparen(whole).(*feForm); ok {
		triggers = x.Extra
	}
	q, ok := thQuantifier(r, node(&feForm{Op: "forall", Args: []ast.Expr{body}, Vars: p.vars, Extra: triggers}), s).(sliceBool)
	if !ok {
		heapRefuse(r, p.e.Pos(), "a quantifier without a value")
		return sliceFalse
	}
	return q
}

// heapMany is permission to unknown many places: one chunk for each leaf, still
// without a value. With small the amount is a wildcard's.
type heapMany struct {
	chunks []HeapChunk
	small  bool
}

// heapOpen reads a part with permission in s.
func heapOpen(r *jumpRun, p heapPart, s jumpState) (heapMany, bool) {
	b, at := r.logic(), pos(r, p.e.Pos())
	from := thMark{names: r.terms.next, terms: b.Size()}
	inner := s
	var index []*logic.Term
	for _, field := range p.vars {
		for _, id := range field.Names {
			if id.Name == "_" {
				heapRefuse(r, id.Pos(), "permission for every value of a variable without a name")
				return heapMany{}, false
			}
			c, next := thBound(r, id, field.Type, inner)
			if r.err != nil {
				return heapMany{}, false
			}
			if c == nil || c.Op() != logic.OpConst || slices.Contains(index, c) || !from.isNew(c) {
				heapRefuse(r, id.Pos(), "permission for every %s", feTypeOf(r, field.Type))
				return heapMany{}, false
			}
			index, inner = append(index, c), next
		}
	}
	// What the types say of the values is a premise as any other.
	var typed, when []*logic.Term
	for _, f := range inner.facts[len(s.facts):] {
		typed = append(typed, r.boolTerm(f))
	}
	for _, e := range p.conds {
		c := r.bool(e, inner)
		when, inner = append(when, r.boolTerm(c)), inner.knowing(c)
	}
	target, amount, is := heapAcc(p.e)
	if !is {
		heapRefuse(r, p.e.Pos(), "a malformed acc")
		return heapMany{}, false
	}
	a, small, ok := heapAmountTerm(r, amount, inner, at)
	if !ok {
		return heapMany{}, false
	}
	leaves, facts, ok := heapLeavesOf(r, target, inner)
	if !ok {
		return heapMany{}, false
	}
	r.always(facts...)
	return heapClosed(r, from, index, b.And(typed...), b.And(when...), a, small, leaves, p.e.Pos())
}

// heapClosed makes the chunks of leaves that were read for the constants index
// since the mark from.
func heapClosed(r *jumpRun, from thMark, index []*logic.Term, typed, when *logic.Term, a HeapAmount, small bool, leaves []heapLeaf, p token.Pos) (heapMany, bool) {
	b := r.logic()
	expand := thExpand(r, from, index)
	var failed error
	closed := func(t *logic.Term) *logic.Term {
		out, err := expand(t)
		if err != nil && failed == nil {
			failed = err
		}
		return out
	}
	typed, when = closed(typed), closed(when)
	if !small {
		a.t = closed(a.t)
	}
	refs := make([]*logic.Term, len(leaves))
	for i, c := range leaves {
		refs[i] = closed(c.loc.Ref.t)
	}
	if failed == nil {
		failed = thCloseFacts(r, from, index, expand, typed)
	}
	if failed != nil {
		heapRefuse(r, p, "%v", failed)
		return heapMany{}, false
	}
	when = b.And(typed, when)
	for _, c := range index {
		if !heapTyped(c, index, when) {
			heapRefuse(r, p, "permission for every value of a type that shares its sort with others")
			return heapMany{}, false
		}
	}
	out := heapMany{small: small}
	for i, c := range leaves {
		if refs[i].Op() != logic.OpApp || len(index) == 0 || len(thBoundIn(index, refs[i])) != len(index) {
			heapRefuse(r, p, "a quantified place that does not depend on every variable, or is a choice between places")
			return heapMany{}, false
		}
		l := HeapLoc{Ref: HeapRef{t: refs[i]}, Sort: c.loc.Sort}
		out.chunks = append(out.chunks, HeapQuantified(b, index, when, l, a))
	}
	return out, r.err == nil
}

// heapTyped reports whether a quantifier over the constant c means what its type
// says. All pointers have one sort here, and so have all slices and interfaces,
// while Gobra has a type for each shape: forall q *T :: acc(&q.x) would also
// speak of pointers to other types (F41, P28). thBound refuses pointers to
// structs and arrays; any other such index is admitted only if the condition
// equates it with a term without indices.
func heapTyped(c *logic.Term, index []*logic.Term, when *logic.Term) bool {
	if k := c.Sort().Kind(); k == logic.KindInt || k == logic.KindBool {
		return true
	}
	parts := []*logic.Term{when}
	if when.Op() == logic.OpAnd {
		parts = when.Args()
	}
	return slices.ContainsFunc(parts, func(t *logic.Term) bool {
		if t.Op() != logic.OpEq {
			return false
		}
		x, y := t.Args()[0], t.Args()[1]
		return x == c && len(thBoundIn(index, y)) == 0 || y == c && len(thBoundIn(index, x)) == 0
	})
}

// heapGainMany inhales the chunks. value gives the content of one, a term over
// its indices; without it the content is unknown. 0 <= p is recorded for every
// index before anything is known of the chunk.
func heapGainMany(r *jumpRun, s jumpState, q heapMany, value func(c HeapChunk) *logic.Term, at token.Position) jumpState {
	b := r.logic()
	for _, c := range q.chunks {
		if q.small { // one for all cells, as for a single wildcard that is gained
			c.Amount = HeapAmount{t: b.Fresh("heap-wild", heapRat())}
			r.define(c.Amount.t, b.Lt(heapZero(b), c.Amount.t))
		}
		var v *logic.Term
		if value != nil {
			v = value(c)
		}
		out, goals, facts := heapStoreOf(r, s, at).InhaleAll(c, v)
		if s = heapGained(r, s, at, goals); r.err != nil {
			return s
		}
		s = heapKnow(heapPut(s, out), facts)
	}
	return heapSettled(r, s, at)
}

// heapTakeMany exhales the chunks. An amount that is not known to be positive
// is refused: whether Viper then asks for injectivity is not known here.
func heapTakeMany(r *jumpRun, s jumpState, q heapMany, site string, at token.Position) (jumpState, bool) {
	for _, c := range q.chunks {
		if !q.small && c.Amount.IsPositive() != HeapYes {
			r.stop(unsupported(at, "heap: a quantified amount given up that is not a positive number"))
			return s, false
		}
		out, goals, facts := heapStoreOf(r, s, at).ExhaleAll(c, q.small)
		// The state does not keep this goal: the inverse says it better.
		if _, ok := heapCheck(r, s, failure(site, "qp_assertion_not_injective"), at, goals[0]); !ok {
			return s, false
		}
		var ok bool
		if s, ok = heapCheck(r, s, failure(site, "permission_error"), at, goals[1:]...); !ok {
			return s, false
		}
		s = heapKnow(heapPut(s, out), facts)
	}
	return heapSettled(r, s, at), r.err == nil
}

// heapInhaleForall gains forall x :: .. with permission in it.
func heapInhaleForall(r *jumpRun, e ast.Expr, s jumpState) jumpState {
	parts, ok := heapParts(r, e)
	if !ok {
		return s
	}
	for _, p := range parts {
		if p.pure {
			s = s.knowing(heapPure(r, e, p, s))
		} else if q, ok := heapOpen(r, p, s); ok {
			s = heapGainMany(r, s, q, nil, pos(r, p.e.Pos()))
		}
		if r.err != nil {
			return s
		}
	}
	return s
}

// heapExhaleForall gives it up. Values are read in read, as everywhere.
func heapExhaleForall(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (jumpState, bool) {
	parts, ok := heapParts(r, e)
	if !ok {
		return s, false
	}
	for _, p := range parts {
		read.facts = s.facts // what held on the left is known on the right
		if p.pure {
			s, ok = r.check(s, heapPure(r, e, p, read), reason, at)
		} else {
			var q heapMany
			if q, ok = heapOpen(r, p, read); ok {
				s, ok = heapTakeMany(r, s, q, heapSiteOf(reason), at)
			}
		}
		if !ok || r.err != nil {
			return s, false
		}
	}
	return s, true
}

// heapSliceCells are the elements of v below bound (getCellPerms,
// SliceEncoding.scala:243).
func heapSliceCells(r *jumpRun, v heapSlice, elem *feType, bound *logic.Term, a HeapAmount, small bool, p token.Pos) (heapMany, bool) {
	b := r.logic()
	from := thMark{names: r.terms.next, terms: b.Size()}
	i := b.Fresh("heap:i", logic.IntSort())
	loc, facts, err := HeapSliceElement(b, v.array, v.offset, i, heapAlen(b, v.array), v.elem, pos(r, p))
	if err != nil {
		r.stop(err)
		return heapMany{}, false
	}
	leaves, more, ok := heapLeaves(r, loc, elem, "", p)
	if !ok {
		return heapMany{}, false
	}
	r.always(append(facts, more...)...)
	when := b.And(b.Le(b.Int(0), i), b.Lt(i, bound))
	return heapClosed(r, from, []*logic.Term{i}, b.True(), when, a, small, leaves, p)
}

// heapAccSlice reads acc(s, p) of a slice: its elements up to the length.
func heapAccSlice(r *jumpRun, e ast.Expr, read jumpState) (heapMany, bool) {
	target, amount, is := heapAcc(e)
	if !is {
		heapRefuse(r, e.Pos(), "a malformed acc")
		return heapMany{}, false
	}
	a, small, ok := heapAmountTerm(r, amount, read, pos(r, e.Pos()))
	if !ok {
		return heapMany{}, false
	}
	v, ok := heapSliceValue(r, target, read)
	if !ok {
		return heapMany{}, false
	}
	return heapSliceCells(r, v, feUnder(feSingle(feTypeOf(r, target))).Elem, v.length, a, small, e.Pos())
}

func heapInhaleSlice(r *jumpRun, e ast.Expr, s jumpState) jumpState {
	q, ok := heapAccSlice(r, e, s)
	if !ok {
		return s
	}
	return heapGainMany(r, s, q, nil, pos(r, e.Pos()))
}

func heapExhaleSlice(r *jumpRun, e ast.Expr, read, s jumpState, reason string, at token.Position) (jumpState, bool) {
	q, ok := heapAccSlice(r, e, read)
	if !ok {
		return s, false
	}
	return heapTakeMany(r, s, q, heapSiteOf(reason), at)
}

// heapMakeMany is make([]T, length, capacity) for any numbers: a slice of which
// only these are known, all cells up to the capacity, and zeros up to the length
// (SliceEncoding.scala:158-212). The numbers are asked for first, as one
// assertion, whose failure has an id without a reason.
func heapMakeMany(r *jumpRun, elem *feType, length, capacity *logic.Term, s jumpState, p token.Pos) (any, jumpState) {
	b, at := r.logic(), pos(r, p)
	proper := b.And(b.Le(b.Int(0), length), b.Le(b.Int(0), capacity), b.Le(length, capacity))
	s, ok := heapCheck(r, s, gobraReason+"make_precondition_error", at, proper)
	if !ok || r.err != nil {
		return sliceNum(0), s
	}
	v := heapSliceOf(r, b.Fresh("heap:slice", heapSliceSort()), heapElemSort(r, elem, p))
	s = heapKnow(s, []*logic.Term{b.Eq(v.capacity, capacity), b.Eq(v.length, length)})
	q, ok := heapSliceCells(r, v, elem, v.capacity, HeapFull(b), false, p)
	if !ok {
		return sliceNum(0), s
	}
	s = heapGainMany(r, s, q, func(c HeapChunk) *logic.Term {
		unknown := b.Apply(heapNewFunc(b, "value", c.Loc.Sort), c.Loc.Ref.t)
		return b.Ite(b.Lt(c.Many.Index[0], v.length), heapZeroOf(r, c.Loc.Sort), unknown)
	}, at)
	return v, s
}

// heapToSlice is T(x) for a slice type T. From another slice type it changes
// nothing. []byte(s) of a string is a new slice of the same length, with every
// element held and equal to the byte of s (StringEncoding.scala, statement);
// nothing is said of its capacity.
func heapToSlice(r *jumpRun, e ast.Expr, s jumpState) (any, jumpState) {
	x := feUnparen(e).(*ast.CallExpr)
	to := feSingle(feTypeOf(r, x))
	if len(x.Args) != 1 || feBad(to) || feBad(feSingle(feTypeOf(r, x.Args[0]))) {
		heapRefuse(r, e.Pos(), "a conversion that was not checked")
		return sliceNum(0), s
	}
	elem, from := feUnder(to).Elem, feUnder(feSingle(feTypeOf(r, x.Args[0])))
	if from.Kind == feUnder(to).Kind {
		v, _ := heapSliceValue(r, x.Args[0], s)
		return v, s
	}
	if from.Kind != "string" || feCanonical(feUnder(elem).Kind) != "uint8" {
		heapRefuse(r, e.Pos(), "a conversion of %s to %s", from, to)
		return sliceNum(0), s
	}
	str := tyStringTerm(r, x.Args[0], s)
	if str == nil {
		return sliceNum(0), s
	}
	b := r.logic()
	v := heapSliceOf(r, b.Fresh("heap:slice", heapSliceSort()), heapElemSort(r, elem, e.Pos()))
	s = heapKnow(s, []*logic.Term{b.Eq(v.length, tyLengthOf(r, str))})
	q, ok := heapSliceCells(r, v, elem, v.length, HeapFull(b), false, e.Pos())
	if !ok {
		return sliceNum(0), s
	}
	// The function that s[i] is (tyStringByte).
	content := b.Func("string byte", []*logic.Sort{tyStringSort, logic.IntSort()}, logic.IntSort())
	s = heapGainMany(r, s, q, func(c HeapChunk) *logic.Term {
		return b.Apply(content, str, c.Many.Index[0])
	}, pos(r, e.Pos()))
	return v, s
}
