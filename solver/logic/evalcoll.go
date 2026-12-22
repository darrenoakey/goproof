package logic

import (
	"fmt"
	"math/big"
	"slices"
)

func countValue(n int) Value { return intValue(big.NewInt(int64(n))) }

// clamp maps an integer to 0..n.
func clamp(v Value, n int) int {
	i := v.num.Num()
	if i.Sign() <= 0 {
		return 0
	}
	if i.Cmp(big.NewInt(int64(n))) >= 0 {
		return n
	}
	return int(i.Int64())
}

func inside(v Value, n int) bool {
	i := v.num.Num()
	return i.Sign() >= 0 && i.Cmp(big.NewInt(int64(n))) < 0
}

func ones(n int) []*big.Int {
	out := make([]*big.Int, n)
	for i := range out {
		out[i] = big.NewInt(1)
	}
	return out
}

// collection evaluates OpSeqLit up to OpSeqToBag, from their definitions.
func (e *evaluator) collection(t *Term, xs []Value) (Value, error) {
	total := 0
	for _, x := range xs {
		if total += len(x.items); total > e.elements {
			return Value{}, fmt.Errorf("a collection of over %d elements: %w", e.elements, ErrUndecided)
		}
	}
	elem := t.sort.a // nil for operations which do not make a collection
	var s []Value
	if len(xs) > 0 {
		s = xs[0].items
	}
	keep := func(want bool) []Value {
		var out []Value
		for _, x := range s {
			if xs[1].has(x) == want {
				out = append(out, x)
			}
		}
		return out
	}
	switch t.op {
	case OpSeqLit:
		return SeqValue(elem, xs), nil
	case OpSeqRange:
		items, err := e.integers(xs[0].num.Num(), xs[1].num.Num())
		return SeqValue(elem, items), err
	case OpSeqLen, OpSetCard:
		return countValue(len(s)), nil
	case OpSeqAt:
		if !inside(xs[1], len(s)) {
			return e.partial(t, xs)
		}
		return s[clamp(xs[1], len(s))], nil
	case OpSeqConcat:
		return SeqValue(elem, slices.Concat(s, xs[1].items)), nil
	case OpSeqTake:
		return SeqValue(elem, s[:clamp(xs[1], len(s))]), nil
	case OpSeqDrop:
		return SeqValue(elem, s[clamp(xs[1], len(s)):]), nil
	case OpSeqUpdate:
		if !inside(xs[1], len(s)) {
			return xs[0], nil
		}
		items := slices.Clone(s)
		items[clamp(xs[1], len(s))] = xs[2]
		return SeqValue(elem, items), nil
	case OpSeqHas, OpSetHas:
		return BoolValue(xs[0].has(xs[1])), nil
	case OpSetLit:
		return SetValue(elem, xs), nil
	case OpSetUnion:
		return SetValue(elem, slices.Concat(s, xs[1].items)), nil
	case OpSetInter:
		return SetValue(elem, keep(true)), nil
	case OpSetMinus:
		return SetValue(elem, keep(false)), nil
	case OpSetSubset:
		return BoolValue(len(keep(false)) == 0), nil
	case OpSeqToSet, OpBagToSet:
		return SetValue(elem, s), nil
	case OpBagLit:
		return BagValue(elem, xs, ones(len(xs))), nil
	case OpSeqToBag, OpSetToBag:
		return BagValue(elem, s, ones(len(s))), nil
	case OpBagUnion:
		return BagValue(elem, slices.Concat(s, xs[1].items), slices.Concat(xs[0].counts, xs[1].counts)), nil
	case OpBagInter, OpBagMinus:
		counts := make([]*big.Int, len(s))
		for i, x := range s {
			mine, theirs := xs[0].counts[i], xs[1].count(x)
			if t.op == OpBagMinus {
				counts[i] = new(big.Int).Sub(mine, theirs)
			} else if mine.Cmp(theirs) < 0 {
				counts[i] = mine
			} else {
				counts[i] = theirs
			}
		}
		return BagValue(elem, s, counts), nil
	case OpBagSubset:
		for i, x := range s {
			if xs[0].counts[i].Cmp(xs[1].count(x)) > 0 {
				return BoolValue(false), nil
			}
		}
		return BoolValue(true), nil
	case OpBagCount:
		return intValue(xs[0].count(xs[1])), nil
	case OpBagCard:
		sum := new(big.Int)
		for _, n := range xs[0].counts {
			sum.Add(sum, n)
		}
		return intValue(sum), nil
	}
	return Value{}, fmt.Errorf("operation %d: %w", t.op, ErrUndecided)
}

// mapping evaluates options, dictionaries and arrays.
func (e *evaluator) mapping(t *Term, xs []Value) (Value, error) {
	switch t.op {
	case OpSetToBag:
		return e.collection(t, xs)
	case OpNone:
		return OptionValue(t.sort.a, nil), nil
	case OpSome:
		return OptionValue(t.sort.a, &xs[0]), nil
	case OpIsSome:
		return BoolValue(len(xs[0].items) == 1), nil
	case OpGet:
		if len(xs[0].items) == 0 {
			return e.partial(t, xs)
		}
		return xs[0].items[0], nil
	case OpDictEmpty:
		return Default(t.sort), nil
	case OpDictPut:
		return DictValue(t.sort.a, t.sort.b, append(slices.Clone(xs[0].items), xs[1]), append(slices.Clone(xs[0].entries), xs[2])), nil
	case OpDictKeys:
		return SetValue(t.sort.a, xs[0].items), nil
	case OpDictGet:
		if v, ok := xs[0].entry(xs[1]); ok {
			return v, nil
		}
		return e.partial(t, xs)
	case OpArrayFill:
		return ArrayValue(t.sort.a, t.sort.b, nil, nil, xs[0])
	case OpSelect:
		if v, ok := xs[0].entry(xs[1]); ok {
			return v, nil
		}
		return *xs[0].other, nil
	case OpStore:
		return ArrayValue(t.sort.a, t.sort.b, append(slices.Clone(xs[0].items), xs[1]), append(slices.Clone(xs[0].entries), xs[2]), *xs[0].other)
	}
	return Value{}, fmt.Errorf("operation %d: %w", t.op, ErrUndecided)
}
