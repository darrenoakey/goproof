package logic

import "slices"

// kinded reports whether t is usable and of one of the kinds.
func (b *Builder) kinded(t *Term, ks ...Kind) bool {
	if !b.usable(t) {
		return false
	}
	if !slices.Contains(ks, t.sort.kind) {
		b.fail("%s has sort %s, which this operation does not accept", t, t.sort)
		return false
	}
	return true
}

// sorted reports whether t is usable and of sort s.
func (b *Builder) sorted(t *Term, s *Sort) bool {
	if !b.usable(t) {
		return false
	}
	if !t.sort.Equal(s) {
		b.fail("%s has sort %s, not %s", t, t.sort, s)
		return false
	}
	return true
}

func (b *Builder) node(op Op, s *Sort, args ...*Term) *Term {
	return b.mk(Term{op: op, sort: s, args: args})
}

func (b *Builder) literal(op Op, whole func(*Sort) *Sort, elem *Sort, items []*Term) *Term {
	if elem.Kind() == KindInvalid {
		return b.fail("collection of an invalid sort")
	}
	for _, x := range items {
		if !b.sorted(x, elem) {
			return b.bad
		}
	}
	return b.node(op, whole(elem), slices.Clone(items)...)
}

// pair builds an operation on two collections of one sort and kind.
func (b *Builder) pair(op Op, k Kind, out *Sort, s, t *Term) *Term {
	if !b.kinded(s, k) || !b.sorted(t, s.sort) {
		return b.bad
	}
	if out == nil {
		out = s.sort
	}
	return b.node(op, out, s, t)
}

// member builds an operation on a collection and a possible element or key.
func (b *Builder) member(op Op, k Kind, out *Sort, s, x *Term) *Term {
	if !b.kinded(s, k) || !b.sorted(x, s.sort.a) {
		return b.bad
	}
	return b.node(op, out, s, x)
}

// indexed builds an operation on a sequence and an integer.
func (b *Builder) indexed(op Op, s, i *Term, element bool) *Term {
	if !b.kinded(s, KindSeq) || !b.sorted(i, intSort) {
		return b.bad
	}
	if element {
		return b.node(op, s.sort.a, s, i)
	}
	return b.node(op, s.sort, s, i)
}

func (b *Builder) unary(op Op, k Kind, s *Term, out func(*Sort) *Sort) *Term {
	if !b.kinded(s, k) {
		return b.bad
	}
	return b.node(op, out(s.sort), s)
}

func toInt(*Sort) *Sort { return intSort }

// SeqLit is the sequence of the given items.
func (b *Builder) SeqLit(elem *Sort, items ...*Term) *Term {
	return b.literal(OpSeqLit, SeqOf, elem, items)
}

// SeqRange is lo, lo+1, ..., hi-1, and empty if hi <= lo.
func (b *Builder) SeqRange(lo, hi *Term) *Term {
	if !b.sorted(lo, intSort) || !b.sorted(hi, intSort) {
		return b.bad
	}
	return b.node(OpSeqRange, SeqOf(intSort), lo, hi)
}

// SeqLen is the length.
func (b *Builder) SeqLen(s *Term) *Term { return b.unary(OpSeqLen, KindSeq, s, toInt) }

// SeqAt is the element at position i, unspecified when out of range.
func (b *Builder) SeqAt(s, i *Term) *Term { return b.indexed(OpSeqAt, s, i, true) }

// SeqConcat is s followed by t.
func (b *Builder) SeqConcat(s, t *Term) *Term { return b.pair(OpSeqConcat, KindSeq, nil, s, t) }

// SeqTake is the first n items, with n clamped to 0..len(s).
func (b *Builder) SeqTake(s, n *Term) *Term { return b.indexed(OpSeqTake, s, n, false) }

// SeqDrop is all but the first n items, with n clamped to 0..len(s).
func (b *Builder) SeqDrop(s, n *Term) *Term { return b.indexed(OpSeqDrop, s, n, false) }

// SeqUpdate replaces the item at i, and is s when i is out of range.
func (b *Builder) SeqUpdate(s, i, v *Term) *Term {
	if !b.kinded(s, KindSeq) || !b.sorted(i, intSort) || !b.sorted(v, s.sort.a) {
		return b.bad
	}
	return b.node(OpSeqUpdate, s.sort, s, i, v)
}

// SeqHas says that x is an item of s.
func (b *Builder) SeqHas(s, x *Term) *Term { return b.member(OpSeqHas, KindSeq, boolSort, s, x) }

// SetLit is the set of the given items.
func (b *Builder) SetLit(elem *Sort, items ...*Term) *Term {
	return b.literal(OpSetLit, SetOf, elem, items)
}

// SetRange is the set of integers i with lo <= i < hi.
func (b *Builder) SetRange(lo, hi *Term) *Term { return b.SeqToSet(b.SeqRange(lo, hi)) }

// SetUnion is union.
func (b *Builder) SetUnion(s, t *Term) *Term { return b.pair(OpSetUnion, KindSet, nil, s, t) }

// SetInter is intersection.
func (b *Builder) SetInter(s, t *Term) *Term { return b.pair(OpSetInter, KindSet, nil, s, t) }

// SetMinus is difference.
func (b *Builder) SetMinus(s, t *Term) *Term { return b.pair(OpSetMinus, KindSet, nil, s, t) }

// SetSubset is inclusion, not necessarily strict.
func (b *Builder) SetSubset(s, t *Term) *Term {
	return b.pair(OpSetSubset, KindSet, boolSort, s, t)
}

// SetHas is membership.
func (b *Builder) SetHas(s, x *Term) *Term { return b.member(OpSetHas, KindSet, boolSort, s, x) }

// SetCard is the number of elements.
func (b *Builder) SetCard(s *Term) *Term { return b.unary(OpSetCard, KindSet, s, toInt) }

// SeqToSet is the set of items of a sequence.
func (b *Builder) SeqToSet(s *Term) *Term {
	return b.unary(OpSeqToSet, KindSeq, s, func(s *Sort) *Sort { return SetOf(s.a) })
}

// BagToSet is the set of elements with a positive count.
func (b *Builder) BagToSet(m *Term) *Term {
	return b.unary(OpBagToSet, KindBag, m, func(s *Sort) *Sort { return SetOf(s.a) })
}

// BagLit is the multiset of the given items, with repetition.
func (b *Builder) BagLit(elem *Sort, items ...*Term) *Term {
	return b.literal(OpBagLit, MultisetOf, elem, items)
}

// BagUnion adds counts.
func (b *Builder) BagUnion(m, n *Term) *Term { return b.pair(OpBagUnion, KindBag, nil, m, n) }

// BagInter takes the lesser count.
func (b *Builder) BagInter(m, n *Term) *Term { return b.pair(OpBagInter, KindBag, nil, m, n) }

// BagMinus subtracts counts, stopping at zero.
func (b *Builder) BagMinus(m, n *Term) *Term { return b.pair(OpBagMinus, KindBag, nil, m, n) }

// BagSubset says that no count in m exceeds that in n.
func (b *Builder) BagSubset(m, n *Term) *Term {
	return b.pair(OpBagSubset, KindBag, boolSort, m, n)
}

// BagCount is the number of occurrences of x.
func (b *Builder) BagCount(m, x *Term) *Term { return b.member(OpBagCount, KindBag, intSort, m, x) }

// BagCard is the sum of all counts.
func (b *Builder) BagCard(m *Term) *Term { return b.unary(OpBagCard, KindBag, m, toInt) }

// SeqToBag counts the items of a sequence.
func (b *Builder) SeqToBag(s *Term) *Term {
	return b.unary(OpSeqToBag, KindSeq, s, func(s *Sort) *Sort { return MultisetOf(s.a) })
}

// SetToBag counts each element of a set once.
func (b *Builder) SetToBag(s *Term) *Term {
	return b.unary(OpSetToBag, KindSet, s, func(s *Sort) *Sort { return MultisetOf(s.a) })
}

// None is the absent option.
func (b *Builder) None(elem *Sort) *Term { return b.literal(OpNone, OptionOf, elem, nil) }

// Some is the present option.
func (b *Builder) Some(x *Term) *Term {
	if !b.usable(x) {
		return b.bad
	}
	return b.node(OpSome, OptionOf(x.sort), x)
}

// IsSome says that an option is present.
func (b *Builder) IsSome(o *Term) *Term {
	if !b.kinded(o, KindOption) {
		return b.bad
	}
	if o.op == OpSome || o.op == OpNone {
		return b.Bool(o.op == OpSome)
	}
	return b.node(OpIsSome, boolSort, o)
}

// Get is the content of an option, unspecified when absent.
func (b *Builder) Get(o *Term) *Term {
	if !b.kinded(o, KindOption) {
		return b.bad
	}
	if o.op == OpSome {
		return o.args[0]
	}
	return b.node(OpGet, o.sort.a, o)
}

// DictEmpty is the dictionary without keys.
func (b *Builder) DictEmpty(key, value *Sort) *Term {
	s := DictOf(key, value)
	if s.kind == KindInvalid {
		return b.fail("dictionary of an invalid sort")
	}
	return b.node(OpDictEmpty, s)
}

// DictPut adds or replaces the entry for k.
func (b *Builder) DictPut(d, k, v *Term) *Term { return b.write(OpDictPut, KindDict, d, k, v) }

func (b *Builder) write(op Op, kind Kind, d, k, v *Term) *Term {
	if !b.kinded(d, kind) || !b.sorted(k, d.sort.a) || !b.sorted(v, d.sort.b) {
		return b.bad
	}
	return b.node(op, d.sort, d, k, v)
}

func (b *Builder) read(op Op, kind Kind, d, k *Term) *Term {
	if !b.kinded(d, kind) || !b.sorted(k, d.sort.a) {
		return b.bad
	}
	return b.node(op, d.sort.b, d, k)
}

// DictKeys is the set of keys.
func (b *Builder) DictKeys(d *Term) *Term {
	return b.unary(OpDictKeys, KindDict, d, func(s *Sort) *Sort { return SetOf(s.a) })
}

// DictGet is the entry for k, unspecified when k is not a key.
func (b *Builder) DictGet(d, k *Term) *Term { return b.read(OpDictGet, KindDict, d, k) }

// ArrayFill maps every key to v.
func (b *Builder) ArrayFill(key *Sort, v *Term) *Term {
	if !b.usable(v) {
		return b.bad
	}
	s := ArrayOf(key, v.sort)
	if s.kind == KindInvalid {
		return b.fail("array of an invalid sort")
	}
	return b.node(OpArrayFill, s, v)
}

// Select is the entry for k.
func (b *Builder) Select(a, k *Term) *Term { return b.read(OpSelect, KindArray, a, k) }

// Store replaces the entry for k.
func (b *Builder) Store(a, k, v *Term) *Term { return b.write(OpStore, KindArray, a, k, v) }
