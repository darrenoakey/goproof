// Source: Scala 2.13.18 collection.Set.scala:244,
// immutable.TreeSet.scala:53,173-184,
// immutable.RedBlackTree.scala:1125,1131-1197,1213-1222.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
//
// Dormant exact TreeSet.concat for the retained actual source ordering
// objects. The same-order split/join union is NOT a substitute for the
// distinct-order generic iterator branch, nor vice versa.
package scalasorted

// Black height counts the null leaf as one, matching the source local h.
func blackHeight[A any](t *tree[A]) int {
	h := 1
	for t != nil {
		if !t.red {
			h++
		}
		t = t.left
	}
	return h
}

// Rank is derived from black height, not the cardinality of the subtree.
func rank[A any](t *tree[A], bh int) int {
	if t == nil {
		return 0
	}
	if !t.red {
		return 2 * (bh - 1)
	}
	return 2*bh - 1
}

// joinRight/Left descend the appropriate spine using the black height
// of its child and the opposite rank. Source RedTree/BlackTree are fresh
// nodes (not insertion rotations); the red-grandchild tests are exact.
func joinRight[A any](tl *tree[A], k A, tr *tree[A], bhtl, rtr int) *tree[A] {
	rtl := rank(tl, bhtl)
	if rtl == (rtr/2)*2 {
		return makeTree(k, tl, tr, true)
	}
	tlBlack := tl != nil && !tl.red
	bhtlr := bhtl
	if tlBlack {
		bhtlr--
	}
	ttr := joinRight(tl.right, k, tr, bhtlr, rtr)
	if tlBlack && red(ttr) && red(ttr.right) {
		return makeTree(ttr.key, makeTree(tl.key, tl.left, ttr.left, false), blacken(ttr.right), true)
	}
	return makeTree(tl.key, tl.left, ttr, !tlBlack)
}
func joinLeft[A any](tl *tree[A], k A, tr *tree[A], rtl, bhtr int) *tree[A] {
	rtr := rank(tr, bhtr)
	if rtr == (rtl/2)*2 {
		return makeTree(k, tl, tr, true)
	}
	trBlack := tr != nil && !tr.red
	bhtrl := bhtr
	if trBlack {
		bhtrl--
	}
	ttl := joinLeft(tl, k, tr.left, rtl, bhtrl)
	if trBlack && red(ttl) && red(ttl.left) {
		return makeTree(ttl.key, blacken(ttl.left), makeTree(tr.key, ttl.right, tr.right, false), true)
	}
	return makeTree(tr.key, ttl, tr.right, !trBlack)
}

func join[A any](tl *tree[A], k A, tr *tree[A]) *tree[A] {
	bhtl, bhtr := blackHeight(tl), blackHeight(tr)
	if bhtl > bhtr {
		tt := joinRight(tl, k, tr, bhtl, rank(tr, bhtr))
		if red(tt) && red(tt.right) {
			return blacken(tt)
		}
		return tt
	} else if bhtr > bhtl {
		tt := joinLeft(tl, k, tr, rank(tl, bhtl), bhtr)
		if red(tt) && red(tt.left) {
			return blacken(tt)
		}
		return tt
	}
	// Source mkTree(isBlack = isRedTree(tl) || isRedTree(tr)).
	return makeTree(k, tl, tr, !(red(tl) || red(tr)))
}

type splitResult[A any] struct {
	left, found, right *tree[A]
	key                A
}

// split compares incoming right key with actual left tree key even when
// both are the same reference; unlike upd, there is no key identity
// shortcut. Compare-zero returns the left key representative, not k2.
// On a missing key it returns k2 exactly. Join uses source tree keys.
func split[A any](t *tree[A], k2 A, ops *Ops[A]) (splitResult[A], bool) {
	if t == nil {
		return splitResult[A]{key: k2}, true
	}
	cmp, known := ops.compare(k2, t.key)
	if !known {
		return splitResult[A]{}, false
	}
	if cmp == 0 {
		return splitResult[A]{left: t.left, found: t, right: t.right, key: t.key}, true
	}
	if cmp < 0 {
		s, known := split(t.left, k2, ops)
		if !known {
			return splitResult[A]{}, false
		}
		return splitResult[A]{left: s.left, found: s.found, right: join(s.right, t.key, t.right), key: s.key}, true
	}
	s, known := split(t.right, k2, ops)
	if !known {
		return splitResult[A]{}, false
	}
	return splitResult[A]{left: join(t.left, t.key, s.left), found: s.found, right: s.right, key: s.key}, true
}

// _union checks actual tree identity before allocating and processes the
// left recursive union before the right. The source map value comes
// from t2, but TreeSet value is null and not a second key; split's k1
// preserves the left actual key when compare-zero, right key otherwise.
func unionTree[A any](t1, t2 *tree[A], ops *Ops[A]) (*tree[A], bool) {
	if t1 == nil || t1 == t2 {
		return t2, true
	}
	if t2 == nil {
		return t1, true
	}
	s, known := split(t1, t2.key, ops)
	if !known {
		return nil, false
	}
	tl, known := unionTree(s.left, t2.left, ops)
	if !known {
		return nil, false
	}
	tr, known := unionTree(s.right, t2.right, ops)
	if !known {
		return nil, false
	}
	return join(tl, s.key, tr), true
}

// Concat mirrors the concrete TreeSet.concat selected by SortedSet.++.
// Ordering.ordered uses a fresh anonymous object per independent source
// SortedSet(...) construction; even identical Type.compare code has
// distinct ordering identity. The same-order optimization is selected
// only for the exact retained source Ordering object. Otherwise use the
// original right in-order iterator and RB.update(overwrite=false) under
// the LEFT ordering, blackening after each insertion. No sorting or
// order-equivalence shortcut. Both branches retain left representatives
// on equal keys and preserve source newSetOrSelf object identity.
func Concat[A any](left, right Set[A]) (Set[A], bool) {
	if !left.Valid() || !right.Valid() {
		return Set[A]{}, false
	}
	if left.ops == right.ops {
		root, known := unionTree(left.root, right.root, left.ops)
		if !known {
			return Set[A]{}, false
		}
		return left.newSetOrSelf(blacken(root)), true
	}
	root := left.root
	if !right.Each(func(key A) bool {
		next, known := upd(root, key, left.ops)
		if !known {
			return false
		}
		root = blacken(next)
		return true
	}) {
		return Set[A]{}, false
	}
	return left.newSetOrSelf(root), true
}

// ConcatSingleton is the actual generic TreeSet.concat iterator branch
// for the freshly constructed immutable Set1(key) in v union Set(k).
// That input is deliberately not a TreeSet: do not allocate a synthetic
// ordering or select RB.union merely because the key has the same type.
func ConcatSingleton[A any](left Set[A],key A)(Set[A],bool){
    if !left.Valid(){return Set[A]{},false}
    next,known:=upd(left.root,key,left.ops)
    if !known{return Set[A]{},false}
    return left.newSetOrSelf(blacken(next)),true
}
