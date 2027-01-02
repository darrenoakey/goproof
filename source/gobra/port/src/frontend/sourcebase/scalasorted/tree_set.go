// Source: Scala 2.13.18 collection.Factory.scala, immutable.SortedSet.scala,
// immutable.TreeSet.scala:242-257, immutable.RedBlackTree.scala:190,328,
// 341-437, Tree.black/blackWith/withLeftRight and keysIterator.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
//
// Dormant exact SortedSet.apply on an already-produced unsorted Seq.
// No native sorting or alternate comparator-equivalence container.
package scalasorted

// Ops supplies actual source AnyRef.eq and Ordering.compare, separately.
// The Ops reference is also the source Ordering object's identity for
// this domain: Scala 2.13.18 Ordering.ordered constructs a new anonymous
// Ordering without an equals override on every implicit construction.
// Reuse this exact object only where the source reuses its ordering;
// equal callback code or equal comparison results do not establish that.
// Refusal of an unavailable concrete source operand is not inequality.
type Ops[A any] struct {
	same    func(A, A) (bool, bool)
	compare func(A, A) (int, bool)
}

func NewOps[A any](same func(A, A) (bool, bool), compare func(A, A) (int, bool)) (*Ops[A], bool) {
	if same == nil || compare == nil {
		return nil, false
	}
	return &Ops[A]{same: same, compare: compare}, true
}

type tree[A any] struct {
	key         A
	left, right *tree[A]
	red         bool
	mutable     bool // builder-private until beforePublish
	count       int
}

func size[A any](t *tree[A]) int {
	if t == nil {
		return 0
	}
	return t.count
}
func red[A any](t *tree[A]) bool { return t != nil && t.red }
func makeTree[A any](key A, left, right *tree[A], red bool) *tree[A] {
	return &tree[A]{key: key, left: left, right: right, red: red, count: 1 + size(left) + size(right)}
}
func withChildren[A any](t, left, right *tree[A]) *tree[A] {
	if t.left == left && t.right == right {
		return t
	}
	return makeTree(t.key, left, right, t.red)
}
func blackWithChildren[A any](t, left, right *tree[A]) *tree[A] {
	if !t.red && t.left == left && t.right == right {
		return t
	}
	return makeTree(t.key, left, right, false)
}
func blacken[A any](t *tree[A]) *tree[A] {
	if t == nil || !t.red {
		return t
	}
	return blackWithChildren(t, t.left, t.right)
}

// balanceLeft/Right are the exact immutable RedBlackTree source branches:
// the changed-child identity test precedes color and the left-grandchild
// branch precedes the right-grandchild branch. The selected existing red
// root of the rotation retains its key representative and its red color.
func balanceLeft[A any](t, newLeft *tree[A]) *tree[A] {
	if t.left == newLeft {
		return t
	}
	if red(newLeft) {
		newLeftLeft, newLeftRight := newLeft.left, newLeft.right
		if red(newLeftLeft) {
			resultLeft := blacken(newLeftLeft)
			resultRight := blackWithChildren(t, newLeftRight, t.right)
			return withChildren(newLeft, resultLeft, resultRight)
		} else if red(newLeftRight) {
			resultLeft := blackWithChildren(newLeft, newLeftLeft, newLeftRight.left)
			resultRight := blackWithChildren(t, newLeftRight.right, t.right)
			return withChildren(newLeftRight, resultLeft, resultRight)
		} else {
			return withChildren(t, newLeft, t.right)
		}
	} else {
		return withChildren(t, newLeft, t.right)
	}
}

func balanceRight[A any](t, newRight *tree[A]) *tree[A] {
	if t.right == newRight {
		return t
	}
	if red(newRight) {
		newRightLeft := newRight.left
		if red(newRightLeft) {
			resultLeft := blackWithChildren(t, t.left, newRightLeft.left)
			resultRight := blackWithChildren(newRight, newRightLeft.right, newRight.right)
			return withChildren(newRightLeft, resultLeft, resultRight)
		} else {
			newRightRight := newRight.right
			if red(newRightRight) {
				resultLeft := blackWithChildren(t, t.left, newRightLeft)
				resultRight := blacken(newRightRight)
				return withChildren(newRight, resultLeft, resultRight)
			} else {
				return withChildren(t, t.left, newRight)
			}
		}
	} else {
		return withChildren(t, t.left, newRight)
	}
}

// TreeSet.from passes overwrite=false, so the reference-identity or
// compare-zero branch returns the OLD tree/key, never the inserted key.
// An empty tree inserts without evaluating either source operation.
func upd[A any](t *tree[A], key A, ops *Ops[A]) (*tree[A], bool) {
	if t == nil {
		return makeTree(key, nil, nil, true), true
	}
	same, known := ops.same(key, t.key)
	if !known {
		return nil, false
	}
	if same {
		return t, true
	}
	cmp, known := ops.compare(key, t.key)
	if !known {
		return nil, false
	}
	if cmp < 0 {
		child, known := upd(t.left, key, ops)
		if !known {
			return nil, false
		}
		return balanceLeft(t, child), true
	} else if cmp > 0 {
		child, known := upd(t.right, key, ops)
		if !known {
			return nil, false
		}
		return balanceRight(t, child), true
	}
	return t, true
}

// Set is the immutable result of the actual source factory sequence
// branch. The tree and its representative references are not exposed for
// mutation. Its zero value is unavailable, not source SortedSet.empty.
type setIdentity struct{ _ byte } // distinct nonzero-sized object per TreeSet

type Set[A any] struct {
	root     *tree[A]
	ops      *Ops[A]
	identity *setIdentity
	valid    bool
}

func (s Set[A]) Valid() bool {
	return s.valid && s.ops != nil && s.identity != nil && (s.root == nil || !s.root.mutable)
}
func (s Set[A]) Len() int { return size(s.root) }

// Source TreeSet.newSetOrSelf returns the same Set object only if the
// result tree is identical to its old tree. Sharing a root alone does
// not make two independent TreeSet wrapper objects reference-identical.
func SameReference[A any](left, right Set[A]) (bool, bool) {
	if !left.Valid() || !right.Valid() {
		return false, false
	}
	return left.identity == right.identity, true
}

func (s Set[A]) newSetOrSelf(root *tree[A]) Set[A] {
	if s.root == root {
		return s
	}
	return Set[A]{root: root, ops: s.ops, identity: &setIdentity{}, valid: true}
}

// FromSeq implements SortedSet.apply(xs: _*) -> Delegate.apply ->
// TreeSet.apply -> EvidenceIterableFactory.from(xs). The actual input is
// a successful source Set.toSeq (not a SortedSet or Range); TreeSet.from
// enters the generic iterator loop, calling RB.update(overwrite=false)
// and blackening after every insertion. The separate mutable
// TreeSet.newBuilder algorithm is NOT this factory call.
func FromSeq[A any](values []A, ops *Ops[A]) (Set[A], bool) {
	if ops == nil || ops.same == nil || ops.compare == nil {
		return Set[A]{}, false
	}
	var root *tree[A]
	for _, key := range values {
		next, known := upd(root, key, ops)
		if !known {
			return Set[A]{}, false
		}
		root = blacken(next)
	}
	return Set[A]{root: root, ops: ops, identity: &setIdentity{}, valid: true}, true
}

// TreeSet.iterator uses keysIterator with no start bound. Advance in
// in-order through the retained actual keys without comparing or sorting
// again, preserving callback order and first compare-zero representatives.
func (s Set[A]) Each(visit func(A) bool) bool {
	if !s.Valid() || visit == nil {
		return false
	}
	var walk func(*tree[A]) bool
	walk = func(t *tree[A]) bool {
		if t == nil {
			return true
		}
		return walk(t.left) && visit(t.key) && walk(t.right)
	}
	return walk(s.root)
}

func (s Set[A]) Elements() ([]A, bool) {
	if !s.Valid() {
		return nil, false
	}
	out := make([]A, 0, s.Len())
	if !s.Each(func(key A) bool { out = append(out, key); return true }) {
		return nil, false
	}
	return out, true
}
