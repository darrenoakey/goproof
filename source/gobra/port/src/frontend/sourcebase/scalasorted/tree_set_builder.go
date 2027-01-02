// Source: Scala 2.13.18 immutable.TreeSet.scala:260-295,
// immutable.RedBlackTree.scala:60-168,585-675,778-792,
// collection.StrictOptimizedSortedSetOps.scala:33-34,
// StrictOptimizedIterableOps.scala:115-122, mutable.Growable.scala:57-69.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// https://www.apache.org/licenses/LICENSE-2.0
//
// Dormant actual TreeSetBuilder for SortedSet.flatMap. This is NOT
// TreeSet.from, and does not blacken after each mutable insertion.
package scalasorted

// Source mutable tree stores only its color until makeImmutable supplies
// subtree count. Published immutable nodes can be shared with other sets;
// a subsequent mutation must allocate a private copy.
func mutableTree[A any](key A, left, right *tree[A], red bool) *tree[A] {
	return &tree[A]{key: key, left: left, right: right, red: red, mutable: true}
}
func mutableWithChildren[A any](t, left, right *tree[A]) *tree[A] {
	if t.left == left && t.right == right {
		return t
	}
	if t.mutable {
		t.left = left
		t.right = right
		return t
	}
	return mutableTree(t.key, left, right, t.red)
}
func mutableBlackWithChildren[A any](t, left, right *tree[A]) *tree[A] {
	if t.left == left && t.right == right && !t.red {
		return t
	}
	if t.mutable {
		t.red = false
		t.left = left
		t.right = right
		return t
	}
	return mutableTree(t.key, left, right, false)
}
func mutableBlack[A any](t *tree[A]) *tree[A] {
	if !t.red {
		return t
	}
	return mutableBlackWithChildren(t, t.left, t.right)
}

// Source Tree.makeImmutable recursively publishes mutable nodes only;
// borrowed immutable subtrees keep their original references/counts.
func makeImmutable[A any](t *tree[A]) {
	if t == nil || !t.mutable {
		return
	}
	makeImmutable(t.left)
	makeImmutable(t.right)
	t.count = 1 + size(t.left) + size(t.right)
	t.mutable = false
}

func beforePublish[A any](t *tree[A]) *tree[A] {
	if t == nil {
		return nil
	}
	if t.mutable {
		res := mutableBlack(t)
		makeImmutable(res)
		// The original releaseFence publishes JVM memory. This dormant
		// builder and result are used in the synchronous source operation;
		// no concurrent builder/reader lifetime is activated here.
		return res
	}
	return blacken(t)
}

// Mutable balance intentionally has NO unchanged-child identity shortcut:
// the child can have been mutated in place. Capture the source grandchild
// references before mutating any involved nodes and preserve branch order.
func mutableBalanceLeft[A any](t, newLeft *tree[A]) *tree[A] {
	if red(newLeft) {
		newLeftLeft, newLeftRight := newLeft.left, newLeft.right
		if red(newLeftLeft) {
			resultLeft := mutableBlack(newLeftLeft)
			resultRight := mutableBlackWithChildren(t, newLeftRight, t.right)
			return mutableWithChildren(newLeft, resultLeft, resultRight)
		} else if red(newLeftRight) {
			newLeftRightRight := newLeftRight.right
			resultLeft := mutableBlackWithChildren(newLeft, newLeftLeft, newLeftRight.left)
			resultRight := mutableBlackWithChildren(t, newLeftRightRight, t.right)
			return mutableWithChildren(newLeftRight, resultLeft, resultRight)
		} else {
			return mutableWithChildren(t, newLeft, t.right)
		}
	} else {
		return mutableWithChildren(t, newLeft, t.right)
	}
}

func mutableBalanceRight[A any](t, newRight *tree[A]) *tree[A] {
	if red(newRight) {
		newRightLeft := newRight.left
		if red(newRightLeft) {
			resultLeft := mutableBlackWithChildren(t, t.left, newRightLeft.left)
			resultRight := mutableBlackWithChildren(newRight, newRightLeft.right, newRight.right)
			return mutableWithChildren(newRightLeft, resultLeft, resultRight)
		} else {
			newRightRight := newRight.right
			if red(newRightRight) {
				resultLeft := mutableBlackWithChildren(t, t.left, newRightLeft)
				resultRight := mutableBlack(newRightRight)
				return mutableWithChildren(newRight, resultLeft, resultRight)
			} else {
				return mutableWithChildren(t, t.left, newRight)
			}
		}
	} else {
		return mutableWithChildren(t, t.left, newRight)
	}
}

// RedBlackTree.SetHelper.mutableUpd. Identity precedes comparison and
// compare-zero retains the actual old key. No root blackening here.
func mutableUpd[A any](t *tree[A], k A, ops *Ops[A]) (*tree[A], bool) {
	if t == nil {
		return mutableTree(k, nil, nil, true), true
	}
	same, known := ops.same(k, t.key)
	if !known {
		return nil, false
	}
	if same {
		return t, true
	}
	cmp, known := ops.compare(k, t.key)
	if !known {
		return nil, false
	}
	if cmp < 0 {
		next, known := mutableUpd(t.left, k, ops)
		if !known {
			return nil, false
		}
		return mutableBalanceLeft(t, next), true
	} else if cmp > 0 {
		next, known := mutableUpd(t.right, k, ops)
		if !known {
			return nil, false
		}
		return mutableBalanceRight(t, next), true
	}
	return t, true
}

// Actual reusable mutable builder, one synchronous reference object.
// A technical refusal poisons this construction, since the original
// source exception would escape rather than publish a partial result.
type Builder[A any] struct {
	self   *Builder[A]
	tree   *tree[A]
	ops    *Ops[A]
	failed bool
}

func NewBuilder[A any](ops *Ops[A]) (*Builder[A], bool) {
	if ops == nil || ops.same == nil || ops.compare == nil {
		return nil, false
	}
	b := &Builder[A]{ops: ops}
	b.self = b
	return b, true
}
func (b *Builder[A]) valid() bool { return b != nil && b.self == b && b.ops != nil && !b.failed }
func (b *Builder[A]) Add(key A) bool {
	if !b.valid() {
		return false
	}
	next, known := mutableUpd(b.tree, key, b.ops)
	if !known {
		b.failed = true
		return false
	}
	b.tree = next
	return true
}

// Exact TreeSetBuilder.addAll branch for the actual trans callback's
// returned TreeSet. Same retained ordering: borrow its immutable tree if
// empty, else force beforePublish on the current private tree and call
// same-order RB.union. Different ordering: Growable.addAll visits the
// actual right iterator and calls mutableUpd individually (no per-key
// blacken). Actual trans never returns TreeMap; that independent source
// overload is not selected or emulated here.
func (b *Builder[A]) AddSet(xs Set[A]) bool {
	if !b.valid() {
		return false
	}
	if !xs.Valid() {
		b.failed = true
		return false
	}
	if xs.ops == b.ops {
		if b.tree == nil {
			b.tree = xs.root
			return true
		}
		next, known := unionTree(beforePublish(b.tree), xs.root, b.ops)
		if !known {
			b.failed = true
			return false
		}
		b.tree = blacken(next)
		return true
	}
	if !xs.Each(func(key A) bool { return b.Add(key) }) {
		b.failed = true
		return false
	}
	return true
}

// Generic IterableOnce sequence branch when a known sequence is supplied;
// no claim of mutable self-iterator/TreeMap handling.
func (b *Builder[A]) AddValues(xs []A) bool {
	if !b.valid() {
		return false
	}
	for _, key := range xs {
		if !b.Add(key) {
			return false
		}
	}
	return true
}

func (b *Builder[A]) Clear() bool {
	if !b.valid() {
		return false
	}
	b.tree = nil
	return true
}

// Source result makes an actual new TreeSet wrapper even when its root
// is borrowed or equal to a previously published result. Subsequent
// builder changes copy immutable nodes instead of mutating that result.
func (b *Builder[A]) Result() (Set[A], bool) {
	if !b.valid() {
		return Set[A]{}, false
	}
	root := beforePublish(b.tree)
	return Set[A]{root: root, ops: b.ops, identity: &setIdentity{}, valid: true}, true
}

// StrictOptimizedSortedSetOps.flatMap selects a fresh output builder with
// the actual implicit Ordering[B] (supplied by caller). For each actual
// input iterator key, execute f then addAll of that returned Set before
// the next source callback. Do not accumulate all callbacks or flatten
// and then select TreeSet.from; those have different observable demands.
func FlatMap[A, B any](input Set[A], output *Ops[B], f func(A) (Set[B], bool)) (Set[B], bool) {
	if !input.Valid() || f == nil {
		return Set[B]{}, false
	}
	builder, known := NewBuilder(output)
	if !known {
		return Set[B]{}, false
	}
	if !input.Each(func(key A) bool {
		values, known := f(key)
		if !known {
			return false
		}
		return builder.AddSet(values)
	}) {
		return Set[B]{}, false
	}
	return builder.Result()
}
