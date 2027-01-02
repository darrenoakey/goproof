/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2009-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 relation/Relation.scala, relation/TreeRelation.scala and relation/Tree.scala.
//
// Scala's Tree enumerates children by reflecting over Product fields (TreeRelation.treeChildren).
// The port already has that traversal for the Gobra AST (ast/frontend/utility.Subnodes), so
// Tree takes the children function as a constructor argument and stays generic; sourcebase
// cannot import the AST package, which imports sourcebase.
//
// Scala maps iterate in unspecified order; so does Go. Where Kiama preserves insertion
// order in a Vector image, this port keeps slices, so relation images keep child order.
package sourcebase

import (
	"fmt"
	"strings"
	"sync"
)

// NodeNotInTreeException mirrors case class NodeNotInTreeException(t).
type NodeNotInTreeError struct{ Node any }

func (e *NodeNotInTreeError) Error() string { return fmt.Sprintf("node not in tree: %v", e.Node) }

// StructureIsNotATreeException mirrors case class StructureIsNotATreeException(msg).
type StructureIsNotATreeError struct{ Msg string }

func (e *StructureIsNotATreeError) Error() string { return e.Msg }

// Relation mirrors `class Relation[T, U](graph, inverseGraph)`. Kiama keys its graphs by
// identity (makeIdMemoiser). Go's comparable constraint excludes method-bearing interfaces
// such as a node interface, so keys are passed through identityKey: for the pointer dynamic
// types of AST nodes, any comparison is address equality, i.e. identity.
type Relation[T any, U any] struct {
	graph        *Memoiser[any, []U]
	inverseGraph *Memoiser[any, []T]
}

func identityKey[T any](t T) any { return any(t) }

func NewRelation[T any, U any]() *Relation[T, U] {
	return &Relation[T, U]{graph: NewMemoiser[any, []U](), inverseGraph: NewMemoiser[any, []T]()}
}

// Apply mirrors `apply(t) = graph.getOrDefault(t, emptyImage)`.
func (r *Relation[T, U]) Apply(t T) []U {
	if u, present, hasValue := r.graph.Get(identityKey(t)); present && hasValue {
		return u
	}
	return nil
}

// ContainsInDomain mirrors `containsInDomain(t) = graph.hasBeenComputedAt(t)`.
func (r *Relation[T, U]) ContainsInDomain(t T) bool { return r.graph.HasBeenComputedAt(identityKey(t)) }

// Domain mirrors `domain = graph.keys`.
func (r *Relation[T, U]) Domain() []T {
	keys := r.graph.Keys()
	out := make([]T, 0, len(keys))
	for _, k := range keys {
		out = append(out, k.(T))
	}
	return out
}

// Inverse mirrors `lazy val inverse`: the relation with graphs swapped.
func (r *Relation[T, U]) Inverse() *Relation[U, T] {
	return &Relation[U, T]{graph: r.inverseGraph, inverseGraph: r.graph}
}

// IsEmpty mirrors `isEmpty = graph.size() == 0`.
func (r *Relation[T, U]) IsEmpty() bool { return r.graph.Size() == 0 }

// Pair mirrors pair.unapplySeq: the matched key and the relation's image.
func (r *Relation[T, U]) Pair(t T) (T, []U) { return t, r.Apply(t) }

// Pairs mirrors `pairs: Vector[(T, U)]`.
func (r *Relation[T, U]) Pairs() []struct {
	First  T
	Second U
} {
	var out []struct {
		First  T
		Second U
	}
	for _, t := range r.Domain() {
		for _, u := range r.Apply(t) {
			out = append(out, struct {
				First  T
				Second U
			}{t, u})
		}
	}
	return out
}

// Put mirrors `put(t, u)`: append u to t's image and t to u's inverse image.
func (r *Relation[T, U]) Put(t T, u U) {
	cur := r.Apply(t)
	r.graph.Put(identityKey(t), append(append([]U(nil), cur...), u))
	inv := r.ApplyInverse(u)
	r.inverseGraph.Put(identityKey(u), append(append([]T(nil), inv...), t))
}

// ApplyInverse reads the inverse image of u (Kiama accesses inverseGraph directly).
func (r *Relation[T, U]) ApplyInverse(u U) []T {
	if t, present, hasValue := r.inverseGraph.Get(identityKey(u)); present && hasValue {
		return t
	}
	return nil
}

// TreeRelation mirrors `class TreeRelation[T](tree) extends Relation[T, T]`.
type TreeRelation[T any] struct {
	*Relation[T, T]
	tree      *Tree[T]
	inverseMu sync.Mutex
	inverse   *TreeRelation[T]
}

func newTreeRelation[T any](tree *Tree[T]) *TreeRelation[T] {
	r := &TreeRelation[T]{Relation: NewRelation[T, T](), tree: tree}
	// Make sure root is present.
	if !r.graph.HasBeenComputedAt(identityKey(tree.Root())) {
		r.graph.Put(identityKey(tree.Root()), nil)
	}
	if !r.inverseGraph.HasBeenComputedAt(identityKey(tree.Root())) {
		r.inverseGraph.Put(identityKey(tree.Root()), nil)
	}
	return r
}

// Set extends the image of t and registers all the nodes in both graphs.
func (r *TreeRelation[T]) Set(t T, us []T) {
	r.graph.Put(identityKey(t), append(append([]T(nil), r.Relation.Apply(t)...), us...))
	if !r.inverseGraph.HasBeenComputedAt(identityKey(t)) {
		r.inverseGraph.Put(identityKey(t), nil)
	}
	for _, u := range us {
		if !r.graph.HasBeenComputedAt(identityKey(u)) {
			r.graph.Put(identityKey(u), nil)
		}
		parents := r.ApplyInverse(u)
		r.inverseGraph.Put(identityKey(u), append(append([]T(nil), parents...), t))
	}
}

// Apply distinguishes a known node with no image from a node outside the tree.
func (r *TreeRelation[T]) Apply(t T) []T {
	if image, present, hasValue := r.graph.Get(identityKey(t)); present && hasValue {
		return image
	}
	panic(&NodeNotInTreeError{Node: t})
}

// Pair uses the tree relation's checked lookup, like Kiama's inherited extractor.
func (r *TreeRelation[T]) Pair(t T) (T, []T) { return t, r.Apply(t) }

// Inverse shares the two graphs and retains tree membership checks.
func (r *TreeRelation[T]) Inverse() *TreeRelation[T] {
	r.inverseMu.Lock()
	defer r.inverseMu.Unlock()
	if r.inverse == nil {
		r.inverse = &TreeRelation[T]{Relation: r.Relation.Inverse(), tree: r.tree, inverse: r}
	}
	return r.inverse
}

// childFromTree mirrors `childFromTree(tree)`: breadth-first from the root, setting each
// node's image to its children.
func childFromTree[T any](tree *Tree[T]) *TreeRelation[T] {
	relation := newTreeRelation(tree)
	pending := []T{tree.Root()}
	for len(pending) > 0 {
		l := pending[0]
		pending = pending[1:]
		next := tree.children(l)
		if len(next) > 0 {
			relation.Set(l, next)
			pending = append(pending, next...)
		}
	}
	return relation
}

// TreeShape mirrors `sealed trait TreeShape`; LeaveAlone is the default Gobra uses.
type TreeShape int

const (
	LeaveAlone TreeShape = iota
	CheckTree
	EnsureTree
)

// Tree mirrors `class Tree[T, +R <: T](val originalRoot, shape)`, specialized to R = T.
type Tree[T any] struct {
	originalRoot T
	shape        TreeShape
	// children is TreeRelation.treeChildren for the node type.
	children func(T) []T

	derivedMu     sync.Mutex
	childMu       sync.Mutex
	childRel      *TreeRelation[T]
	nodesDone     bool
	nodesValue    []T
	firstChildRel *TreeRelation[T]
	lastChildRel  *TreeRelation[T]
	nextRel       *TreeRelation[T]
	siblingRel    *TreeRelation[T]
}

func NewTree[T any](originalRoot T, children func(T) []T) *Tree[T] {
	return NewTreeWithShape(originalRoot, children, LeaveAlone)
}

func NewTreeWithShape[T any](originalRoot T, children func(T) []T, shape TreeShape) *Tree[T] {
	return &Tree[T]{originalRoot: originalRoot, children: children, shape: shape}
}

// OriginalRoot mirrors `val originalRoot`.
func (t *Tree[T]) OriginalRoot() T { return t.originalRoot }

// Root mirrors `lazy val root`: with EnsureTree the structure is cloned to a tree, else
// the original root.
func (t *Tree[T]) Root() T {
	if t.shape == EnsureTree {
		panic("Tree.EnsureTree shape is not translated: Gobra constructs its trees with LeaveAlone")
	}
	return t.originalRoot
}

// Child mirrors `lazy val child = childFromTree(tree)` (CheckTree validation included).
func (t *Tree[T]) Child() *TreeRelation[T] {
	t.childMu.Lock()
	defer t.childMu.Unlock()
	if t.childRel == nil {
		child := childFromTree(t)
		if t.shape == CheckTree {
			checkTreeChild(child)
		}
		// A failed initializer leaves this lazy value uninitialized.
		t.childRel = child
	}
	return t.childRel
}

// Validate the unpublished relation without entering Child again. As in Kiama's
// org/bitbucket/inkytonik/kiama/relation/Tree.scala, one exception reports every node that has
// multiple parents, each with all its ancestors indented by their level.
func checkTreeChild[T any](child *TreeRelation[T]) {
	var msg strings.Builder
	parent := child.Inverse()
	var addAncestors func(c T, ps []T, level int)
	addAncestors = func(c T, ps []T, level int) {
		for _, p := range ps {
			fmt.Fprintf(&msg, "%schild %d of %v\n", strings.Repeat("  ", level), indexInVector(child.Apply(p), c), p)
			addAncestors(p, parent.Apply(p), level+1)
		}
	}
	for _, c := range parent.Domain() {
		if ps := parent.Apply(c); len(ps) > 1 {
			fmt.Fprintf(&msg, "child %v has multiple parents:\n", c)
			addAncestors(c, ps, 1)
		}
	}
	if msg.Len() != 0 {
		panic(&StructureIsNotATreeError{Msg: msg.String()})
	}
}

// Nodes mirrors `lazy val nodes = child.domain` (org/bitbucket/inkytonik/kiama/relation/Tree.scala).
// It is computed once, so every caller sees the same order. Callers must not modify the result.
func (t *Tree[T]) Nodes() []T {
	t.derivedMu.Lock()
	defer t.derivedMu.Unlock()
	if !t.nodesDone {
		t.nodesValue = t.Child().Domain()
		t.nodesDone = true
	}
	return t.nodesValue
}

// WhenContains mirrors `whenContains[V](t, v)`.
func (t *Tree[T]) WhenContains(node T, v func() any) any {
	if any(t.Root()) == any(node) || t.Parent().ContainsInDomain(node) {
		return v()
	}
	panic(&NodeNotInTreeError{Node: node})
}

// mapChild mirrors `mapChild(f)`.
func (t *Tree[T]) mapChild(f func([]T) []T) *TreeRelation[T] {
	relation := newTreeRelation(t)
	for _, node := range t.Child().Domain() {
		relation.Set(node, f(t.Child().Apply(node)))
	}
	return relation
}

// FirstChild mirrors `lazy val firstChild = mapChild(_.take(1))`.
func (t *Tree[T]) FirstChild() *TreeRelation[T] {
	t.derivedMu.Lock()
	defer t.derivedMu.Unlock()
	if t.firstChildRel == nil {
		t.firstChildRel = t.mapChild(func(c []T) []T {
			if len(c) >= 1 {
				return c[:1]
			}
			return nil
		})
	}
	return t.firstChildRel
}

// LastChild mirrors `lazy val lastChild = mapChild(_.takeRight(1))`.
func (t *Tree[T]) LastChild() *TreeRelation[T] {
	t.derivedMu.Lock()
	defer t.derivedMu.Unlock()
	if t.lastChildRel == nil {
		t.lastChildRel = t.mapChild(func(c []T) []T {
			if len(c) >= 1 {
				return c[len(c)-1:]
			}
			return nil
		})
	}
	return t.lastChildRel
}

// Parent mirrors `lazy val parent = child.inverse`.
func (t *Tree[T]) Parent() *TreeRelation[T] { return t.Child().Inverse() }

// Next mirrors `lazy val next`.
func (t *Tree[T]) Next() *TreeRelation[T] {
	t.derivedMu.Lock()
	defer t.derivedMu.Unlock()
	if t.nextRel == nil {
		relation := newTreeRelation(t)
		relation.Set(t.Root(), nil)
		for _, node := range t.Child().Domain() {
			children := t.Child().Apply(node)
			if len(children) > 0 {
				for i := 0; i < len(children)-1; i++ {
					relation.Set(children[i], []T{children[i+1]})
				}
				relation.Set(children[len(children)-1], nil)
			}
		}
		t.nextRel = relation
	}
	return t.nextRel
}

// Prev mirrors `lazy val prev = next.inverse`.
func (t *Tree[T]) Prev() *TreeRelation[T] { return t.Next().Inverse() }

// Sibling mirrors `lazy val sibling`.
func (t *Tree[T]) Sibling() *TreeRelation[T] {
	t.derivedMu.Lock()
	defer t.derivedMu.Unlock()
	if t.siblingRel == nil {
		relation := newTreeRelation(t)
		relation.Relation.Put(t.Root(), t.Root())
		for _, node := range t.Parent().Domain() {
			for _, p := range t.Parent().Apply(node) {
				relation.Set(node, t.Child().Apply(p))
			}
		}
		t.siblingRel = relation
	}
	return t.siblingRel
}

// IndexInVector mirrors `indexInVector(vector, t) = Comparison.indexOf(vector, t)`.
func indexInVector[T any](vector []T, t T) int {
	for i, v := range vector {
		if any(v) == any(t) {
			return i
		}
	}
	return -1
}

// Index mirrors `index(t)`.
func (t *Tree[T]) Index(node T) int {
	parents := t.Parent().Apply(node)
	if len(parents) == 1 {
		return indexInVector(t.Child().Apply(parents[0]), node)
	}
	if any(t.Root()) == any(node) {
		return 0
	}
	panic(&NodeNotInTreeError{Node: node})
}

// IndexFromEnd mirrors `indexFromEnd(t)`.
func (t *Tree[T]) IndexFromEnd(node T) int {
	parents := t.Parent().Apply(node)
	if len(parents) == 1 {
		c := t.Child().Apply(parents[0])
		last := -1
		for i, v := range c {
			if any(v) == any(node) {
				last = i
			}
		}
		return len(c) - last - 1
	}
	if any(t.Root()) == any(node) {
		return 0
	}
	panic(&NodeNotInTreeError{Node: node})
}

// IsFirst mirrors `isFirst(t) = prev(t).isEmpty`.
func (t *Tree[T]) IsFirst(node T) bool { return len(t.Prev().Apply(node)) == 0 }

// IsLast mirrors `isLast(t) = next(t).isEmpty`.
func (t *Tree[T]) IsLast(node T) bool { return len(t.Next().Apply(node)) == 0 }

// IsRoot mirrors `isRoot(t) = parent(t).isEmpty`.
func (t *Tree[T]) IsRoot(node T) bool { return len(t.Parent().Apply(node)) == 0 }
