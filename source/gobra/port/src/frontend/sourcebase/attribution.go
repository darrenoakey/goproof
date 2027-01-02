/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2009-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 attribution/Attribution.scala, AttributionCore.scala (CachedAttribute,
// CachedParamAttribute, attr, paramAttr), attribution/AttributionCommon.scala (constant),
// org/bitbucket/inkytonik/kiama/attribution/Attribute.scala (name, reportCycle, toString) and
// util/Memoiser.scala (makeMemoiser, makeIdMemoiser).
//
// A cached attribute is a memoised function of a node. Scala keys the identity memoiser by
// reference equality; here the key is the node's interface value, which for the pointer
// dynamic types of AST nodes is reference identity (Go compares pointers by address).
// "In progress" is recorded as a nil inner value, as Kiama's Option[U] of None is.
package sourcebase

import (
	"fmt"
	"sync"

	"gobra-direct/viper/rt"
)

// Memoiser is Kiama's Memoiser[T, U] with the operations CachedAttribute uses.
type Memoiser[T comparable, U any] struct {
	mu    sync.Mutex
	table map[T]*U
}

func NewMemoiser[T comparable, U any]() *Memoiser[T, U] {
	return &Memoiser[T, U]{table: make(map[T]*U)}
}

// Get mirrors `get(t): Option[U]`: (value, true) when the key is present, where a present
// entry may itself be "no value yet" (the inner bool is false then).
func (m *Memoiser[T, U]) Get(t T) (U, bool, bool) {
	m.mu.Lock()
	defer m.mu.Unlock()
	var zero U
	if p, ok := m.table[t]; ok {
		if p == nil {
			return zero, true, false
		}
		return *p, true, true
	}
	return zero, false, false
}

// Put mirrors `put(t, u)`.
func (m *Memoiser[T, U]) Put(t T, u U) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.table[t] = &u
}

// PutNone records the "in progress" marker (Kiama puts Some(None) i.e. Option[U] = None).
func (m *Memoiser[T, U]) PutNone(t T) {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.table[t] = nil
}

// ResetAt mirrors `resetAt(t)`: forget t's entry.
func (m *Memoiser[T, U]) ResetAt(t T) {
	m.mu.Lock()
	defer m.mu.Unlock()
	delete(m.table, t)
}

// HasBeenComputedAt mirrors `hasBeenComputedAt(t)`: whether an entry exists for t,
// including an "in progress" marker.
func (m *Memoiser[T, U]) HasBeenComputedAt(t T) bool {
	m.mu.Lock()
	defer m.mu.Unlock()
	_, ok := m.table[t]
	return ok
}

// Keys mirrors `keys`: the keys with entries, in unspecified order (Scala's map order).
func (m *Memoiser[T, U]) Keys() []T {
	m.mu.Lock()
	defer m.mu.Unlock()
	keys := make([]T, 0, len(m.table))
	for k := range m.table {
		keys = append(keys, k)
	}
	return keys
}

// Size mirrors `size()`.
func (m *Memoiser[T, U]) Size() int {
	m.mu.Lock()
	defer m.mu.Unlock()
	return len(m.table)
}

// Reset mirrors `reset()`: forget all entries.
func (m *Memoiser[T, U]) Reset() {
	m.mu.Lock()
	defer m.mu.Unlock()
	m.table = make(map[T]*U)
}

// getOrMark atomically reads an entry or claims an absent key for computation.
// A present nil entry belongs to an active evaluation.
func (m *Memoiser[T, U]) getOrMark(t T) (*U, bool) {
	// A non-reflexive key (for example NaN) cannot be looked up or cleared.
	if t != t {
		panic("attribute cache key must compare equal to itself")
	}
	m.mu.Lock()
	defer m.mu.Unlock()
	value, present := m.table[t]
	if !present {
		m.table[t] = nil
	}
	return value, present
}

func applyCachedAttribute[K comparable, U any](memo *Memoiser[K, U], key K, reportCycle func(), compute func() U) U {
	if value, present := memo.getOrMark(key); present {
		if value == nil {
			reportCycle() // always panics
		}
		return *value
	}
	published := false
	defer func() {
		if !published {
			memo.ResetAt(key)
		}
	}()
	value := compute()
	memo.Put(key, value)
	published = true
	return value
}

// CachedAttribute memoises a function of a node. AST pointer keys use reference identity.
// No memo lock is held during callbacks. Kiama synchronizes on the node across all of
// its attributes and its IdentityKeys memoiser weakly holds node keys. This Go cache is
// per attribute and keeps strong keys. In addition, unlike Kiama's reentrant node monitor,
// Apply cannot distinguish recursive entry from a concurrent caller for the same active
// key: both panic rather than wait. Exact monitor parity needs reentrant per-node ownership
// or an evaluation token threaded through every attribute; a plain sync.Mutex would deadlock
// for nested same-node attributes. The current Go toolchain has weak.Pointer, but mapping
// interface-valued dynamic AST pointers to weak keys without changing key ownership needs a
// separate design. Different keys and attribute instances can evaluate independently, even for the same node.
type CachedAttribute[T any, U any] struct {
	name     string
	f        func(T) U
	memo     *Memoiser[any, U]
	constant bool
}

func NewCachedAttribute[T any, U any](name string, f func(T) U) *CachedAttribute[T, U] {
	return &CachedAttribute[T, U]{name: name, f: f, memo: NewMemoiser[any, U]()}
}

// Name is `val name` of Attribute.scala.
func (a *CachedAttribute[T, U]) Name() string { return a.name }

// String is Attribute.toString (Attribute.scala): the attribute's name.
func (a *CachedAttribute[T, U]) String() string { return a.name }

// ReportCycle is Attribute.reportCycle (Attribute.scala). It throws an IllegalStateException.
func (a *CachedAttribute[T, U]) ReportCycle(t T) U {
	panic(rt.NewIllegalStateException(fmt.Sprintf("Cycle detected in attribute evaluation '%s' at %v", a.name, t)))
}

// Apply returns the cached value or computes it, clearing the claim if evaluation fails.
func (a *CachedAttribute[T, U]) Apply(t T) U {
	key := any(t)
	if a.constant {
		key = nil
	}
	return applyCachedAttribute(a.memo, key, func() { a.ReportCycle(t) }, func() U { return a.f(t) })
}

// CachedParamAttribute memoises a function per (argument, node) pair. Like
// CachedAttribute, it panics on an active key rather than waiting; different
// arguments for the same node do not share a lock.
type CachedParamAttribute[A comparable, T any, U any] struct {
	name string
	f    func(A) func(T) U
	memo *Memoiser[paramAttributeKey, U]
}

type paramAttributeKey struct {
	arg any
	t   any
}

func NewCachedParamAttribute[A comparable, T any, U any](name string, f func(A) func(T) U) *CachedParamAttribute[A, T, U] {
	return &CachedParamAttribute[A, T, U]{name: name, f: f, memo: NewMemoiser[paramAttributeKey, U]()}
}

// Apply mirrors `apply(arg): Attribute[T, U]`, returned as a function.
func (a *CachedParamAttribute[A, T, U]) Apply(arg A) func(T) U {
	return func(t T) U {
		key := paramAttributeKey{arg, any(t)}
		// The attribute returned by CachedParamAttribute.apply overrides Attribute.reportCycle to
		// include the argument (AttributionCore.scala).
		reportCycle := func() {
			panic(rt.NewIllegalStateException(fmt.Sprintf("Cycle detected in attribute evaluation '%s' (%v) at %v", a.name, arg, t)))
		}
		return applyCachedAttribute(a.memo, key, reportCycle, func() U { return a.f(arg)(t) })
	}
}

// Attribution mirrors `class Attribution extends AttributionCore`: the factory methods
// for attributes. The Scala macro `attr(f)` only derives a name from the call site;
// AttrWithName is the explicit-name form both compile to.
type Attribution struct{}

// Attr mirrors `attr[T, U](f)`: a cached attribute of T nodes of type U.
func Attr[T any, U any](f func(T) U) *CachedAttribute[T, U] {
	return NewCachedAttribute[T, U]("attr", f)
}

// AttrWithName mirrors `attrWithName[T, U](name, f)`.
func AttrWithName[T any, U any](name string, f func(T) U) *CachedAttribute[T, U] {
	return NewCachedAttribute[T, U](name, f)
}

// ParamAttr mirrors `paramAttr[V, T, U](f)`: a parameterised cached attribute.
func ParamAttr[V comparable, T any, U any](f func(V) func(T) U) *CachedParamAttribute[V, T, U] {
	return NewCachedParamAttribute[V, T, U]("paramAttr", f)
}

// ParamAttrWithName mirrors `paramAttrWithName[V, T, U](name, f)`.
func ParamAttrWithName[V comparable, T any, U any](name string, f func(V) func(T) U) *CachedParamAttribute[V, T, U] {
	return NewCachedParamAttribute[V, T, U](name, f)
}

// Constant mirrors AttributionCommon `constant[T, U](name, u)`: an attribute with one
// lazily computed value. All nodes share one key and its active-key panic behavior.
func Constant[T any, U any](name string, u func() U) *CachedAttribute[T, U] {
	a := NewCachedAttribute[T, U](name, func(T) U { return u() })
	a.constant = true
	return a
}
