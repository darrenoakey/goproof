// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon-common common/src/main/scala/concurrency/package.scala

package silicon

import "gobra-direct/viper/rt"

// concurrencyCallable is java.util.concurrent.Callable[R].
type concurrencyCallable[R any] interface {
	Call() R
}

// concurrencyFuture is java.util.concurrent.Future[T] (the members used by SynchronousFuture).
type concurrencyFuture[T any] interface {
	Get() T
	Get2(timeout int64, unit any) T
	Cancel(mayInterruptIfRunning bool) bool
	IsCancelled() bool
	IsDone() bool
}

// SynchronousFuture is a Future whose callable runs synchronously on the first call to get.
type SynchronousFuture[T any] struct {
	callable concurrencyCallable[T]
	result   rt.Option[T]
}

func NewSynchronousFuture[T any](callable concurrencyCallable[T]) *SynchronousFuture[T] {
	return &SynchronousFuture[T]{callable: callable}
}

func (f *SynchronousFuture[T]) IsCancelled() bool { return false }

func (f *SynchronousFuture[T]) IsDone() bool { return f.result.IsDefined() }

func (f *SynchronousFuture[T]) Get() T {
	if f.result.IsEmpty() {
		t := f.callable.Call()
		f.result = rt.Some(t)
		return t
	}
	return f.result.Get()
}

func (f *SynchronousFuture[T]) Get2(timeout int64, unit any) T {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

func (f *SynchronousFuture[T]) Cancel(mayInterruptIfRunning bool) bool {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// ConcurrencyPkgT is the package object of viper.silicon.common.concurrency.
type ConcurrencyPkgT struct{ _ byte }

var ConcurrencyPkg = &ConcurrencyPkgT{}

// FunctionToCallable is the implicit conversion from a by-name function to a Callable.
func (*ConcurrencyPkgT) FunctionToCallable[R any](f func() R) concurrencyCallable[R] {
	return &concurrencyFunctionCallable[R]{f}
}

type concurrencyFunctionCallable[R any] struct {
	f func() R
}

func (c *concurrencyFunctionCallable[R]) Call() R { return c.f() }
