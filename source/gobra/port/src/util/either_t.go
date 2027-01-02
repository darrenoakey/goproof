// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Go representation for the Scalaz EitherT[Either.Left, Future, Either.Right]
// adopted by upstream Gobra. This is support code, not a tracked Gobra path.
package util

type Either[L, R any] struct {
	IsLeft bool
	Left   L
	Right  R
}

type EitherT[L, R any] struct {
	Value *Future[Either[L, R]]
}

func LeftEitherT[L, R any](l L) EitherT[L, R] {
	f := NewFuture[Either[L, R]]()
	f.Complete(FutureValue[Either[L, R]]{Result: Either[L, R]{IsLeft: true, Left: l}})
	return EitherT[L, R]{Value: f}
}

func RightEitherT[L, R any](r R) EitherT[L, R] {
	f := NewFuture[Either[L, R]]()
	f.Complete(FutureValue[Either[L, R]]{Result: Either[L, R]{Right: r}})
	return EitherT[L, R]{Value: f}
}
