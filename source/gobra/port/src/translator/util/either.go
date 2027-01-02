// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: scala.util.Either as used by the pinned Gobra translator
// (upstream/src/main/scala/viper/gobra/translator/encodings/combinators/TypeEncoding.scala:371
// isComparable: Either[Boolean, CodeWriter[vpr.Exp]]; StructEncoding collects
// `fsComp collect { case Right(e) => e }`). Left(x)/Right(x) are the constructors.
//
// The translator's call sites use the method form Left() (L, bool), Right() R and
// the extractor RightOf(e) (R, bool). The root util package has a different,
// field-based Either for the frontend and backend; it is not used here.
//
// Status: source-only, not compiled.
package util

// Either is the Go counterpart of scala.util.Either[L, R].
// Its state is unexported so a value can only be built with Left or Right.
type Either[L, R any] struct {
	isLeft bool
	left   L
	right  R
}

// Left mirrors scala.util.Left(l).
func Left[L, R any](l L) Either[L, R] {
	return Either[L, R]{isLeft: true, left: l}
}

// Right mirrors scala.util.Right(r).
func Right[L, R any](r R) Either[L, R] {
	return Either[L, R]{right: r}
}

// Left returns the left value and true when e is a Left, and the zero value and
// false when e is a Right. It mirrors the pattern `case Left(l)` on an Either.
func (e Either[L, R]) Left() (L, bool) {
	return e.left, e.isLeft
}

// Right returns the right value. It panics when e is a Left, mirroring the Scala
// behaviour of reading the value of a Left as a Right (no silent default).
func (e Either[L, R]) Right() R {
	if e.isLeft {
		panic("util.Either: Right() called on a Left value")
	}
	return e.right
}

// RightOf mirrors the pattern `case Right(e) => e`: it returns the right value and
// true when e is a Right, and the zero value and false when e is a Left.
func RightOf[L, R any](e Either[L, R]) (R, bool) {
	if e.isLeft {
		var zero R
		return zero, false
	}
	return e.right, true
}
