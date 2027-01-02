// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/interfaces/decider/TermConverter.scala

package silicon

type TermConverter[T, S, D any] interface {
	Is_TermConverter()
	Convert(term Term) T
	Convert2(sort Sort) S
	ConvertSanitized(s Sort) S
	Convert3(decl Decl) D
}
