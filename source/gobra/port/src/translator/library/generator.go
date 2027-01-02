// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/library/Generator.scala.
package library

import ast "gobra-direct/viper/silver"

type Generator interface {
	Finalize(addMemberFn func(ast.Member))
}

// DefaultGenerator carries the source trait's default implementation.
type DefaultGenerator struct{}

func (DefaultGenerator) Finalize(func(ast.Member)) {}

// Chain folds forward through the contexts while consing each result.
// The generic context parameter eliminates Go's otherwise circular imports
// between Translator Context and its Generator components.
func Chain[R, C any](fs []func(C) (R, C), ctx C) ([]R, C) {
	var rs []R
	c := ctx
	for _, rf := range fs {
		r, nc := rf(c)
		rs = append([]R{r}, rs...)
		c = nc
	}
	return rs, c
}
