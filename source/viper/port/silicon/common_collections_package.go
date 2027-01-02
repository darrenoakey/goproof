// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon-common common/src/main/scala/collections/package.scala

package silicon

import "gobra-direct/viper/rt"

// CollectionsPkgT is the package object of viper.silicon.common.collections.
type CollectionsPkgT struct{ _ byte }

var CollectionsPkg = &CollectionsPkgT{}

// CollectionsPkg_CrossProduct computes the cross product (cartesian product) of a sequence of sequences.
// Code taken from http://stackoverflow.com/a/8569263/491216.
//
// xs: The sequence of sequences to compute the cross product of.
// A: Type of the inner sequence's elements.
// returns: The computed cross product.
func CollectionsPkg_CrossProduct[A any](xs [][]A) [][]A {
	acc := [][]A{{}}
	for _, y := range xs {
		var next [][]A
		for _, x := range acc {
			for _, b := range y {
				next = append(next, rt.Append(x, b))
			}
		}
		acc = next
	}
	return acc
}
