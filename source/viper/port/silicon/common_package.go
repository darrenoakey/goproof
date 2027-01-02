// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon-common common/src/main/scala/package.scala

package silicon

// CommonPkgT is the package object of viper.silicon.common.
type CommonPkgT struct{ _ byte }

var CommonPkg = &CommonPkgT{}

// Mergeable is a trait for types that can be merged with another value of the same type.
type Mergeable[S Mergeable[S]] interface {
	Is_Mergeable()
	Merge(other S) S
}
