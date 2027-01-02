// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/decider/package.scala

package silicon

// DeciderPkgT holds the members of the Scala package object viper.silicon.decider.
// The package object declares only the type alias `type Mark = Int`; Scala type
// aliases are expanded at use sites, so Mark is written as int throughout.
type DeciderPkgT struct{ _ byte }

var DeciderPkg = &DeciderPkgT{}
