// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/backend/Backend.scala
package backend

import "gobra-direct/util"

// Backend verifies a program asynchronously; its left result terminates the
// pipeline and its right result is the backend's verification result.
type Backend[I, R, P, OL, OR any] interface {
	Verify(id I, reporter R, program P, executor util.GobraExecutionContext) util.EitherT[OL, OR]
}
