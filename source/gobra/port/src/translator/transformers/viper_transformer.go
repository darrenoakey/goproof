// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/transformers/ViperTransformer.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
package transformers

import (
	"gobra-direct/backend"
	"gobra-direct/util"
	"gobra-direct/viper/silver"
)

// ViperTransformer is the interface for a Viper-to-Viper transformation. The Viper AST in the task as well as the
// associated backtracking information can be transformed by types implementing this interface.
type ViperTransformer interface {
	Transform(task backend.BackendVerifierTask) util.Either[[]silver.AbstractError, backend.BackendVerifierTask]
}
