// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/programs/Programs.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.

package programs

import (
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/backend"
	"gobra-direct/translator/context"
)

// Programs mirrors trait Programs.
type Programs interface {
	Translate(program *in.Program, conf context.TranslatorConfig) backend.BackendVerifierTask
}
