// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/transformers/AssumeTransformer.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
package transformers

import (
	"gobra-direct/backend"
	"gobra-direct/util"
	"gobra-direct/viper/silver"
)

// AssumeTransformer rewrites the assumes of the program with Silver's impure-assume rewriter.
type AssumeTransformer struct{}

var _ ViperTransformer = (*AssumeTransformer)(nil)

func NewAssumeTransformer() *AssumeTransformer { return &AssumeTransformer{} }

func (*AssumeTransformer) Transform(task backend.BackendVerifierTask) util.Either[[]silver.AbstractError, backend.BackendVerifierTask] {
	uncleanProg := silver.ImpureAssumeRewriter.RewriteAssumes(task.Program)
	// FIXME: required due to inconvenient silver assume rewriter
	cleanedDomains := make([]*silver.Domain, len(uncleanProg.Domains()))
	for i, d := range uncleanProg.Domains() {
		if d.Name() == "Assume" {
			d = silver.NewDomain("Assume$", d.Functions(), d.Axioms(), d.TypVars(), d.Interpretations(), d.Pos(), d.Info(), d.ErrT())
		}
		cleanedDomains[i] = d
	}

	// task is a copy, i.e. the task of the caller is unchanged
	task.Program = silver.NewProgram(
		cleanedDomains,
		uncleanProg.Fields(),
		uncleanProg.Functions(),
		uncleanProg.Predicates(),
		uncleanProg.Methods(),
		uncleanProg.Extensions(),
		uncleanProg.Pos(), uncleanProg.Info(), uncleanProg.ErrT(),
	)
	return util.Either[[]silver.AbstractError, backend.BackendVerifierTask]{Right: task}
}
