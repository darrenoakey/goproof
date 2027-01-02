// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra reporting/Reporter.scala, FileWriterReporter's output path helpers.
package reporting

import "gobra-direct/util"

// ReporterOutputRuntime exposes only the original calls used in the output
// path. In particular, ToFile is not the same operation as Path.toString.
type ReporterOutputRuntime[P util.OutputPath[P], F any] interface {
	PathsGet(string) (P, error)
	ToFile(P) (F, error)
	PathString(P) string
	WriteStringToFileUTF8(F, string) error
	IsUnsupportedOperationException(error) bool
	Println(string)
}

func reporterWithoutBuiltinSource(source string) (string, bool) {
	if source == "/builtin/builtin.gobra" {
		return "", false
	}
	return source, true
}

func reporterWithoutBuiltinSources(sources []string) ([]string, bool) {
	out := make([]string, 0, len(sources))
	for _, source := range sources {
		if kept, ok := reporterWithoutBuiltinSource(source); ok {
			out = append(out, kept)
		}
	}
	if len(out) == 0 {
		return nil, false
	}
	return out, true
}

func reporterWriteInputs[P util.OutputPath[P], F any](ops ReporterOutputRuntime[P, F], inputs []string, fileExt, content string) error {
	util.ViolationCondition(len(inputs) != 0, func() string {
		return "expected at least one file path for which the following message was reported: '" + content + "''"
	})
	return reporterWriteInput(ops, inputs[0], fileExt, content)
}

func reporterWriteInput[P util.OutputPath[P], F any](ops ReporterOutputRuntime[P, F], input, fileExt, content string) error {
	path, err := ops.PathsGet(input)
	if err != nil {
		return err
	}
	outputFile, err := util.PostfixFileWithProvider[P](path, &fileExt)
	if err != nil {
		return err
	}

	// Only outputFile.toFile and writeStringToFile are inside the Scala try.
	file, err := ops.ToFile(outputFile)
	if err == nil {
		err = ops.WriteStringToFileUTF8(file, content)
	}
	if err != nil && ops.IsUnsupportedOperationException(err) {
		ops.Println("cannot write output to file " + ops.PathString(outputFile))
		return nil
	}
	return err
}
