// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/decider/SMTLib2PreambleReader.scala

package silicon

import (
	"embed"
	"io"
	"io/fs"
	"strings"

	"gobra-direct/viper/rt"
)

type SMTLib2PreambleReader struct {
 sourcePreamble *sourcePreambleStreamEffects
	PreambleReaderBase[string, string]
}

func (*SMTLib2PreambleReader) Is_PreambleReader() {}

func NewSMTLib2PreambleReader() *SMTLib2PreambleReader {
	x := &SMTLib2PreambleReader{}
	x.InitSelf(x)
	return x
}

func (r *SMTLib2PreambleReader) ReadPreamble(resource string) []string {
 r.requireOrdinaryPreambleReader()
	in := smtLib2PreambleReaderOpen(resource)

	if in == nil {
		panic(&rt.FileNotFoundException{Throwable: rt.NewThrowable("java.io.FileNotFoundException", "Cannot read preamble resource "+resource)})
	}

	data, err := io.ReadAll(in)
	in.Close()
	if err != nil {
		panic(rt.NewIOException(err.Error()))
	}

	lines := rt.Filter(rt.LinesIterator(rt.DecodeUTF8(data)), func(s string) bool {
		t := rt.JavaTrim(s)
		return !(t == "" || strings.HasPrefix(t, ";"))
	})

	assertions := []string{}

	/* Multi-line assertions are concatenated into a single string and
	 * send to the prover, because prover.emit(str) expects Z3 to reply
	 * to 'str' with success/error. But Z3 will only reply anything if 'str'
	 * is a complete assertion.
	 */
	for len(lines) > 0 {
		k := 0
		for k+1 < len(lines) && (strings.HasPrefix(lines[k+1], "\t") || strings.HasPrefix(lines[k+1], "  ")) {
			k++
		}
		part := lines[:k+1]

		lines = lines[len(part):]
		assertions = rt.Prepend(strings.Join(part, "\n"), assertions)
	}

	return rt.Reverse(assertions)
}

func (r *SMTLib2PreambleReader) ReadParametricPreamble(resource string, substitutions rt.Map[string, string]) []string {
 r.requireOrdinaryPreambleReader()
	lines := r.ReadPreamble(resource)
	result := []string{}
	for _, line := range lines {
		acc := line
		for _, e := range substitutions.Entries() {
			acc = strings.ReplaceAll(acc, e.F1, e.F2)
		}
		result = append(result, acc)
	}
	return result
}

func (r *SMTLib2PreambleReader) EmitPreamble(preamble []string, sink ProverLike, isOptions bool) {
 r.requireOrdinaryPreambleReader()
	if isOptions {
		sink.EmitSettings(preamble)
	} else {
		sink.Emit2(preamble)
	}
}

func (r *SMTLib2PreambleReader) EmitParametricPreamble(resource string, substitutions rt.Map[string, string], sink ProverLike) {
 r.requireOrdinaryPreambleReader()
	r.EmitPreamble(r.ReadParametricPreamble(resource, substitutions), sink, false)
}

// smtLib2PreambleReaderResources is Silicon's src/main/resources, which the JVM version reads through its class loader.
//
//go:embed resources
var smtLib2PreambleReaderResources embed.FS

// smtLib2PreambleReaderOpen is getClass.getResourceAsStream(resource) for an absolute resource name:
// it yields nil if the resource does not exist.
func smtLib2PreambleReaderOpen(resource string) fs.File {
	f, err := smtLib2PreambleReaderResources.Open("resources/" + strings.TrimPrefix(resource, "/"))
	if err != nil {
		return nil
	}
	return f
}
