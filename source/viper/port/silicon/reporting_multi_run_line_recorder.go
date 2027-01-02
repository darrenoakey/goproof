// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/reporting/MultiRunLineRecorder.scala

package silicon

import (
	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// MultiRunLineRecorder is a multi-run recorder that directly writes each recorded line (`def record(...)`) to the underlying sink.
//
// WARNING: Not thread-safe! See also MultiRunRecorder.scala.
//
// Best used via the global MultiRunRecorders singleton, e.g.:
//
//	MultiRunRecorders.get[MultiRunLogger]("myLogfile").record(myData)
type MultiRunLineRecorder struct {
	PrintWriterBasedMultiRunRecorderBase
	sink           *silver.JPrintWriter
	sourceProvider func() rt.Option[string]
}

// NewMultiRunLineRecorder constructs a MultiRunLineRecorder.
func NewMultiRunLineRecorder(sink *silver.JPrintWriter, sourceProvider func() rt.Option[string]) *MultiRunLineRecorder {
	x := &MultiRunLineRecorder{sink: sink, sourceProvider: sourceProvider}
	x.InitMultiRunRecorderBase(x)
	return x
}

func (r *MultiRunLineRecorder) Sink() *silver.JPrintWriter { return r.sink }

func (r *MultiRunLineRecorder) Source() rt.Option[string] { if r.sourceProvider==nil{panic(&rt.Throwable{Name:"java.lang.NullPointerException"})}; return r.sourceProvider() }

func (r *MultiRunLineRecorder) onSourceChanged(previousSource rt.Option[string], currentSource rt.Option[string]) {
	if r.sink==nil{panic(&rt.Throwable{Name:"java.lang.NullPointerException"})}
 r.sink.Println(r.formatNewSource(currentSource))
}

// Record is def record(a: Any, ln: Boolean = true); callers pass the default explicitly.
func (r *MultiRunLineRecorder) Record(a any, ln bool) {
	r.detectSourceChange()

	if r.sink == nil {
		panic(&rt.Throwable{Name: "java.lang.NullPointerException"})
	}
	if ln {
		r.sink.Println(rt.Str(a))
	} else {
		r.sink.Write(rt.Str(a))
	}
}
