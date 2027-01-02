// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/reporting/MultiRunCountingRecorder.scala

package silicon

import (
	"fmt"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// MultiRunCountingRecorder is a multi-run recorder that counts how often an item was recorded (`def record(...)`), and after each
// run, writes the recorded item-count pairs to the underlying sink.
//
// WARNING: Not thread-safe! See also MultiRunRecorder.scala.
//
// Best used via the global MultiRunRecorders singleton, e.g.:
//
//	MultiRunRecorders.get[MultiRunCountingRecorder[String]]("myLogfile").record(myData)
type MultiRunCountingRecorder[K any] struct {
	BufferingPrintWriterBasedMultiRunRecorderBase
	sink           *silver.JPrintWriter
	sourceProvider func() rt.Option[string]
	data           *rt.MutMap[K, int]
}

// NewMultiRunCountingRecorder constructs a MultiRunCountingRecorder.
func NewMultiRunCountingRecorder[K any](sink *silver.JPrintWriter, sourceProvider func() rt.Option[string]) *MultiRunCountingRecorder[K] {
	x := &MultiRunCountingRecorder[K]{sink: sink, sourceProvider: sourceProvider, data: rt.NewMutMap[K, int]()}
	x.InitMultiRunRecorderBase(x)
	return x
}

func (*MultiRunCountingRecorder[K]) Is_MultiRunCountingRecorder() {}

func (r *MultiRunCountingRecorder[K]) Sink() *silver.JPrintWriter { return r.sink }

func (r *MultiRunCountingRecorder[K]) Source() rt.Option[string] { return r.sourceProvider() }

func (r *MultiRunCountingRecorder[K]) Record(key K) {
	r.detectSourceChange()

	count := r.data.GetOrElseUpdate(key, func() int { return 0 })
	r.data.Put(key, count+1)
}

func (r *MultiRunCountingRecorder[K]) writeAndClearRecordedData() {
	for _, kv := range r.data.Entries() {
		r.sink.Println(fmt.Sprintf("%s: %s", rt.Str(kv.F1), rt.Str(kv.F2)))
	}

	r.data.Clear()
}
