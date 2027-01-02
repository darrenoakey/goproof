// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/state/package.scala

package silicon

import (
	"gobra-direct/viper/rt"
)

// StatePkgT: package object state
type StatePkgT struct{ _ byte }

var StatePkg = &StatePkgT{}

// PmCache: type PmCache = Map[(ast.Resource, Seq[QuantifiedBasicChunk]), PermMapDefinition]
// (the type alias is expanded at use sites; Silicon's Map is an insertion-ordered map)
// The element types are erased to interface{}; the users of the caches build the keys and cast the values.
type StatePmCache = rt.Map[rt.Tuple2[interface{}, []interface{}], interface{}]

// SsCache: type SsCache = Map[(ast.Resource, Seq[NonQuantifiedChunk], Seq[Term]),
//
//	(Option[TaggedSummarisingSnapshot], Option[Seq[Term]], Term, Option[ast.Exp])]
type StateSsCache = rt.Map[rt.Tuple3[interface{}, []interface{}, interface{}], rt.Tuple4[interface{}, interface{}, interface{}, interface{}]]
