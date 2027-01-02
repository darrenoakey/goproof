// Source: Scala 2.13.18 MurmurHash3.mapHash/unorderedHash.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
package util

import "gobra-direct/viper/deps/scalavalue"

// Existing Gobra API delegates to the original owner-neutral map field hash.
func ScalaMapValueHash(fields []uint32)uint32{return scalavalue.ScalaMapValueHash(fields)}
