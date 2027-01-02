/*
 * Scala (https://www.scala-lang.org)
 *
 * Copyright EPFL and Lightbend, Inc. dba Akka
 *
 * Licensed under Apache License 2.0
 * (http://www.apache.org/licenses/LICENSE-2.0).
 *
 * See the NOTICE file distributed with this work for
 * additional information regarding copyright ownership.
 */

// Scala 2.13.18 selected empty TreeSeqMap literal via MapFactory.apply
// Factory.scala 4a05e6ce and TreeSeqMap.scala 4eaa8487.
// SPDX-License-Identifier: Apache-2.0
package scala21318treeseqmap

// The original apply() passes empty varargs Seq to from. Since that
// Seq is not a TreeSeqMap, newBuilder ++= elems then result constructs
// a fresh empty insertion-ordered TreeSeqMap with compact mapping.
// It is not the canonical HashMap-backed TreeSeqMap.empty singleton.
func SourceConfigEmptyLiteralMap() (*ConfigTreeSeqMap,bool) {
    builder:=newConfigMapBuilder()
    // The actual selected empty varargs iterator contributes zero elems.
    result:=builder.result()
    if !result.valid() || result==EmptyConfigMap() { return nil,false }
    return result,true
}
