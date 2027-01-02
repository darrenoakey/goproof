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

// Modified 2026-12-31: selected StringParsers.parseInt translated to Go.
// Source: Scala v2.13.18 src/library/scala/collection/StringParsers.scala
// SHA256 12bcf6740350a55ef5c4b1654eda6f423b44c3f2a64d98549c16930a3f22ce79.
// License and NOTICE: ../../licenses/scala-2.13.18-{LICENSE,NOTICE}.txt.
// SPDX-License-Identifier: Apache-2.0
package scala21318parseint

import "gobra-direct/viper/deps/jdk21decimaldigit"

// Scala 2.13.18 StringParsers.parseInt, negative accumulator, signed
// 32-bit bounds and actual UTF-16 code units.
func Parse(chars []uint16)(int32,bool){
    if len(chars)==0{return 0,false}
    first:=chars[0]
    digit:=jdk21decimaldigit.Digit(first)
    if len(chars)==1{return digit,digit>=0}
    positive:=true
    var agg int32
    switch{
    case digit>=0:agg=-digit
    case first=='+' :
    case first=='-' :positive=false
    default:return 0,false
    }
    for _,c:=range chars[1:]{
        if agg< -214748364{return 0,false}
        d:=jdk21decimaldigit.Digit(c)
        if d<0||(agg== -214748364&&d==9){return 0,false}
        agg=agg*10-d
    }
    if !positive{return agg,true}
    if agg== -2147483648{return 0,false}
    return -agg,true
}

