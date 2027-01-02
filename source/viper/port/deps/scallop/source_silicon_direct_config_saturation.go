// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original Silicon Config.scala f6a8ac73 blob 7d9c58fb:
// saturationTimeoutWeightsConverter. Selected Scala 2.13.18 StringOps
// f641c792 split(Char)/toFloat; JDK21+35 String.java 5c234d4d and
// FloatingDecimal.java 408b98ac. Exact fixed delimiter and known floats.
// Unsupported FloatingDecimal hard, hex, and malformed branches are not
// treated as a successful Scala Try failure: they remain unavailable.
package scallop

import (
    "strings"
    "unicode/utf8"

    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Java String.trim for represented valid UTF-8: trim UTF-16 code units
// <= U+0020 only. These are exactly the single-byte ASCII prefix/suffix.
func sourceSiliconSaturationTrim(s string) string {
    start,end:=0,len(s)
    for start<end && s[start]<=0x20 { start++ }
    for end>start && s[end-1]<=0x20 { end-- }
    return s[start:end]
}

// The original StringOps.split(',') delegates to String.split with
// zero limit: remove trailing empty elements only when a match occurred.
func sourceSiliconSaturationSplit(s string) []string {
    values:=strings.Split(s,",")
    if len(values)>1 {
        n:=len(values)
        for n>0 && values[n-1]=="" { n-- }
        values=values[:n]
    }
    return values
}

// construct is the actual Config companion's represented five-float
// case-class construction. The internal ArraySeq backing is not exposed.
func SourceSiliconSaturationWeightsConverter[A any](construct func([5]float32)(A,bool)) (*SourceScallopConverter[A],bool) {
    if construct==nil { return nil,false }
    return newSourceScallopConverter[A](sourceScallopManyArgType,func(s sourceScallopCallList)(*sourceScallopParseResult[A],bool){
        if !s.Known() { return nil,false }
        if s.IsEmpty() { return sourceScallopRight(sourceoption.None[A]()),true }
        call:=sourcewriterlist.Head(s)
        if !call.known() { return nil,false }
        if call.args.IsEmpty() { return sourceScallopLeft[A]("unexpected arguments"),true }
        raw:=sourcewriterlist.Head(call.args)
        if !sourcewriterlist.DropOne(call.args).IsEmpty() || !sourcewriterlist.DropOne(s).IsEmpty() {
            return sourceScallopLeft[A]("unexpected arguments"),true
        }
        if !utf8.ValidString(raw) { return nil,false }
        trimmed:=sourceSiliconSaturationTrim(raw)
        if !strings.HasPrefix(trimmed,"[") || !strings.HasSuffix(trimmed,"]") {
            return sourceScallopLeft[A]("weights must be provided inside square brackets"),true
        }
        // Original tail.init strips exactly the outer ASCII bracket units.
        inner:=trimmed[1:len(trimmed)-1]
        tokens:=sourceSiliconSaturationSplit(inner)

        // Original flatMap(Try(s.toFloat).toOption), then independent
        // filter(0 <= _). Known empty input throws NumberFormatException;
        // other unqualified parser failures must not silently disappear.
        parsed:=make([]float32,0,len(tokens))
        for _, token:=range tokens {
            f,known:=sourceScallopFloatConversion(token)
            if known {
                parsed=append(parsed,f)
            } else if sourceSiliconSaturationTrim(token)!="" {
                return nil,false
            }
        }
        weights:=make([]float32,0,len(parsed))
        for _, f:=range parsed {
            if 0<=f { weights=append(weights,f) }
        }
        // Original ProverSaturationTimeoutWeights.numberOfWeights is 5.
        if len(weights)!=5 {
            return sourceScallopLeft[A]("expected 5 non-negative floats"),true
        }
        value,known:=construct([5]float32{weights[0],weights[1],weights[2],weights[3],weights[4]})
        if !known { return nil,false }
        // Original companion from(Seq(w1,w2,w3,w4,w5)) = Some(...).
        return sourceScallopRight(sourceoption.Some(value)),true
    })
}
