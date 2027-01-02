// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original Silicon Config.scala, f6a8ac73, blob 7d9c58fb:
// assertionModeConverter and exhaleModeConverter anonymous ValueConverter
// bodies, using the existing Scallop 4.0.4 mutable parse cache/LIST tag.
// OpenJDK jdk-11+28 Pattern.java cd7cd39f: (?i) without UNICODE_CASE
// matches ASCII case only. Physical regex construction is not qualified.
package scallop

import (
    "unicode/utf8"

    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// The actual selected caller supplies the original enum singleton getters.
// They are demanded only upon the corresponding case's successful match.
func SourceSiliconAssertionModeConverter[A any](pushPop, softConstraints func()(A,bool)) (*SourceScallopConverter[A],bool) {
    if pushPop==nil || softConstraints==nil { return nil,false }
    return newSourceScallopConverter[A](sourceScallopManyArgType,func(s sourceScallopCallList)(*sourceScallopParseResult[A],bool){
        if !s.Known() { return nil,false }
        if s.IsEmpty() { return sourceScallopRight(sourceoption.None[A]()),true }
        call:=sourcewriterlist.Head(s)
        if !call.known() { return nil,false }
        if !call.args.IsEmpty() {
            text:=sourcewriterlist.Head(call.args)
            if sourcewriterlist.DropOne(call.args).IsEmpty() && sourcewriterlist.DropOne(s).IsEmpty() {
                if !utf8.ValidString(text) { return nil,false }
                var get func()(A,bool)
                switch text {
                case "pp","pP","Pp","PP": get=pushPop
                case "sc","sC","Sc","SC": get=softConstraints
                }
                if get!=nil {
                    value,known:=get()
                    if !known { return nil,false }
                    return sourceScallopRight(sourceoption.Some(value)),true
                }
            }
        }
        return sourceScallopLeft[A]("unexpected arguments"),true
    })
}

// Original Seq patterns over the selected actual List input, no numeric
// conversion or case folding.
func SourceSiliconExhaleModeConverter[A any](greedy, moreComplete, moreCompleteOnDemand func()(A,bool)) (*SourceScallopConverter[A],bool) {
    if greedy==nil || moreComplete==nil || moreCompleteOnDemand==nil { return nil,false }
    return newSourceScallopConverter[A](sourceScallopManyArgType,func(s sourceScallopCallList)(*sourceScallopParseResult[A],bool){
        if !s.Known() { return nil,false }
        if s.IsEmpty() { return sourceScallopRight(sourceoption.None[A]()),true }
        call:=sourcewriterlist.Head(s)
        if !call.known() { return nil,false }
        if !call.args.IsEmpty() {
            text:=sourcewriterlist.Head(call.args)
            if sourcewriterlist.DropOne(call.args).IsEmpty() && sourcewriterlist.DropOne(s).IsEmpty() {
                if !utf8.ValidString(text) { return nil,false }
                var get func()(A,bool)
                switch text {
                case "0": get=greedy
                case "1": get=moreComplete
                case "2": get=moreCompleteOnDemand
                }
                if get!=nil {
                    value,known:=get()
                    if !known { return nil,false }
                    return sourceScallopRight(sourceoption.Some(value)),true
                }
            }
        }
        return sourceScallopLeft[A]("unexpected arguments"),true
    })
}
