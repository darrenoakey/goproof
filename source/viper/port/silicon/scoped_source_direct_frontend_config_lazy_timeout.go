// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala f6a8ac73 7d9c58fb proverTimeout lazy.
// Scala2.13.18 StringOps f641c792, IterableOnce81e071fe,
// Regex a9017124; JDK21 Character81548aae and actual selected
// Integer.parseInt6b0d7fe5, digit table. No actual solver invocation.
package silicon

import (
    "unicode/utf16"
    "unicode/utf8"

    "gobra-direct/viper/deps/jdk21decimaldigit"
    "gobra-direct/viper/deps/jdk21parseint"
    "gobra-direct/viper/deps/scala21318treeseqmap"
    "gobra-direct/viper/deps/sourceoption"
)

// Actual original Scala Regex constructor/Match source-owner witnesses.
// These are demanded only in the original second orElse branch. No
// host regexp or narrower substitute is supplied.
type sourceDirectConfigTimeoutRegex[R,M any] struct {
    compile func(string)(R,bool)
    findFirstMatchIn func(R,string)(sourceoption.Option[M],bool)
    group func(M,int32)(string,bool)
}

// Original StringOps.forall over UTF-16 Char, Character.isDigit on
// DECIMAL_DIGIT_NUMBER. The existing exact JDK21 decimal digit table
// covers BMP Nd; surrogate code units are not decimal digits.
func sourceDirectConfigTimeoutDigits(s string)(bool,bool) {
    if !utf8.ValidString(s) { return false,false }
    for _,c:=range utf16.Encode([]rune(s)) {
        if jdk21decimaldigit.Digit(c)<0 { return false,true }
    }
    return true,true
}

// Original StringOps.toInt calls Integer.parseInt. An empty/overflowing
// matching value throws NumberFormatException; typed Throwable for that
// demand remains held, never fall through to the next preference.
func sourceDirectConfigTimeoutInt(s string)(int32,bool) {
    if !utf8.ValidString(s) { return 0,false }
    return jdk21parseint.Parse(utf16.Encode([]rune(s)))
}

func sourceDirectConfigProverTimeout[L,R,M any](o *sourceDirectSiliconConfigOwner,locale *sourceDirectDefaultLocaleOwner[L],regex sourceDirectConfigTimeoutRegex[R,M])(int32,bool) {
    if !o.sourceComplete() || o.validations.prover==nil || o.validations.timeout.previous==nil ||
        o.validations.timeout.previous.localeOwner!=locale { return 0,false }
    return o.proverTimeout.GetQualified(func()(int32,bool){
        // Original None.orElse(proverConfigArgs().collectFirst {...}).
        mapping,known:=o.validations.prover.proverConfigArgs.Apply()
        if !known { return 0,false }
        first,known:=scala21318treeseqmap.SourceConfigCollectFirstInt(mapping,
            func(key,value scala21318treeseqmap.SourceTreeSeqKey)(sourceoption.Option[int32],bool){
                unknown:=sourceoption.Option[int32]{}
                k,known:=scala21318treeseqmap.SourceTreeSeqKeyText(key)
                if !known { return unknown,false }
                lower,known:=locale.sourceConfigLowercase(k)
                if !known { return unknown,false }
                if lower!="timeout" { return sourceoption.None[int32](),true }
                v,known:=scala21318treeseqmap.SourceTreeSeqKeyText(value)
                if !known { return unknown,false }
                digits,known:=sourceDirectConfigTimeoutDigits(v)
                if !known { return unknown,false }
                if !digits { return sourceoption.None[int32](),true }
                n,known:=sourceDirectConfigTimeoutInt(v)
                if !known { return unknown,false }
                return sourceoption.Some(n),true
            })
        if !known { return 0,false }
        if first.IsDefined() {
            o.proverTimeoutKnown=true
            return first.Get(),true
        }

        // Original second by-name orElse constructs the Regex before
        // proverArgs.flatMap, even if proverArgs is None.
        if regex.compile==nil { return 0,false }
        pattern,known:=regex.compile(`-t:(\d+)`)
        if !known { return 0,false }
        args,known:=o.sourceProverArgs()
        if !known { return 0,false }
        var timeout int32
        if args.IsDefined() {
            if regex.findFirstMatchIn==nil { return 0,false }
            matched,known:=regex.findFirstMatchIn(pattern,args.Get())
            if !known || !matched.Known() { return 0,false }
            if matched.IsDefined() {
                if regex.group==nil { return 0,false }
                group,known:=regex.group(matched.Get(),1)
                if !known { return 0,false }
                timeout,known=sourceDirectConfigTimeoutInt(group)
                if !known { return 0,false }
            }
        }
        // Original getOrElse(0), only after a known no-match result.
        o.proverTimeoutKnown=true
        return timeout,true
    },func(int32)bool{return o.proverTimeoutKnown})
}
