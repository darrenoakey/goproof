// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Config.scala 7d9c58fb,
// logLevel singleArgConverter(level => level.toUpperCase).
// Selected represented ASCII value law, based on OpenJDK21 String.java
// 5c234d4d, StringLatin1.java 7c12e571, ConditionalSpecialCasing.java
// 17ec3601, Locale.java 8fac36fb. No physical JVM Locale lifecycle,
// Unicode table, locale getter, source String identity or CLI binding.
package silicon

import "strings"

// This predicate is only the ASCII represented value of the Latin1
// changed-character scan. Caller must perform the original no-argument
// String.toUpperCase Locale.getDefault demand first. Language is not
// demanded if no character would change.
func sourceDirectConfigASCIILowercasePresent(input string) (bool,bool) {
    lower:=false
    for i:=0;i<len(input);i++ {
        x:=input[i]
        if x>127 { return false,false }
        if x>='a' && x<='z' { lower=true }
    }
    return lower,true
}

// Pure selected ASCII uppercase value, with the actual retained Locale
// language supplied by a future qualified caller. The language value is
// known only from the original immutable Locale.getLanguage, not from
// process environment, assumed English, or an arbitrary user substitute.
// Turkish/Azeri lowercase i expands to U+0130; Lithuania's contextual
// combining-dot rule cannot apply to ASCII input. Other ASCII mappings
// are the ordinary Latin uppercase values. Non-ASCII is unqualified.
func sourceDirectConfigASCIIUppercase(input,language string) (string,bool) {
    changed,known:=sourceDirectConfigASCIILowercasePresent(input)
    if !known { return "",false }
    if !changed { return input,true }
    var out strings.Builder
    for i:=0;i<len(input);i++ {
        x:=input[i]
        if x=='i' && (language=="tr" || language=="az") {
            out.WriteRune('\u0130')
        } else if x>='a' && x<='z' {
            out.WriteByte(x-'a'+'A')
        } else {
            out.WriteByte(x)
        }
    }
    return out.String(),true
}
