// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala f6a8ac73 7d9c58fb uses independent
// String.toLowerCase() demands for rawProverArgs validation guards.
// JDK21 String.java5c234d4d, StringLatin1.java7c12e571,
// ConditionalSpecialCasing.java17ec3601. Represented ASCII value only;
// full Unicode, physical locale lifecycle and String identity held.
package silicon

import (
    "strings"
    "unicode/utf8"
)

func sourceDirectConfigASCIIUppercasePresent(input string) (bool,bool) {
    changed:=false
    for i:=0;i<len(input);i++ {
        x:=input[i]
        if x>127 { return false,false }
        if x>='A' && x<='Z' { changed=true }
    }
    return changed,true
}

// Original no-argument toLowerCase first demands retained default
// Locale, then changes ASCII value units. Turkish/Azeri capital I
// becomes U+0131 (no combining dot can occur in ASCII); Lithuanian
// contextual combining marks are likewise outside this scope.
func(o *sourceDirectDefaultLocaleOwner[L]) sourceConfigLowercase(input string) (string,bool) {
    locale,known:=o.sourceGetDefault()
    if !known { return "",false }
    changed,known:=sourceDirectConfigASCIIUppercasePresent(input)
    if !known { return "",false }
    if !changed { return input,true }
    language,known:=o.language(locale)
    if !known || !utf8.ValidString(language) { return "",false }
    var out strings.Builder
    for i:=0;i<len(input);i++ {
        x:=input[i]
        if x=='I' && (language=="tr" || language=="az") {
            out.WriteRune('\u0131')
        } else if x>='A' && x<='Z' {
            out.WriteByte(x-'A'+'a')
        } else {
            out.WriteByte(x)
        }
    }
    return out.String(),true
}

func(o *sourceDirectDefaultLocaleOwner[L]) sourceConfigLowerContains(input,fragment string) (bool,bool) {
    lower,known:=o.sourceConfigLowercase(input)
    if !known || !utf8.ValidString(fragment) { return false,false }
    // Original contains of the exact ASCII guard literals only; caller
    // retains independent toLowerCase demands for each expression.
    for i:=0;i<len(fragment);i++ { if fragment[i]>127 { return false,false } }
    return strings.Contains(lower,fragment),true
}
