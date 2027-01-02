// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected source prerequisite for OpenJDK21 Locale.initDefault
// and Locale.getDefault/getLanguage (Locale.java 8fac36fb).
// Java physical Properties, extension parsing, Locale/BaseLocale
// interning/cache and setDefault lifecycle require actual providers.
// No host environment lookup or invented default locale is allowed.
package silicon

import (
    "strings"
    "unicode/utf8"

    "gobra-direct/viper/deps/sourceoption"
)

// Original overloads are retained separately: absence of user.region
// is not equivalent to an existing empty value. An actual provider
// must come from the selected translated Java System/Properties owner.
type sourceDirectDefaultLocaleStartupEffects[P,L,X any] struct {
    privilegedGetProperties func()(P,bool)
    getProperty func(P,string)(sourceoption.Option[string],bool)
    getPropertyDefault func(P,string,string)(string,bool)
    defaultExtensions func(string)(sourceoption.Option[X],bool)
    getInstance func(string,string,string,string,sourceoption.Option[X])(L,bool)
    knownLocale func(L)bool
    language func(L)(string,bool)
}

// This retains the actual successfully initialized Locale instance.
// Its physical publication, class-init failure semantics, concurrent
// updates and setDefault are not admitted by this startup-only owner.
type sourceDirectDefaultLocaleOwner[L any] struct {
    self *sourceDirectDefaultLocaleOwner[L]
    defaultLocale L
    knownLocale func(L)bool
    language func(L)(string,bool)
}

func newSourceDirectDefaultLocaleOwner[P,L,X any](e sourceDirectDefaultLocaleStartupEffects[P,L,X]) (*sourceDirectDefaultLocaleOwner[L],bool) {
    if e.privilegedGetProperties==nil || e.getProperty==nil ||
        e.getPropertyDefault==nil || e.defaultExtensions==nil ||
        e.getInstance==nil || e.knownLocale==nil || e.language==nil {
        return nil,false
    }
    props,known:=e.privilegedGetProperties()
    if !known { return nil,false }
    language,known:=e.getPropertyDefault(props,"user.language","en")
    if !known || !utf8.ValidString(language) { return nil,false }
    region,known:=e.getProperty(props,"user.region")
    if !known || !region.Known() { return nil,false }
    var script,country,variant string
    if region.IsDefined() {
        value:=region.Get()
        if !utf8.ValidString(value) { return nil,false }
        // Old user.region takes precedence; first underscore separates
        // country and variant, including leading/trailing empties.
        i:=strings.IndexByte(value,'_')
        if i<0 {
            country=value
        } else {
            country,variant=value[:i],value[i+1:]
        }
        script=""
    } else {
        script,known=e.getPropertyDefault(props,"user.script","")
        if !known || !utf8.ValidString(script) { return nil,false }
        country,known=e.getPropertyDefault(props,"user.country","")
        if !known || !utf8.ValidString(country) { return nil,false }
        variant,known=e.getPropertyDefault(props,"user.variant","")
        if !known || !utf8.ValidString(variant) { return nil,false }
    }
    extensionText,known:=e.getPropertyDefault(props,"user.extensions","")
    if !known || !utf8.ValidString(extensionText) { return nil,false }
    extensions,known:=e.defaultExtensions(extensionText)
    if !known || !extensions.Known() { return nil,false }
    // None represents original Optional.orElse(null) argument; the
    // actual instance provider must implement original compatibility
    // extensions and retained BaseLocale/cache identity.
    instance,known:=e.getInstance(language,script,country,variant,extensions)
    if !known || !e.knownLocale(instance) { return nil,false }
    owner:=&sourceDirectDefaultLocaleOwner[L]{defaultLocale:instance,
        knownLocale:e.knownLocale,language:e.language}
    owner.self=owner
    return owner,true
}

func(o *sourceDirectDefaultLocaleOwner[L]) sourceGetDefault() (L,bool) {
    var unavailable L
    if o==nil || o.self!=o || o.knownLocale==nil ||
        o.language==nil || !o.knownLocale(o.defaultLocale) {
        return unavailable,false
    }
    return o.defaultLocale,true
}

// Original level.toUpperCase first demands the actual retained default
// Locale, then scans the represented ASCII string. Language getter is
// not demanded for a string already unchanged in the uppercase scan.
func(o *sourceDirectDefaultLocaleOwner[L]) sourceLogLevelUppercase(input string) (string,bool) {
    locale,known:=o.sourceGetDefault()
    if !known { return "",false }
    changed,known:=sourceDirectConfigASCIILowercasePresent(input)
    if !known { return "",false }
    if !changed { return input,true }
    language,known:=o.language(locale)
    if !known || !utf8.ValidString(language) { return "",false }
    // Locale.getLanguage is an immutable BaseLocale field; represented
    // value only, not repeated Java special-casing getter effects.
    return sourceDirectConfigASCIIUppercase(input,language)
}
