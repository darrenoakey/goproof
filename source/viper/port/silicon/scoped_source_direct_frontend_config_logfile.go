// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala f6a8ac73 7d9c58fb getProverLogfile/
// proverLogFile defs. Actual JDK21 Paths.get216fef4a source provider
// retained. This constructs no file, log, or actual path.
package silicon

import "unicode/utf8"

type sourceDirectConfigLogPathEffects[P any] struct {
    // Original distinct Paths.get varargs occurrences, actual provider.
    pathsGetOne func(string)(P,bool)
    pathsGetTwo func(string,string)(P,bool)
}

func sourceDirectConfigGetProverLogfile[L,P any](o *sourceDirectSiliconConfigOwner,locale *sourceDirectDefaultLocaleOwner[L],suffix string,raw ConfigValue[string],w sourceDirectConfigLogPathEffects[P])(P,bool) {
    var unknown P
    if !o.sourceComplete() || o.validations.executable==nil ||
        o.validations.timeout.previous==nil || o.validations.timeout.previous.localeOwner!=locale ||
        !utf8.ValidString(suffix) { return unknown,false }
    executable:=o.validations.executable
    switch value:=raw.(type) {
    case *UserValue[string]:
        if value==nil { return unknown,false }
        logfile:=value.Value()
        lower,known:=locale.sourceConfigLowercase(logfile)
        if !known { return unknown,false }
        if lower=="$infile" {
            // Original sys.error("Implementation missing"); actual typed
            // RuntimeException occurrence remains unqualified. No path.
            return unknown,false
        }
        if w.pathsGetOne==nil { return unknown,false }
        return w.pathsGetOne(logfile+"-"+suffix+"."+executable.proverLogFileExtension)
    case *DefaultValue[string]:
        if value==nil { return unknown,false }
        // Original DefaultValue(_) ignores the contained value, then
        // tempDirectory() is evaluated before the filename argument.
        directory,known:=o.validations.timeout.tempDirectory.Apply()
        if !known || w.pathsGetTwo==nil { return unknown,false }
        return w.pathsGetTwo(directory,executable.defaultRawProverLogFile+"-"+suffix+"."+executable.proverLogFileExtension)
    default:
        // Original nonmatching ConfigValue MatchError not substituted.
        return unknown,false
    }
}

// Original rawProverLogFile apply first, then getProverLogfile.
// The caller supplies the exact suffix, including the default empty
// String at its existing default-argument occurrence.
func sourceDirectConfigProverLogFile[L,P any](o *sourceDirectSiliconConfigOwner,locale *sourceDirectDefaultLocaleOwner[L],suffix string,w sourceDirectConfigLogPathEffects[P])(P,bool) {
    var unknown P
    if !o.sourceComplete() || o.validations.executable==nil { return unknown,false }
    raw,known:=o.validations.executable.rawProverLogFile.Apply()
    if !known { return unknown,false }
    return sourceDirectConfigGetProverLogfile(o,locale,suffix,raw,w)
}
