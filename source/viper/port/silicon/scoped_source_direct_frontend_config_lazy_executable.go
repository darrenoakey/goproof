// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Config.scala f6a8ac73 7d9c58fb z3Exe/cvc5Exe
// lazy vals. Scala Properties.scala24dee49a and ArrayOps.scala08758e2a.
// JDK21 System.java9d9dbf88, Paths.java216fef4a, Files.java2ff8819a.
// Actual source environment/path/array owners required; no host access.
package silicon

import (
    "strings"
    "unicode/utf8"
    "gobra-direct/viper/deps/sourceoption"
)

// Actual selected System/Properties/String/Path services. Nullable Java
// strings are represented by the known Option; None denotes actual null,
// while unknown effects remain false, not a default environment value.
type sourceDirectConfigExecutableEffects[A,P any] struct {
    getProperty func(string)(sourceoption.Option[string],bool)
    getenv func(string)(sourceoption.Option[string],bool)
    propertiesModule func()bool
    split func(string,string)(A,bool)
    arrayLength func(A)(int32,bool)
    arrayElement func(A,int32)(string,bool)
    pathsGetTwo func(string,string)(P,bool)
    filesExists func(P)(bool,bool)
    pathToString func(P)(string,bool)
}

// Original independent eager System.getProperty("os.name")
// toLowerCase.startsWith("windows") on each lazy initializer, before
// the explicit raw executable option's value is demanded.
func sourceDirectConfigIsWindows[L,A,P any](locale *sourceDirectDefaultLocaleOwner[L],w sourceDirectConfigExecutableEffects[A,P])(bool,bool) {
    if w.getProperty==nil { return false,false }
    property,known:=w.getProperty("os.name")
    if !known || !property.Known() || property.IsEmpty() { return false,false }
    lower,known:=locale.sourceConfigLowercase(property.Get())
    if !known { return false,false }
    return strings.HasPrefix(lower,"windows"),true
}

func sourceDirectConfigExecutableName(name string,windows bool) string {
    if windows { return name+".exe" }
    return name
}

// ArrayOps.find calls indexWhere then independently reads xs(idx) for
// Some(xs(idx)). No precomputed directory list or native PATH lookup.
func sourceDirectConfigFindExecutableDirectory[A,P any](array A,filename string,w sourceDirectConfigExecutableEffects[A,P])(sourceoption.Option[string],bool) {
    unknown:=sourceoption.Option[string]{}
    for i:=int32(0);;i++ {
        if w.arrayLength==nil { return unknown,false }
        length,known:=w.arrayLength(array)
        if !known || length<0 { return unknown,false }
        if i>=length { return sourceoption.None[string](),true }
        if w.arrayElement==nil { return unknown,false }
        dirname,known:=w.arrayElement(array,i)
        if !known || w.pathsGetTwo==nil { return unknown,false }
        path,known:=w.pathsGetTwo(dirname,filename)
        if !known || w.filesExists==nil { return unknown,false }
        found,known:=w.filesExists(path)
        if !known { return unknown,false }
        if found {
            dirname,known=w.arrayElement(array,i)
            if !known { return unknown,false }
            return sourceoption.Some(dirname),true
        }
    }
}

func sourceDirectConfigZ3Exe[L,A,P any](o *sourceDirectSiliconConfigOwner,locale *sourceDirectDefaultLocaleOwner[L],w sourceDirectConfigExecutableEffects[A,P])(string,bool) {
    if !o.sourceComplete() || o.validations.executable==nil || o.validations.timeout.previous==nil ||
        o.validations.timeout.previous.localeOwner!=locale { return "",false }
    return o.z3Exe.GetQualified(func()(string,bool){
        windows,known:=sourceDirectConfigIsWindows(locale,w)
        if !known { return "",false }
        raw,known:=o.validations.executable.rawZ3Exe.ToOption()
        if !known { return "",false }
        if raw.IsDefined() { return raw.Get(),true }
        module,known:=sourceStdIOProverModuleValue("Z3",o.z3Module)
        if !known || w.getenv==nil { return "",false }
        env,known:=w.getenv(module.environment)
        if !known || !env.Known() { return "",false }
        if env.IsDefined() { return env.Get(),true }
        filename:=sourceDirectConfigExecutableName("z3",windows)
        path,known:=w.getenv("PATH")
        if !known || !path.Known() || path.IsEmpty() { return "",false }
        separator:=":"
        if windows { separator=";" }
        if w.split==nil { return "",false }
        directories,known:=w.split(path.Get(),separator)
        if !known { return "",false }
        found,known:=sourceDirectConfigFindExecutableDirectory(directories,filename,w)
        if !known { return "",false }
        if found.IsEmpty() { return filename,true }
        // Original Some(dirname) branch repeats Paths.get and then toString.
        actual,known:=w.pathsGetTwo(found.Get(),filename)
        if !known || w.pathToString==nil { return "",false }
        return w.pathToString(actual)
    },func(value string)bool{return utf8.ValidString(value)})
}

func sourceDirectConfigCvc5Exe[L,A,P any](o *sourceDirectSiliconConfigOwner,locale *sourceDirectDefaultLocaleOwner[L],w sourceDirectConfigExecutableEffects[A,P])(string,bool) {
    if !o.sourceComplete() || o.validations.executable==nil || o.validations.timeout.previous==nil ||
        o.validations.timeout.previous.localeOwner!=locale { return "",false }
    return o.cvc5Exe.GetQualified(func()(string,bool){
        windows,known:=sourceDirectConfigIsWindows(locale,w)
        if !known { return "",false }
        raw,known:=o.validations.executable.rawCvc5Exe.ToOption()
        if !known { return "",false }
        if raw.IsDefined() { return raw.Get(),true }
        // Original Properties.envOrNone receiver before its argument
        // Cvc5ProverStdIO.exeEnvironmentalVariable, then System.getenv.
        if w.propertiesModule==nil || !w.propertiesModule() { return "",false }
        module,known:=sourceStdIOProverModuleValue("cvc5",o.cvc5Module)
        if !known || w.getenv==nil { return "",false }
        env,known:=w.getenv(module.environment)
        if !known || !env.Known() { return "",false }
        if env.IsDefined() { return env.Get(),true }
        return sourceDirectConfigExecutableName("cvc5",windows),true
    },func(value string)bool{return utf8.ValidString(value)})
}
