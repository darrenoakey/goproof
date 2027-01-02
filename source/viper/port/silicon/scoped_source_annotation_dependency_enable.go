// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.
//
// Source: Silicon DependencyAnalyzer.scala86-90,102-105.
package silicon

import (
    "unicode/utf16"
    "unicode/utf8"

    "gobra-direct/viper/rt"
    "gobra-direct/viper/silver"
)

// Original getAllInfos.filter.map.headOption is strict in the selected
// source list. Complete the filter before any Map1.apply; complete all
// applications even though only the first vector is later demanded.
// No materialized ordinary Map or copied value Vector.
func sourceAnnotationEnableAnalysis(info silver.Info,key string)rt.Option[bool]{
    infos:=silver.Info_GetAllInfos[*silver.AnnotationInfo](info)
    var matching []*silver.AnnotationInfo
    for _,ai:=range infos{
        if !ai.HasScopedSourceMap1(){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source dependency annotation Map1"})}
        if silver.AnnotationInfo_Contains(ai,key){matching=append(matching,ai)}
    }
    var mapped []silver.SourceAnnotationValuesVector
    for _,ai:=range matching{mapped=append(mapped,ai.ScopedSourceMap1Apply(key))}
    if len(mapped)==0{return rt.None[bool]()}
    // Actual annotation.isDefined && annotation.get.nonEmpty then
    // annotation.get.head.toBooleanOption. No later value is read.
    first:=mapped[0]
    if first.Len()==0{return rt.None[bool]()}
    value,known:=first.SourceBackendAnnotationValueAt(0)
    if !known||!utf8.ValidString(value){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source dependency annotation head"})}
    if sourceAnnotationBoolStringEqual(value,"true"){return rt.Some(true)}
    if sourceAnnotationBoolStringEqual(value,"false"){return rt.Some(false)}
    return rt.None[bool]()
}

// Independent finite truth table for String.equalsIgnoreCase against
// the only source literals "true"/"false". JDK21 UnicodeData's uppercase
// then lowercase mappings for a,e,f,l,r,s,t,u give exactly ASCII upper/
// lowercase and U+017F (long s). No general Unicode casefold claim.
func sourceAnnotationBoolStringEqual(value,literal string)bool{
    chars:=utf16.Encode([]rune(value))
    if len(chars)!=len(literal){return false}
    for i,c:=range chars{
        if c==uint16(literal[i])||c==uint16(literal[i]-'a'+'A'){continue}
        if literal[i]=='s'&&c==0x017f{continue}
        return false
    }
    return true
}
