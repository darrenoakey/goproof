// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.
//
// Selected original Silicon AnnotationInfo weight patterns. Numeric
// parsing is in separately licensed, attributed dependency packages.
package silicon

import (
    "strings"
    "unicode/utf16"
    "unicode/utf8"

    "gobra-direct/viper/deps/scala21318parseint"
    "gobra-direct/viper/deps/jdk21parseint"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/silver"
)

func sourceAnnotationWeight(ai *silver.AnnotationInfo,invalid func(silver.SourceAnnotationValuesVector))rt.Option[int]{
    if !silver.AnnotationInfo_Contains(ai,"weight"){return rt.None[int]()}
    v:=ai.ScopedSourceMap1Apply("weight")
    if v.Len()==1{
        w,known:=v.SourceBackendAnnotationValueAt(0)
        if !known||!utf8.ValidString(w){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source weight Seq element"})}
        n,ok:=scala21318parseint.Parse(utf16.Encode([]rune(w)))
        if ok&&n>=0{
            result,parsed:=jdk21parseint.Parse(utf16.Encode([]rune(w)))
            if !parsed{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source weight Java parseInt"})}
            return rt.Some(int(result))
        }
    }
    if invalid!=nil{invalid(v)}
    return rt.None[int]()
}

func sourceAnnotationVectorText(values silver.SourceAnnotationValuesVector)string{
    var b strings.Builder
    b.WriteString("Vector(")
    for i,n:=0,values.Len();i<n;i++{
        if i!=0{b.WriteString(", ")}
        v,known:=values.SourceBackendAnnotationValueAt(i)
        if !known||!utf8.ValidString(v){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source annotation Vector.toString"})}
        b.WriteString(v)
    }
    b.WriteString(")")
    return b.String()
}
