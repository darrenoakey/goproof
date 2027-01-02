// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.
//
// Source: Silicon AnnotationSupporter.scala23-40 and package.scala17-21.
package silicon

import (
    "fmt"
    "gobra-direct/viper/deps/scala21318treeseqmap"
    "unicode/utf8"

    "gobra-direct/viper/silver"
)

// Actual Vector.flatMap callback stream with original proper substring
// and Tuple2 ownership retained. No TreeSeqMap has yet been constructed.
func sourceAnnotationProverConfigPairs(ai *silver.AnnotationInfo,member silver.Member,reporter silver.Reporter,key func()string)([]*scala21318treeseqmap.ConfigPair,bool){
    if !silver.AnnotationInfo_Contains(ai,key()){return nil,false}
    values:=ai.ScopedSourceMap1Apply(key())
    var pairs []*scala21318treeseqmap.ConfigPair
    for i,n:=0,values.Len();i<n;i++{
        value,known:=values.SourceBackendAnnotationValueAt(i)
        if !known||!utf8.ValidString(value){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source proverConfigArgs Vector element"})}
        pair,found:=scala21318treeseqmap.SplitConfigPair(value)
        if !found{
            annotation,name:=key(),member.Name()
            annotationSupporterWarning(reporter,member,fmt.Sprintf(
                "Invalid %s annotation %s on member %s. Required format for each option is optionName=value.",
                annotation,value,name))
        }else{
            pairs=append(pairs,pair)
        }
    }
    return pairs,true
}

// Silicon toMap = Map.empty ++ it only when the source annotation
// guard matched; the unmatched arm returns canonical Map.empty.
func sourceAnnotationProverConfigMap(ai *silver.AnnotationInfo,member silver.Member,reporter silver.Reporter,key func()string)*scala21318treeseqmap.ConfigTreeSeqMap{
    pairs,matched:=sourceAnnotationProverConfigPairs(ai,member,reporter,key)
    m:=scala21318treeseqmap.EmptyConfigMap()
    if matched{return m.ConcatPairs(pairs)}
    return m
}
