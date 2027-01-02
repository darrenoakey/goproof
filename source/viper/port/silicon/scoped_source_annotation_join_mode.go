// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.
//
// Source: Silicon AnnotationSupporter.scala76-97, Config.scala988-998.
package silicon

import (
    "fmt"
    "unicode/utf16"
    "unicode/utf8"

    "gobra-direct/viper/deps/jdk21parseint"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/silver"
)

// Only the concrete retained source Map1 and original JoinMode object.
// Pattern alternatives remain ordered; the Java parser is demanded
// only after the literal patterns all fail and Seq(vl) matches.
func sourceAnnotationJoinMode(ai *silver.AnnotationInfo,member silver.Member,reporter silver.Reporter,key func()string)rt.Option[*rt.EnumValue]{
    if !silver.AnnotationInfo_Contains(ai,key()){return rt.None[*rt.EnumValue]()}
    values:=ai.ScopedSourceMap1Apply(key())
    head:=func()string{
        v,known:=values.SourceBackendAnnotationValueAt(0)
        if !known||!utf8.ValidString(v){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source JoinMode Seq element"})}
        return v
    }
    matches:=func(literal string)bool{return values.Len()==1&&head()==literal}
    switch{
    case values.Len()==0||matches("all"):return rt.Some(JoinMode.All())
    case matches("off"):return rt.Some(JoinMode.Off())
    case matches("impure"):return rt.Some(JoinMode.Impure())
    case values.Len()==1:
        vl:=head()
        n,valid:=jdk21parseint.Parse(utf16.Encode([]rune(vl)))
        if !valid{
            // Only NumberFormatException is caught by the source.
            // A failure of the retained carrier is not such an error.
            name,annotation:=member.Name(),key()
            annotationSupporterWarning(reporter,member,fmt.Sprintf(
                "Member %s has invalid %s annotation value %s. Annotation will be ignored.",name,annotation,vl))
            return rt.None[*rt.EnumValue]()
        }
        // Scala Enumeration.apply is vmap(x), not values.toSeq/sort.
        // The actual closed JoinMode has its three Value allocations
        // in Config.scala order; select those retained objects only.
        switch n{
        case 0:return rt.Some(JoinMode.Off())
        case 1:return rt.Some(JoinMode.Impure())
        case 2:return rt.Some(JoinMode.All())
        default:panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: %d",n)))
        }
    default:
        name,annotation:=member.Name(),key()
        annotationSupporterWarning(reporter,member,fmt.Sprintf(
            "Member %s has invalid %s annotation value %s. Annotation will be ignored.",name,annotation,sourceAnnotationVectorText(values)))
        return rt.None[*rt.EnumValue]()
    }
}
