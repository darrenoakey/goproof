// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.
//
// Source: Silicon AnnotationSupporter.scala99-123, Config.scala1002-1004.
package silicon

import (
    "fmt"
    "unicode/utf16"
    "unicode/utf8"

    "gobra-direct/viper/deps/jdk21parseint"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/silver"
)

// Source Map1.apply is outside the catch region. The narrow admitted
// try body has exactly three possible ordinary failures: MatchError
// for non-singleton Seq, NumberFormatException for invalid string,
// NoSuchElementException for an absent enumeration ID. Each reaches
// the same source catch warning. An unresolved native representation
// is technical, not an ordinary source Throwable to be caught.
func sourceAnnotationStateMode(ai *silver.AnnotationInfo,member silver.Member,reporter silver.Reporter,key func()string)rt.Option[*rt.EnumValue]{
    if !silver.AnnotationInfo_Contains(ai,key()){return rt.None[*rt.EnumValue]()}
    values:=ai.ScopedSourceMap1Apply(key())
    head:=func()string{
        v,known:=values.SourceBackendAnnotationValueAt(0)
        if !known||!utf8.ValidString(v){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source StateConsolidationMode Seq element"})}
        return v
    }
    matches:=func(literal string)bool{return values.Len()==1&&head()==literal}
    var mode *rt.EnumValue
    failed:=false
    switch{
    case matches("minimal"):mode=StateConsolidationMode.Minimal()
    case matches("default"):mode=StateConsolidationMode.Default()
    case matches("retrying"):mode=StateConsolidationMode.Retrying()
    case matches("minimalRetrying"):mode=StateConsolidationMode.MinimalRetrying()
    case matches("moreCompleteExhale"):mode=StateConsolidationMode.MoreCompleteExhale()
    case matches("lastRetry"):mode=StateConsolidationMode.LastRetry()
    case matches("retryingFailOnly"):mode=StateConsolidationMode.RetryingFailOnly()
    case matches("lastRetryFailOnly"):mode=StateConsolidationMode.LastRetryFailOnly()
    case values.Len()==1:
        vl:=head()
        n,valid:=jdk21parseint.Parse(utf16.Encode([]rune(vl)))
        if !valid{failed=true;break}
        // Enumeration.apply = vmap(x); concrete original eight Value
        // allocations in source order, no extra Values sort.
        switch n{
        case 0:mode=StateConsolidationMode.Minimal()
        case 1:mode=StateConsolidationMode.Default()
        case 2:mode=StateConsolidationMode.Retrying()
        case 3:mode=StateConsolidationMode.MinimalRetrying()
        case 4:mode=StateConsolidationMode.MoreCompleteExhale()
        case 5:mode=StateConsolidationMode.LastRetry()
        case 6:mode=StateConsolidationMode.RetryingFailOnly()
        case 7:mode=StateConsolidationMode.LastRetryFailOnly()
        default:failed=true
        }
    default:failed=true
    }
    if failed{
        // The actual catch handler is outside the try body and does
        // not render the vector or catch failures of the reporter.
        name,annotation:=member.Name(),key()
        annotationSupporterWarning(reporter,member,fmt.Sprintf(
            "Member %s has invalid %s annotation value. Annotation will be ignored.",name,annotation))
        return rt.None[*rt.EnumValue]()
    }
    if mode==nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source StateConsolidationMode enum owner"})}
    return rt.Some(mode)
}
