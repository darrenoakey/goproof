// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silicon src/main/scala/supporters/AnnotationSupporter.scala

package silicon

import (
	"fmt"
	"strconv"
	"strings"
    "unicode/utf8"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// AnnotationSupporterT is the object AnnotationSupporter.
type AnnotationSupporterT struct{ _ byte }

var AnnotationSupporter = &AnnotationSupporterT{}

func (*AnnotationSupporterT) ProverConfigAnnotation() string { return "proverConfigArgs" }
func (*AnnotationSupporterT) ExhaleModeAnnotation() string   { return "exhaleMode" }
func (*AnnotationSupporterT) ExhaleModeAnnotationQP() string { return "exhaleModeQP" }
func (*AnnotationSupporterT) JoinModeAnnotation() string     { return "moreJoins" }
func (*AnnotationSupporterT) StateConsolidationModeAnnotation() string {
	return "stateConsolidationMode"
}

// annotationSupporterWarning reports an AnnotationWarning for the member.
func annotationSupporterWarning(reporter silver.Reporter, member silver.Member, text string) {
	reporter.Report(silver.NewAnnotationWarning(text))
}

func (o *AnnotationSupporterT) GetProverConfigArgs(member silver.Member, reporter silver.Reporter) rt.Map[string, string] {
	if ai, ok := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](member.Info()).Unpack(); ok {
        if ai.HasScopedSourceMap1(){
            // Actual source TreeSeqMap producer now completes. The
            // current ordinary return type and downstream decider owner
            // cannot yet admit it. Never project it to an rt.Map.
            sourceAnnotationProverConfigMap(ai,member,reporter,o.ProverConfigAnnotation)
            panic(silver.SourceAnnotationInfoUnavailable{Stage:"source proverConfigArgs Decider owner"})
        }
		if ai.Values().Contains(o.ProverConfigAnnotation()) {
			pairs := []rt.Tuple2[string, string]{}
			for _, str := range ai.Values().Apply(o.ProverConfigAnnotation()) {
				index := strings.Index(str, "=")
				if index == -1 {
					annotationSupporterWarning(reporter, member, fmt.Sprintf(
						"Invalid %s annotation %s on member %s. Required format for each option is optionName=value.",
						o.ProverConfigAnnotation(), str, member.Name()))
				} else {
					pairs = append(pairs, rt.T2(str[:index], str[index+1:]))
				}
			}
			return rt.MapOf(pairs...)
		}
	}
	return rt.EmptyMap[string, string]()
}

// annotationSupporterEnumWithId resolves Enumeration.apply(id): the value with that id.
func annotationSupporterEnumWithId(values []*rt.EnumValue, id int) *rt.EnumValue {
	for _, v := range values {
		if v.Id() == id {
			return v
		}
	}
	panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: %d", id)))
}

func (o *AnnotationSupporterT) GetExhaleMode(member silver.Member, reporter silver.Reporter) rt.Option[ExhaleMode] {
	if ai, ok := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](member.Info()).Unpack(); ok {
        if ai.HasScopedSourceMap1(){
            return sourceAnnotationExhaleMode(ai,member,reporter,o.ExhaleModeAnnotation)
        }
		if ai.Values().Contains(o.ExhaleModeAnnotation()) {
			v := ai.Values().Apply(o.ExhaleModeAnnotation())
			switch {
			case annotationSupporterSliceEq(v, []string{"0"}) || annotationSupporterSliceEq(v, []string{"greedy"}):
				return rt.Some[ExhaleMode](Greedy)
			case annotationSupporterSliceEq(v, []string{"1"}) || annotationSupporterSliceEq(v, []string{"mce"}) || annotationSupporterSliceEq(v, []string{"moreCompleteExhale"}):
				return rt.Some[ExhaleMode](MoreComplete)
			case annotationSupporterSliceEq(v, []string{"2"}) || annotationSupporterSliceEq(v, []string{"mceOnDemand"}):
				return rt.Some[ExhaleMode](MoreCompleteOnDemand)
			default:
				annotationSupporterWarning(reporter, member, fmt.Sprintf(
					"Member %s has invalid %s annotation value %s. Annotation will be ignored.",
					member.Name(), o.ExhaleModeAnnotation(), rt.Str(v)))
				return rt.None[ExhaleMode]()
			}
		}
	}
	return rt.None[ExhaleMode]()
}

func (o *AnnotationSupporterT) GetExhaleModeQP(member silver.Member, reporter silver.Reporter) rt.Option[ExhaleMode] {
	if ai, ok := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](member.Info()).Unpack(); ok {
        if ai.HasScopedSourceMap1(){
            return sourceAnnotationExhaleMode(ai,member,reporter,o.ExhaleModeAnnotationQP)
        }
		if ai.Values().Contains(o.ExhaleModeAnnotationQP()) {
			v := ai.Values().Apply(o.ExhaleModeAnnotationQP())
			switch {
			case annotationSupporterSliceEq(v, []string{"0"}) || annotationSupporterSliceEq(v, []string{"greedy"}):
				return rt.Some[ExhaleMode](Greedy)
			case annotationSupporterSliceEq(v, []string{"1"}) || annotationSupporterSliceEq(v, []string{"mce"}) || annotationSupporterSliceEq(v, []string{"moreCompleteExhale"}):
				return rt.Some[ExhaleMode](MoreComplete)
			case annotationSupporterSliceEq(v, []string{"2"}) || annotationSupporterSliceEq(v, []string{"mceOnDemand"}):
				return rt.Some[ExhaleMode](MoreCompleteOnDemand)
			default:
				annotationSupporterWarning(reporter, member, fmt.Sprintf(
					"Member %s has invalid %s annotation value %s. Annotation will be ignored.",
					member.Name(), o.ExhaleModeAnnotationQP(), rt.Str(v)))
				return rt.None[ExhaleMode]()
			}
		}
	}
	return rt.None[ExhaleMode]()
}

func (o *AnnotationSupporterT) GetJoinMode(member silver.Member, reporter silver.Reporter) rt.Option[*rt.EnumValue] {
	if ai, ok := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](member.Info()).Unpack(); ok {
        if ai.HasScopedSourceMap1(){
            return sourceAnnotationJoinMode(ai,member,reporter,o.JoinModeAnnotation)
        }
		if ai.Values().Contains(o.JoinModeAnnotation()) {
			v := ai.Values().Apply(o.JoinModeAnnotation())
			switch {
			// Upstream match: case Seq() | Seq("all") => and case Seq("off") => / Seq("impure") => / Seq(vl) =>
			case len(v) == 0 || annotationSupporterSliceEq(v, []string{"all"}):
				return rt.Some(JoinMode.All())
			case annotationSupporterSliceEq(v, []string{"off"}):
				return rt.Some(JoinMode.Off())
			case annotationSupporterSliceEq(v, []string{"impure"}):
				return rt.Some(JoinMode.Impure())
			case len(v) == 1:
				vl := v[0]
				n, err := strconv.ParseInt(vl, 10, 32) // toInt
				if err != nil {
					annotationSupporterWarning(reporter, member, fmt.Sprintf(
						"Member %s has invalid %s annotation value %s. Annotation will be ignored.",
						member.Name(), o.JoinModeAnnotation(), vl))
					return rt.None[*rt.EnumValue]()
				}
				return rt.Some(annotationSupporterEnumWithId(JoinMode.Values(), int(n)))
			default:
				annotationSupporterWarning(reporter, member, fmt.Sprintf(
					"Member %s has invalid %s annotation value %s. Annotation will be ignored.",
					member.Name(), o.JoinModeAnnotation(), rt.Str(v)))
				return rt.None[*rt.EnumValue]()
			}
		}
	}
	return rt.None[*rt.EnumValue]()
}

func (o *AnnotationSupporterT) GetStateConsolidationMode(member silver.Member, reporter silver.Reporter) rt.Option[*rt.EnumValue] {
	if ai, ok := silver.Info_GetUniqueInfo[*silver.AnnotationInfo](member.Info()).Unpack(); ok {
        if ai.HasScopedSourceMap1(){
            return sourceAnnotationStateMode(ai,member,reporter,o.StateConsolidationModeAnnotation)
        }
		if ai.Values().Contains(o.StateConsolidationModeAnnotation()) {
			modeAnnotation := ai.Values().Apply(o.StateConsolidationModeAnnotation())
			return rt.TryCatch(func() rt.Option[*rt.EnumValue] {
				var mode *rt.EnumValue
				switch {
				case annotationSupporterSliceEq(modeAnnotation, []string{"minimal"}):
					mode = StateConsolidationMode.Minimal()
				case annotationSupporterSliceEq(modeAnnotation, []string{"default"}):
					mode = StateConsolidationMode.Default()
				case annotationSupporterSliceEq(modeAnnotation, []string{"retrying"}):
					mode = StateConsolidationMode.Retrying()
				case annotationSupporterSliceEq(modeAnnotation, []string{"minimalRetrying"}):
					mode = StateConsolidationMode.MinimalRetrying()
				case annotationSupporterSliceEq(modeAnnotation, []string{"moreCompleteExhale"}):
					mode = StateConsolidationMode.MoreCompleteExhale()
				case annotationSupporterSliceEq(modeAnnotation, []string{"lastRetry"}):
					mode = StateConsolidationMode.LastRetry()
				case annotationSupporterSliceEq(modeAnnotation, []string{"retryingFailOnly"}):
					mode = StateConsolidationMode.RetryingFailOnly()
				case annotationSupporterSliceEq(modeAnnotation, []string{"lastRetryFailOnly"}):
					mode = StateConsolidationMode.LastRetryFailOnly()
				case len(modeAnnotation) == 1:
					n, err := strconv.ParseInt(modeAnnotation[0], 10, 32) // toInt
					if err != nil {
						panic(err)
					}
					mode = annotationSupporterEnumWithId(StateConsolidationMode.Values(), int(n))
				default:
					panic(rt.NewMatchError(modeAnnotation))
				}
				return rt.Some(mode)
			}, func(error) (rt.Option[*rt.EnumValue], bool) { // case _
				annotationSupporterWarning(reporter, member, fmt.Sprintf(
					"Member %s has invalid %s annotation value. Annotation will be ignored.",
					member.Name(), o.StateConsolidationModeAnnotation()))
				return rt.None[*rt.EnumValue](), true
			}, nil)
		}
	}
	return rt.None[*rt.EnumValue]()
}

// annotationSupporterSliceEq compares two string slices as Scala Seq equality does.
func annotationSupporterSliceEq(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// AnnotationSupporter.scala42–72: the two actual literal Seq pattern
// consumers of the original retained Map1 value. Each alternative
// demands length then the one element only if the length matches.
func sourceAnnotationExhaleMode(ai *silver.AnnotationInfo,member silver.Member,reporter silver.Reporter,key func()string)rt.Option[ExhaleMode]{
    if !silver.AnnotationInfo_Contains(ai,key()){return rt.None[ExhaleMode]()}
    values:=ai.ScopedSourceMap1Apply(key())
    matches:=func(literal string)bool{
        if values.Len()!=1{return false}
        v,known:=values.SourceBackendAnnotationValueAt(0)
        if !known||!utf8.ValidString(v){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ExhaleMode Seq element"})}
        return v==literal
    }
    switch{
    case matches("0")||matches("greedy"):
        return rt.Some[ExhaleMode](Greedy)
    case matches("1")||matches("mce")||matches("moreCompleteExhale"):
        return rt.Some[ExhaleMode](MoreComplete)
    case matches("2")||matches("mceOnDemand"):
        return rt.Some[ExhaleMode](MoreCompleteOnDemand)
    default:
        // Source string interpolation demands member.name, annotation
        // key, then actual Vector.toString (Iterable.mkString).
        name,annotation:=member.Name(),key()
        var b strings.Builder
        b.WriteString("Vector(")
        for i,n:=0,values.Len();i<n;i++{
            if i!=0{b.WriteString(", ")}
            v,known:=values.SourceBackendAnnotationValueAt(i)
            if !known||!utf8.ValidString(v){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ExhaleMode Vector.toString"})}
            b.WriteString(v)
        }
        b.WriteString(")")
        annotationSupporterWarning(reporter,member,fmt.Sprintf(
            "Member %s has invalid %s annotation value %s. Annotation will be ignored.",name,annotation,b.String()))
        return rt.None[ExhaleMode]()
    }
}
