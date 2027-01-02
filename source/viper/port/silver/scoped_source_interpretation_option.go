// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Domain source Option of actual immutable interpretation map;
// native Option is compatibility projection only.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/rt")
func sourceInterpretationOptionNative(o sourceoption.Option[*sourceInterpretationMap])(rt.Option[rt.Map[string,string]],bool){
    var no rt.Option[rt.Map[string,string]]
    if !o.Known(){return no,false}
    if o.IsEmpty(){return rt.None[rt.Map[string,string]](),true}
    m:=o.Get();if !sourceInterpretationMapKnown(m){return no,false}
    return rt.Some(m.native),true
}
func sourceInterpretationOptionMatches(native rt.Option[rt.Map[string,string]],actual sourceoption.Option[*sourceInterpretationMap])bool{
    if !actual.Known()||native.IsEmpty()!=actual.IsEmpty(){return false}
    if actual.IsEmpty(){return true}
    o:=actual.Get()
    return sourceInterpretationMapKnown(o)&&native.Get()==o.native
}
func sourceInterpretationMapEqual(a,b *sourceInterpretationMap)(bool,bool){
    if !sourceInterpretationMapKnown(a)||!sourceInterpretationMapKnown(b){return false,false}
    if a==b||a.empty!=nil&&a.empty==b.empty{return true,true}
    return scalachamp.SourceMapValueEqual(a.source,b.source,SourceCauseStringEqual)
}
func sourceInterpretationOptionEqual(a,b sourceoption.Option[*sourceInterpretationMap])(bool,bool){
    if !a.Known()||!b.Known(){return false,false}
    if sourceoption.Same(a,b){return true,true}
    if a.IsEmpty()||b.IsEmpty(){return false,true}
    return sourceInterpretationMapEqual(a.Get(),b.Get())
}
func sourceParsedDomainInterpretationOption(o sourceoption.Option[*PDomainInterpretations])(sourceoption.Option[*sourceInterpretationMap],bool){
    no:=sourceoption.None[*sourceInterpretationMap]()
    if !o.Known(){return no,false}
    if o.IsEmpty(){return no,true}
    m,k:=sourcePDomainInterpretationMap(o.Get());if !k{return no,false}
    return sourceoption.Some(m),true
}
