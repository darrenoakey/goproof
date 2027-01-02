// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Consistency.scala314–316 actual trigger terms foreach,
// validTrigger then strictly eager original interpolated label.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func(o *ConsistencyT)sourceCheckTriggers(t *Trigger,program *Program)bool{
    terms,known:=sourcePrettyTriggerTerms(t);if !known{return false}
    callback:=func(e Exp)bool{
        valid,known:=sourceConsistencyValidTrigger(e,program,make(map[Exp]bool));if !known{return false}
        // String interpolation is strict, even when the property
        // holds: actual Trigger.toString independently for each term.
        rendered,known:=sourcePrettyRenderTrigger(t);if !known{return false}
        label:=rendered+" is not a valid Trigger"
        if !valid{
            // Qualify original mutable message receiver before the
            // actual failed record; do not promote unknown native data.
            if !sourceProgramListMatches(o.sourceMessages,o.messages){return false}
        }
        o.RecordIfNot(t,valid,label)
        return true
    }
    if terms.list.Known(){return sourcewriterlist.Forall(terms.list,callback)}
    for i:=0;i<terms.vector.Len();i++{if !callback(terms.vector.At(i)){return false}}
    return true
}
