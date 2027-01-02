// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Consistency.scala239–260 selected library List/List quantifier
// original trigger map, variable foreach and independent term checks.
package silver
import(
    "fmt"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
func sourceLibraryQuantifierTriggerCheck(q QuantifiedExp)(*scopedSourceTriggerList[*ConsistencyError],bool){
    fields,known:=sourceLibraryQuantifierFields(q);if !known{return nil,false}
    law,known:=NewScopedSourceTriggerLocalVars();if !known{return nil,false}
    // Actual complete List.map of all contained variable Sets before
    // separately visiting quantified declarations.
    sets,known:=sourceLibrarySeqMap(fields.triggers,func(t *Trigger)(scalachamp.Set[*LocalVar],bool){
        return law.ContainedVariablesExcludingLet(t)
    })
    if !known{return nil,false}
    var errors *scopedSourceTriggerList[*ConsistencyError]
    ok:=sourceLibrarySeqForall(fields.vars,func(v *LocalVarDecl)bool{
        return sourceLibrarySeqForall(sets,func(s scalachamp.Set[*LocalVar])bool{
            found,known:=sourceQuantifierTriggerFindName(s,v)
            if !known{return false}
            if found.IsEmpty(){errors=sourceTriggerListAppend(errors,NewConsistencyError("Variable "+v.Name()+" is not mentioned in one or more triggers.",v.Pos()))}
            return true
        })
    })
    if !ok{return nil,false}
    ok=sourceLibrarySeqForall(fields.triggers,func(t *Trigger)bool{
        terms,known:=ScopedSourceLibraryTriggerTerms(t);if !known{return false}
        return sourcewriterlist.Forall(terms,func(term Exp)bool{
            found,known:=false,true
            // Actual variables.exists short-circuits, each LocalVar
            // lazily demanded at its original stable target lookup.
            allAbsent:=sourceLibrarySeqForall(fields.vars,func(d *LocalVarDecl)bool{
                found,known=scopedSourceTriggerContainsLocal(term,d.LocalVar(),make(map[Node]bool))
                return known&&!found
            })
            if !known||(!allAbsent&&!found){return false}
            if !found{
                message:=fmt.Sprintf("Trigger expression %s does not contain any quantified variable.",rt.Str(term))
                errors=sourceTriggerListAppend(errors,NewConsistencyError(message,term.Pos()))
            }
            return true
        })
    })
    if !ok{return nil,false};return errors,true
}
