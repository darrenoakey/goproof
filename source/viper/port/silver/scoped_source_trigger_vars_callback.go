// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
//
// Pinned Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74:
// GenericTriggerGenerator.scala200–211, Triggers.scala getVarsInExp,
// Expressions.scala204–217. Actual per-argument variable foreach
// callback with a separately retained source collection owner.
// No complete trigger-generation claim or active dispatch.
package silver

// A technical source qualification failure, not absence of matching
// variables or a solver/verifier outcome. In the real ReduceTree
// callback an unknown collection cannot return an empty valid result.
type SourceTriggerVariablesUnavailable struct{ Stage string }
func(e SourceTriggerVariablesUnavailable)Error()string{return e.Stage}

// Actual source override returns Expressions.getContainedVariablesExcludingLet
// and the generator immediately foreaches that Set. Keep the concrete
// retained iterator instead of projecting back through rt.Set.
// No source mode assignment, default generator mutation or invocation.
func(d *ScopedSourceTriggerLocalVars) foreachContained(arg Exp, visit func(*LocalVar)){
    s,known:=d.ContainedVariablesExcludingLet(arg)
    if !known{panic(SourceTriggerVariablesUnavailable{Stage:"source trigger contained-variable Set"})}
    if !s.Each(func(v *LocalVar)bool{visit(v);return true}){
        panic(SourceTriggerVariablesUnavailable{Stage:"source trigger contained-variable iterator"})
    }
}
