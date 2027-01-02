// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Desugar.scala5148–5150 and internal Program.scala628:
// Trigger(exprs: Vector[TriggerExpr]) retains selected Writer result.
package internal

import "gobra-direct/reporting"

type sourceInternalTriggerOwner struct{
    self *Trigger
    terms SourceDesugarResultVector[TriggerExpr]
}
func NewSourceTrigger(terms SourceDesugarResultVector[TriggerExpr],info reporting.ParserInfo)*Trigger{
    t:=NewTrigger(terms.Values(),info)
    t.sourceTriggerExprs=&sourceInternalTriggerOwner{t,terms}
    return t
}
func(t *Trigger)ScopedSourceTriggerExprsMarked()bool{return t!=nil&&t.sourceTriggerExprs!=nil}
func(t *Trigger)ScopedSourceTriggerExprs()(SourceDesugarResultVector[TriggerExpr],bool){
    var no SourceDesugarResultVector[TriggerExpr]
    if t==nil||t.sourceTriggerExprs==nil||t.sourceTriggerExprs.self!=t{return no,false}
    v:=t.sourceTriggerExprs.terms
    if !sourceMemberNodeVectorBound(v,t.Exprs){return no,false}
    return v,true
}
