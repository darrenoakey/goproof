// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Kiama 2.3.0 Positions.scala (96–153),
// Memoiser.scala IdentityKeys, Gobra ParseTreeTranslator.scala (2624–2628).
// All fifty-five admitted views share one actual weak key domain. Ownership belongs
// to the actual Vector cell, never to
// the typed view or its immutable element projection.
package frontend

import "gobra-direct/frontend/sourcebase"

func (SourceImportPresVector) SourceAstVectorPositionKey() {}
func (SourceShareableParametersVector) SourceAstVectorPositionKey() {}
func (SourceTriggerExpressionsVector) SourceAstVectorPositionKey() {}
func (SourceDomainFunctionsVector) SourceAstVectorPositionKey() {}
func (SourceDomainAxiomsVector) SourceAstVectorPositionKey() {}
func (SourceInterfaceEmbeddedVector) SourceAstVectorPositionKey() {}
func (SourceInterfaceMethodSpecsVector) SourceAstVectorPositionKey() {}
func (SourceInterfacePredSpecsVector) SourceAstVectorPositionKey() {}
func (SourcePredTypeArgsVector) SourceAstVectorPositionKey() {}
func (SourceMatchExpClausesVector) SourceAstVectorPositionKey() {}
func (SourceIfClausesVector) SourceAstVectorPositionKey() {}
func (SourceDefLikeIDsVector) SourceAstVectorPositionKey() {}
func (SourceSelectDfltVector) SourceAstVectorPositionKey() {}
func (SourceSelectShortRecvVector) SourceAstVectorPositionKey() {}
func (SourceSelectAssRecvVector) SourceAstVectorPositionKey() {}
func (SourceSelectRecvVector) SourceAstVectorPositionKey() {}
func (SourceSelectSendVector) SourceAstVectorPositionKey() {}
func (SourceSwitchDefaultBlocksVector) SourceAstVectorPositionKey() {}
func (SourceTypeSwitchCasesVector) SourceAstVectorPositionKey() {}
func (SourceExprSwitchCasesVector) SourceAstVectorPositionKey() {}
func (SourceMethodImplementationProofsVector) SourceAstVectorPositionKey() {}
func (SourceImplementationProofAliasesVector) SourceAstVectorPositionKey() {}
func (SourceConstSpecsVector) SourceAstVectorPositionKey() {}
func (SourceMatchPatternVector) SourceAstVectorPositionKey() {}
func (SourceTriggerListVector) SourceAstVectorPositionKey() {}
func (SourceBoundVariablesVector) SourceAstVectorPositionKey() {}
func (SourcePredArgsVector) SourceAstVectorPositionKey() {}
func (SourceMeasureTupleVector) SourceAstVectorPositionKey() {}
func (SourceLoopInvariantsVector) SourceAstVectorPositionKey() {}
func (SourceResultOutsVector) SourceAstVectorPositionKey() {}
func (SourceClosureSpecParamsVector) SourceAstVectorPositionKey() {}

type retainedSourceAstVectorDomain struct {
    start,finish retainedPositionTable[sourceAstVectorCell]
}
func (d *retainedSourceAstVectorDomain) key(k sourcebase.SourceAstVectorPositionKey) *sourceAstVectorCell {
    cell,ok:=retainedSourceAstVectorCell(k)
    if !ok { panic(&retainedPositionIdentityUnavailable{}) }
    return cell
}
func (d *retainedSourceAstVectorDomain) table(finish bool) *retainedPositionTable[sourceAstVectorCell] {
    if finish { return &d.finish }
    return &d.start
}
func (d *retainedSourceAstVectorDomain) Get(k sourcebase.SourceAstVectorPositionKey,finish bool) (sourcebase.Position,bool) {
    return d.table(finish).get(d.key(k))
}
func (d *retainedSourceAstVectorDomain) Put(k sourcebase.SourceAstVectorPositionKey,p sourcebase.Position,finish,onlyAbsent bool) {
    d.table(finish).put(d.key(k),p,onlyAbsent)
}
func (d *retainedSourceAstVectorDomain) Remove(k sourcebase.SourceAstVectorPositionKey,finish bool) {
    d.table(finish).remove(d.key(k))
}
func (d *retainedSourceAstVectorDomain) Reset(finish bool) { d.table(finish).reset() }
