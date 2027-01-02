// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala (948), ParseTreeTranslator.scala
// (103–106, 688–689, 825–827, 1051), GhostLessPrinter.scala
// (25, 36, 179), Kiama Comparison.scala (26–44) and
// RewriterCore.scala (676–695). This is the concrete shareable-parameter
// identifier Vector view, not a general Vector implementation.
package frontend

type SourceShareableParametersVector struct {
    cell *sourceAstVectorCell
}
type sourceShareableParametersVectorRepresentationUnavailable struct{}
func (*sourceShareableParametersVectorRepresentationUnavailable) Error() string {
    return "unresolved shareable-parameter source Vector representation"
}
func (v SourceShareableParametersVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceShareableParametersVectorRepresentationUnavailable{}) }
    return v.cell
}
func EmptySourceShareableParametersVector() SourceShareableParametersVector {
    return SourceShareableParametersVector{cell:sourceAstVector0}
}

// Both actual mapped token view.toVector and changed allIterable builder
// results are fresh when nonempty. Empty is the exact shared Vector0.
func newSourceShareableParametersVectorResult(values []*PIdnUse) SourceShareableParametersVector {
    if len(values)==0 { return EmptySourceShareableParametersVector() }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceShareableParametersVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceShareableParametersVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceShareableParametersVectorFromVisited(values []*PIdnUse) SourceShareableParametersVector {
    return newSourceShareableParametersVectorResult(values)
}
func NewSourceShareableParametersVectorFromBuilderResult(values []*PIdnUse) SourceShareableParametersVector {
    return newSourceShareableParametersVectorResult(values)
}
func (v SourceShareableParametersVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceShareableParametersVector) Values() []*PIdnUse {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]*PIdnUse,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(*PIdnUse)
        if !ok { panic(&sourceShareableParametersVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceShareableParametersVectorElements(v any) ([]*PIdnUse,bool) {
    vector,ok:=v.(SourceShareableParametersVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// The fifty-five actual admitted source views share the same Vector0, and each
// nonempty allocation retains its own source object. No legacy native
// slice or unadmitted Vector is converted to an identity by this switch.
func retainedSourceAstVectorCell(v any) (*sourceAstVectorCell,bool) {
    switch vector:=v.(type) {
    case SourceImportPresVector: return vector.sourceCell(),true
    case SourceShareableParametersVector: return vector.sourceCell(),true
    case SourceTriggerExpressionsVector: return vector.sourceCell(),true
    case SourceDomainFunctionsVector: return vector.sourceCell(),true
    case SourceDomainAxiomsVector: return vector.sourceCell(),true
    case SourceInterfaceEmbeddedVector: return vector.sourceCell(),true
    case SourceInterfaceMethodSpecsVector: return vector.sourceCell(),true
    case SourceInterfacePredSpecsVector: return vector.sourceCell(),true
    case SourcePredTypeArgsVector: return vector.sourceCell(),true
    case SourceMatchExpClausesVector: return vector.sourceCell(),true
    case SourceMatchExpDefaultsVector: return vector.sourceCell(),true
    case SourceMatchExpCasesVector: return vector.sourceCell(),true
    case SourceIfClausesVector: return vector.sourceCell(),true
    case SourceDefLikeIDsVector: return vector.sourceCell(),true
    case SourceSelectDfltVector: return vector.sourceCell(),true
    case SourceSelectShortRecvVector: return vector.sourceCell(),true
    case SourceSelectAssRecvVector: return vector.sourceCell(),true
    case SourceSelectRecvVector: return vector.sourceCell(),true
    case SourceSelectSendVector: return vector.sourceCell(),true
    case SourceSwitchDefaultBlocksVector: return vector.sourceCell(),true
    case SourceTypeSwitchCasesVector: return vector.sourceCell(),true
    case SourceExprSwitchCasesVector: return vector.sourceCell(),true
    case SourceMethodImplementationProofsVector: return vector.sourceCell(),true
    case SourceImplementationProofAliasesVector: return vector.sourceCell(),true
    case SourceConstSpecsVector: return vector.sourceCell(),true
    case SourceGhostCollectionUpdateClausesVector: return vector.sourceCell(),true
    case SourceMatchPatternVector: return vector.sourceCell(),true
    case SourceMatchStmtClausesVector: return vector.sourceCell(),true
    case SourceTriggerListVector: return vector.sourceCell(),true
    case SourceBoundVariablesVector: return vector.sourceCell(),true
    case SourcePredArgsVector: return vector.sourceCell(),true
    case SourceMeasureTupleVector: return vector.sourceCell(),true
    case SourceUnkLikeIdVector: return vector.sourceCell(),true
    case SourceIdnUnkVector: return vector.sourceCell(),true
    case SourceAssigneeVector: return vector.sourceCell(),true
    case SourceBackendAnnotationValuesVector: return vector.sourceCell(),true
    case SourceAddressabilityVector: return vector.sourceCell(),true
    case SourceAdtClausesVector: return vector.sourceCell(),true
    case SourceFieldDeclsVector: return vector.sourceCell(),true
    case SourceStructEmbeddedVector: return vector.sourceCell(),true
    case SourceAdtFieldGroupsVector: return vector.sourceCell(),true
    case SourceStructClausesVector: return vector.sourceCell(),true
    case SourcePkgInvariantsVector: return vector.sourceCell(),true
    case SourceFriendPkgDeclsVector: return vector.sourceCell(),true
    case SourceProgramImportsVector: return vector.sourceCell(),true
    case SourcePackageProgramsVector: return vector.sourceCell(),true
    case SourceProgramDeclarationsVector: return vector.sourceCell(),true
    case SourceTypeSwitchCaseLeftVector: return vector.sourceCell(),true
    case SourceFunctionSpecClausesVector: return vector.sourceCell(),true
    case SourceFunctionSpecMeasuresVector: return vector.sourceCell(),true
    case SourceFunctionSpecAnnotationsVector: return vector.sourceCell(),true
    case SourceLoopInvariantsVector: return vector.sourceCell(),true
    case SourceResultOutsVector: return vector.sourceCell(),true
    case SourceStatementVector: return vector.sourceCell(),true
    case SourceClosureSpecParamsVector: return vector.sourceCell(),true
    default: return nil,false
    }
}
func IsRetainedSourceAstVector(v any) bool {
    _,ok:=retainedSourceAstVectorCell(v)
    return ok
}
func SameRetainedSourceAstVectors(a,b any) (same,handled bool) {
    left,lok:=retainedSourceAstVectorCell(a)
    right,rok:=retainedSourceAstVectorCell(b)
    if !lok || !rok { return false,false }
    return left==right,true
}
