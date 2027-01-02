// Source-only scoped Scala case-class comparison; pinned Gobra
// baa53cceb32035d0edf36bad9f132a92a16d8d06 Ast.scala:436.
// Ordinary pretty-printer comparison remains untouched.
package frontend

import (
    "math/big"
    "reflect"

    "gobra-direct/util"
)

// ScopedAstCaseClassEqual projects Scala case-class constructor fields.
// It excludes private node markers and attribution monitor state. A decimal
// source value without admitted provenance is unresolved, not unequal.
func ScopedAstCaseClassEqual(a,b PNode) bool {
    // Closed source products must not descend into the old general
    // reflection projection. That remaining root family is a separate
    // source migration prerequisite.
    if equal,known,handled:=newScopedExactAstComparison().compare(a,b);handled {
        if !known{util.Violation("scoped AST contextual product equality unavailable")}
        return equal
    }
    equal,known:=scopedAstCaseClassEqualKnown(reflect.ValueOf(a),reflect.ValueOf(b))
    if !known {
        // No semantic false result may escape this bool-only boundary.
        // The existing failed-operation/Future path carries this failure.
        util.Violation("scoped AST decimal literal equality lacks supported source provenance")
    }
    return equal
}

// Retain the existing scoped projection's non-decimal field traversal and
// short-circuit order. Intercept the actual PFloatLit product before its
// mutable binary projection can be compared. This does not establish full
// source parity for other AST product domains.
func scopedAstCaseClassEqualKnown(a,b reflect.Value) (equal,known bool) {
    if !a.IsValid() || !b.IsValid() {
        return a.IsValid()==b.IsValid(),true
    }
    if a.Type()!=b.Type() {
        return false,true
    }
    switch a.Kind() {
    case reflect.Pointer,reflect.Interface:
        if a.IsNil() || b.IsNil() {
            return a.IsNil()==b.IsNil(),true
        }
        left,leftPair:=a.Interface().(*SourceBodyPair)
        right,rightPair:=b.Interface().(*SourceBodyPair)
        if leftPair || rightPair {
            if !leftPair || !rightPair { return false,true }
            if left==right { return true,true }
            if left==nil || right==nil { return false,true }
            equal,known:=scopedAstCaseClassEqualKnown(reflect.ValueOf(left.First()),reflect.ValueOf(right.First()))
            if !known || !equal { return equal,known }
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left.Second()),reflect.ValueOf(right.Second()))
        }
        // Interface fields may contain different Scala constructor classes;
        // check both dynamic values before applying the source float leaf rule.
        af,aFloat:=a.Interface().(*PFloatLit)
        bf,bFloat:=b.Interface().(*PFloatLit)
        if aFloat || bFloat {
            if !aFloat || !bFloat { return false,true }
            // A Scala case-class object equals itself before any value
            // comparison. This establishes only reference reflexivity,
            // not an equality law between distinct unsupported literals.
            if af==bf { return true,true }
            if af==nil || bf==nil { return false,true }
            return EqualParsedSourceFloatLiterals(af,bf)
        }
        switch x:=a.Interface().(type) {
        case *big.Int:
            return x.Cmp(b.Interface().(*big.Int))==0,true
        case *big.Float:
            // A bare binary float does not establish Scala BigDecimal
            // constructor provenance; never infer its source equality.
            return false,false
        }
        return scopedAstCaseClassEqualKnown(a.Elem(),b.Elem())
    case reflect.Struct:
        if a.Type()==reflect.TypeFor[SourceClosureSpecParamsVector]() {
            left,_:=SourceClosureSpecParamsVectorElements(a.Interface())
            right,_:=SourceClosureSpecParamsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceResultOutsVector]() {
            left,_:=SourceResultOutsVectorElements(a.Interface())
            right,_:=SourceResultOutsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceStatementVector]() {
            left,_:=SourceStatementVectorElements(a.Interface())
            right,_:=SourceStatementVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceLoopInvariantsVector]() {
            left,_:=SourceLoopInvariantsVectorElements(a.Interface())
            right,_:=SourceLoopInvariantsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFunctionSpecClausesVector]() {
            left,_:=SourceFunctionSpecClausesVectorElements(a.Interface())
            right,_:=SourceFunctionSpecClausesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFunctionSpecMeasuresVector]() {
            left,_:=SourceFunctionSpecMeasuresVectorElements(a.Interface())
            right,_:=SourceFunctionSpecMeasuresVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFunctionSpecAnnotationsVector]() {
            left,_:=SourceFunctionSpecAnnotationsVectorElements(a.Interface())
            right,_:=SourceFunctionSpecAnnotationsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceTypeSwitchCaseLeftVector]() {
            left,_:=SourceTypeSwitchCaseLeftVectorElements(a.Interface())
            right,_:=SourceTypeSwitchCaseLeftVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAdtClausesVector]() {
            left,_:=SourceAdtClausesVectorElements(a.Interface())
            right,_:=SourceAdtClausesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceStructEmbeddedVector]() {
            left,_:=SourceStructEmbeddedVectorElements(a.Interface())
            right,_:=SourceStructEmbeddedVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFieldDeclsVector]() {
            left,_:=SourceFieldDeclsVectorElements(a.Interface())
            right,_:=SourceFieldDeclsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAdtFieldGroupsVector]() {
            left,_:=SourceAdtFieldGroupsVectorElements(a.Interface())
            right,_:=SourceAdtFieldGroupsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceBackendAnnotationValuesVector]() {
            left,_:=SourceBackendAnnotationValuesVectorElements(a.Interface())
            right,_:=SourceBackendAnnotationValuesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAddressabilityVector]() {
            left,_:=SourceAddressabilityVectorElements(a.Interface())
            right,_:=SourceAddressabilityVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceStructClausesVector]() {
            left,_:=SourceStructClausesVectorElements(a.Interface())
            right,_:=SourceStructClausesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAssigneeVector]() {
            left,_:=SourceAssigneeVectorElements(a.Interface())
            right,_:=SourceAssigneeVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourcePkgInvariantsVector]() {
            left,_:=SourcePkgInvariantsVectorElements(a.Interface())
            right,_:=SourcePkgInvariantsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceFriendPkgDeclsVector]() {
            left,_:=SourceFriendPkgDeclsVectorElements(a.Interface())
            right,_:=SourceFriendPkgDeclsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceProgramDeclarationsVector]() {
            left,_:=SourceProgramDeclarationsVectorElements(a.Interface())
            right,_:=SourceProgramDeclarationsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceProgramImportsVector]() {
            left,_:=SourceProgramImportsVectorElements(a.Interface())
            right,_:=SourceProgramImportsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourcePackageProgramsVector]() {
            left,_:=SourcePackageProgramsVectorElements(a.Interface())
            right,_:=SourcePackageProgramsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceUnkLikeIdVector]() {
            left,_:=SourceUnkLikeIdVectorElements(a.Interface())
            right,_:=SourceUnkLikeIdVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceIdnUnkVector]() {
            left,_:=SourceIdnUnkVectorElements(a.Interface())
            right,_:=SourceIdnUnkVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMeasureTupleVector]() {
            left,_:=SourceMeasureTupleVectorElements(a.Interface())
            right,_:=SourceMeasureTupleVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourcePredArgsVector]() {
            left,_:=SourcePredArgsVectorElements(a.Interface())
            right,_:=SourcePredArgsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceBoundVariablesVector]() {
            left,_:=SourceBoundVariablesVectorElements(a.Interface())
            right,_:=SourceBoundVariablesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchStmtClausesVector]() {
            left,_:=SourceMatchStmtClausesVectorElements(a.Interface())
            right,_:=SourceMatchStmtClausesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceDomainFunctionsVector]() {
            left,_:=SourceDomainFunctionsVectorElements(a.Interface())
            right,_:=SourceDomainFunctionsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceDomainAxiomsVector]() {
            left,_:=SourceDomainAxiomsVectorElements(a.Interface())
            right,_:=SourceDomainAxiomsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceInterfaceEmbeddedVector]() {
            left,_:=SourceInterfaceEmbeddedVectorElements(a.Interface())
            right,_:=SourceInterfaceEmbeddedVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceInterfaceMethodSpecsVector]() {
            left,_:=SourceInterfaceMethodSpecsVectorElements(a.Interface())
            right,_:=SourceInterfaceMethodSpecsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceInterfacePredSpecsVector]() {
            left,_:=SourceInterfacePredSpecsVectorElements(a.Interface())
            right,_:=SourceInterfacePredSpecsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourcePredTypeArgsVector]() {
            left,_:=SourcePredTypeArgsVectorElements(a.Interface())
            right,_:=SourcePredTypeArgsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchExpClausesVector]() {
            left,_:=SourceMatchExpClausesVectorElements(a.Interface())
            right,_:=SourceMatchExpClausesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchExpDefaultsVector]() {
            left,_:=SourceMatchExpDefaultsVectorElements(a.Interface())
            right,_:=SourceMatchExpDefaultsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchExpCasesVector]() {
            left,_:=SourceMatchExpCasesVectorElements(a.Interface())
            right,_:=SourceMatchExpCasesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceIfClausesVector]() {
            left,_:=SourceIfClausesVectorElements(a.Interface())
            right,_:=SourceIfClausesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceDefLikeIDsVector]() {
            left,_:=SourceDefLikeIDsVectorElements(a.Interface())
            right,_:=SourceDefLikeIDsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectDfltVector]() {
            left,_:=SourceSelectDfltVectorElements(a.Interface())
            right,_:=SourceSelectDfltVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectShortRecvVector]() {
            left,_:=SourceSelectShortRecvVectorElements(a.Interface())
            right,_:=SourceSelectShortRecvVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectAssRecvVector]() {
            left,_:=SourceSelectAssRecvVectorElements(a.Interface())
            right,_:=SourceSelectAssRecvVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectRecvVector]() {
            left,_:=SourceSelectRecvVectorElements(a.Interface())
            right,_:=SourceSelectRecvVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSelectSendVector]() {
            left,_:=SourceSelectSendVectorElements(a.Interface())
            right,_:=SourceSelectSendVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceSwitchDefaultBlocksVector]() {
            left,_:=SourceSwitchDefaultBlocksVectorElements(a.Interface())
            right,_:=SourceSwitchDefaultBlocksVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceTypeSwitchCasesVector]() {
            left,_:=SourceTypeSwitchCasesVectorElements(a.Interface())
            right,_:=SourceTypeSwitchCasesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceExprSwitchCasesVector]() {
            left,_:=SourceExprSwitchCasesVectorElements(a.Interface())
            right,_:=SourceExprSwitchCasesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMethodImplementationProofsVector]() {
            left,_:=SourceMethodImplementationProofsVectorElements(a.Interface())
            right,_:=SourceMethodImplementationProofsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceImplementationProofAliasesVector]() {
            left,_:=SourceImplementationProofAliasesVectorElements(a.Interface())
            right,_:=SourceImplementationProofAliasesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceConstSpecsVector]() {
            left,_:=SourceConstSpecsVectorElements(a.Interface())
            right,_:=SourceConstSpecsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceGhostCollectionUpdateClausesVector]() {
            left,_:=SourceGhostCollectionUpdateClausesVectorElements(a.Interface())
            right,_:=SourceGhostCollectionUpdateClausesVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceMatchPatternVector]() {
            left,_:=SourceMatchPatternVectorElements(a.Interface())
            right,_:=SourceMatchPatternVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceTriggerListVector]() {
            left,_:=SourceTriggerListVectorElements(a.Interface())
            right,_:=SourceTriggerListVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceTriggerExpressionsVector]() {
            left,_:=SourceTriggerExpressionsVectorElements(a.Interface())
            right,_:=SourceTriggerExpressionsVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceShareableParametersVector]() {
            left,_:=SourceShareableParametersVectorElements(a.Interface())
            right,_:=SourceShareableParametersVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceImportPresVector]() {
            left,_:=SourceImportPresVectorElements(a.Interface())
            right,_:=SourceImportPresVectorElements(b.Interface())
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left),reflect.ValueOf(right))
        }
        if a.Type()==reflect.TypeFor[SourceAstOption[*PLabelUse]]() || a.Type()==reflect.TypeFor[SourceAstOption[PCompositeKey]]() || a.Type()==reflect.TypeFor[SourceAstOption[*PIdnDef]]() || a.Type()==reflect.TypeFor[SourceAstOption[*PClosureSpecInstance]]() || a.Type()==reflect.TypeFor[SourceAstOption[PType]]() || a.Type()==reflect.TypeFor[SourceAstOption[PTerminationMeasure]]() || a.Type()==reflect.TypeFor[SourceAstOption[PExpression]]() || a.Type()==reflect.TypeFor[SourceAstOption[*SourceBodyPair]]() || a.Type()==reflect.TypeFor[SourceAstOption[PSimpleStmt]]() || a.Type()==reflect.TypeFor[SourceAstOption[*PBlock]]() || a.Type()==reflect.TypeFor[SourceAstOption[PStatement]]() {
            left,_:=SourceAstNodeOptionProduct(a.Interface())
            right,_:=SourceAstNodeOptionProduct(b.Interface())
            if len(left)!=len(right){return false,true}
            if len(left)==0{return true,true}
            return scopedAstCaseClassEqualKnown(reflect.ValueOf(left[0]),reflect.ValueOf(right[0]))
        }
        if a.Type().PkgPath()=="gobra-direct/ast/frontend" {
            if defined:=a.FieldByName("Defined"); defined.IsValid() {
                // AstOption represents Scala None or Some(value).
                // Compare the constructors first; a stale absent Value
                // is not a source constructor field.
                if defined.Bool()!=b.FieldByName("Defined").Bool() { return false,true }
                if !defined.Bool() { return true,true }
                return scopedAstCaseClassEqualKnown(a.FieldByName("Value"),b.FieldByName("Value"))
            }
            for i:=0;i<a.NumField();i++ {
                if a.Type().Field(i).IsExported() {
                    equal,known:=scopedAstCaseClassEqualKnown(a.Field(i),b.Field(i))
                    if !known || !equal { return equal,known }
                }
            }
            return true,true
        }
    case reflect.Slice,reflect.Array:
        if a.Len()!=b.Len() { return false,true }
        for i:=0;i<a.Len();i++ {
            equal,known:=scopedAstCaseClassEqualKnown(a.Index(i),b.Index(i))
            if !known || !equal { return equal,known }
        }
        return true,true
    }
    return reflect.DeepEqual(a.Interface(),b.Interface()),true
}
