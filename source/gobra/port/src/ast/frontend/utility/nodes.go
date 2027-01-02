// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/frontend/utility/Nodes.scala.
//
// Scala walks productIterator, which exposes case-class constructor parameters,
// tuples, Option, and Iterable/Map contents. Go has no productIterator; this
// translation walks reflect fields of the frontend AST package instead. Known
// differences, recorded in the ledger: Go exported-field order is declaration
// order (Scala constructor order is the same for these nodes), map traversal
// follows Go's unspecified MapRange order, and only structs declared in the
// frontend package are descended, because Scala's non-case classes such as
// PackageInfo are not Products.
package utility

import (
	"reflect"

	frontend "gobra-direct/ast/frontend"
)

var pNodeType = reflect.TypeOf((*frontend.PNode)(nil)).Elem()

var frontendPkgPath = reflect.TypeOf(frontend.PPackage{}).PkgPath()

// Subnodes returns all direct sub-nodes of n.
func Subnodes(n frontend.PNode) []frontend.PNode {
	v := reflect.ValueOf(n)
	for v.Kind() == reflect.Pointer || v.Kind() == reflect.Interface {
		if v.IsNil() {
			return nil
		}
		v = v.Elem()
	}
	if v.Kind() != reflect.Struct {
		return nil
	}
	var out []frontend.PNode
	out = appendStructChildren(out, v)
	return out
}

// appendStructChildren mirrors productIterator over n: it visits the fields of n,
// not n itself.
func appendStructChildren(out []frontend.PNode, v reflect.Value) []frontend.PNode {
	t := v.Type()
	for i := 0; i < t.NumField(); i++ {
		if !t.Field(i).IsExported() {
			continue
		}
		out = extractChildren(out, v.Field(i))
	}
	return out
}

// extractChildren mirrors the Scala extractChildren partial function. Order of cases
// matches Scala: a node is returned as itself; a nil value is None and contributes
// nothing; collections and tuples are descended; anything else is irrelevant.
func extractChildren(out []frontend.PNode, v reflect.Value) []frontend.PNode {
	if !v.IsValid() {
		return out
	}
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface:
		if v.IsNil() {
			return out
		}
	}
	if v.Type()==reflect.TypeFor[frontend.SourceAstOption[*frontend.PLabelUse]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[frontend.PCompositeKey]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[*frontend.PIdnDef]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[*frontend.PClosureSpecInstance]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[frontend.PType]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[frontend.PTerminationMeasure]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[frontend.PExpression]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[*frontend.SourceBodyPair]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[frontend.PSimpleStmt]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[*frontend.PBlock]]() || v.Type()==reflect.TypeFor[frontend.SourceAstOption[frontend.PStatement]]() {
		fields,_:=frontend.SourceAstNodeOptionProduct(v.Interface())
		for _,field:=range fields { out=extractChildren(out,reflect.ValueOf(field)) }
		return out
	}
	if v.Type()==reflect.TypeFor[frontend.SourceClosureSpecParamsVector]() {
        elements,_:=frontend.SourceClosureSpecParamsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceResultOutsVector]() {
        elements,_:=frontend.SourceResultOutsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
	if v.Type()==reflect.TypeFor[frontend.SourceStatementVector]() {
        elements,_:=frontend.SourceStatementVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceLoopInvariantsVector]() {
        elements,_:=frontend.SourceLoopInvariantsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceFunctionSpecClausesVector]() {
        elements,_:=frontend.SourceFunctionSpecClausesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceFunctionSpecMeasuresVector]() {
        elements,_:=frontend.SourceFunctionSpecMeasuresVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceFunctionSpecAnnotationsVector]() {
        elements,_:=frontend.SourceFunctionSpecAnnotationsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceTypeSwitchCaseLeftVector]() {
        elements,_:=frontend.SourceTypeSwitchCaseLeftVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceAdtClausesVector]() {
        elements,_:=frontend.SourceAdtClausesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceStructEmbeddedVector]() {
        elements,_:=frontend.SourceStructEmbeddedVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceFieldDeclsVector]() {
        elements,_:=frontend.SourceFieldDeclsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceAdtFieldGroupsVector]() {
        elements,_:=frontend.SourceAdtFieldGroupsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceStructClausesVector]() {
        elements,_:=frontend.SourceStructClausesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourcePkgInvariantsVector]() {
        elements,_:=frontend.SourcePkgInvariantsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceFriendPkgDeclsVector]() {
        elements,_:=frontend.SourceFriendPkgDeclsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceProgramDeclarationsVector]() {
        elements,_:=frontend.SourceProgramDeclarationsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceProgramImportsVector]() {
        elements,_:=frontend.SourceProgramImportsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourcePackageProgramsVector]() {
        elements,_:=frontend.SourcePackageProgramsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceBackendAnnotationValuesVector]() {
        // String elements are scalar terms, never AST children.
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceAddressabilityVector]() {
        // Boolean elements are scalar terms, never AST children.
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceAssigneeVector]() {
        elements,_:=frontend.SourceAssigneeVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceUnkLikeIdVector]() {
        elements,_:=frontend.SourceUnkLikeIdVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceIdnUnkVector]() {
        elements,_:=frontend.SourceIdnUnkVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceMeasureTupleVector]() {
        elements,_:=frontend.SourceMeasureTupleVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourcePredArgsVector]() {
        elements,_:=frontend.SourcePredArgsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceBoundVariablesVector]() {
        elements,_:=frontend.SourceBoundVariablesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceMatchStmtClausesVector]() {
        elements,_:=frontend.SourceMatchStmtClausesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceDomainFunctionsVector]() {
        elements,_:=frontend.SourceDomainFunctionsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceDomainAxiomsVector]() {
        elements,_:=frontend.SourceDomainAxiomsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceInterfaceEmbeddedVector]() {
        elements,_:=frontend.SourceInterfaceEmbeddedVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceInterfaceMethodSpecsVector]() {
        elements,_:=frontend.SourceInterfaceMethodSpecsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceInterfacePredSpecsVector]() {
        elements,_:=frontend.SourceInterfacePredSpecsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourcePredTypeArgsVector]() {
        elements,_:=frontend.SourcePredTypeArgsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceMatchExpClausesVector]() {
        elements,_:=frontend.SourceMatchExpClausesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceMatchExpDefaultsVector]() {
        elements,_:=frontend.SourceMatchExpDefaultsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceMatchExpCasesVector]() {
        elements,_:=frontend.SourceMatchExpCasesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceIfClausesVector]() {
        elements,_:=frontend.SourceIfClausesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceDefLikeIDsVector]() {
        elements,_:=frontend.SourceDefLikeIDsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceSelectDfltVector]() {
        elements,_:=frontend.SourceSelectDfltVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceSelectShortRecvVector]() {
        elements,_:=frontend.SourceSelectShortRecvVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceSelectAssRecvVector]() {
        elements,_:=frontend.SourceSelectAssRecvVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceSelectRecvVector]() {
        elements,_:=frontend.SourceSelectRecvVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceSelectSendVector]() {
        elements,_:=frontend.SourceSelectSendVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceSwitchDefaultBlocksVector]() {
        elements,_:=frontend.SourceSwitchDefaultBlocksVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceTypeSwitchCasesVector]() {
        elements,_:=frontend.SourceTypeSwitchCasesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceExprSwitchCasesVector]() {
        elements,_:=frontend.SourceExprSwitchCasesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceMethodImplementationProofsVector]() {
        elements,_:=frontend.SourceMethodImplementationProofsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceImplementationProofAliasesVector]() {
        elements,_:=frontend.SourceImplementationProofAliasesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceConstSpecsVector]() {
        elements,_:=frontend.SourceConstSpecsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceGhostCollectionUpdateClausesVector]() {
        elements,_:=frontend.SourceGhostCollectionUpdateClausesVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceMatchPatternVector]() {
        elements,_:=frontend.SourceMatchPatternVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceTriggerListVector]() {
        elements,_:=frontend.SourceTriggerListVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceTriggerExpressionsVector]() {
        elements,_:=frontend.SourceTriggerExpressionsVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceShareableParametersVector]() {
        elements,_:=frontend.SourceShareableParametersVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[frontend.SourceImportPresVector]() {
        elements,_:=frontend.SourceImportPresVectorElements(v.Interface())
        for _,element:=range elements { out=extractChildren(out,reflect.ValueOf(element)) }
        return out
    }
    if v.Type()==reflect.TypeFor[*frontend.SourceBodyPair]() {
        fields,_:=frontend.SourceBodyPairProduct(v.Interface())
        for _,field:=range fields { out=extractChildren(out,reflect.ValueOf(field)) }
        return out
    }
    if v.Type().Implements(pNodeType) {
		if node, ok := v.Interface().(frontend.PNode); ok {
			return append(out, node)
		}
	}
	switch v.Kind() {
	case reflect.Pointer, reflect.Interface:
		return extractChildren(out, v.Elem())
	case reflect.Slice, reflect.Array:
		for i := 0; i < v.Len(); i++ {
			out = extractChildren(out, v.Index(i))
		}
		return out
	case reflect.Map:
		iter := v.MapRange()
		for iter.Next() {
			out = extractChildren(out, iter.Key())
			out = extractChildren(out, iter.Value())
		}
		return out
	case reflect.Struct:
		if v.Type().PkgPath() != frontendPkgPath {
			return out
		}
		return appendStructChildren(out, v)
	}
	return out
}
