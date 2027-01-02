/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2008-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 rewriting/PositionedRewriter.scala (rewriting),
// rewriting/CallbackRewriter.scala (dispatch, dup), rewriting/Cloner.scala (deepclone),
// rewriting/Rewriter.scala (rewrite, topdown, alltd, everywherebu, attempt),
// rewriting/RewriterCore.scala (Duplicator, copy, all, allRewritable, allProduct,
// allIterable), relation/TreeRelation.scala (isLeaf) and util/Comparison.scala (same).
//
// Only the strategies Gobra's Parser.scala and ParseTreeTranslator.scala use are here:
// deepclone, rewrite(topdown(attempt(s))) and rewrite(alltd(s)). None of these can fail,
// so the traversals return a term rather than Kiama's Option.
//
// This lives beside Parser.scala's PRewriter because it duplicates frontend AST nodes,
// and sourcebase cannot import the AST package. Scala terms map to Go terms as follows:
//   - a case class PNode is a non-nil pointer to its struct, and its productIterator is
//     the struct's exported fields, which are declared in constructor order;
//   - Option, Either and Tuple2 are the AstOption, AstEither and AstPair values. They
//     have no identity in Go, so `same` compares their contents;
//   - Vector is a slice;
//   - anything else (strings, numbers, GoString, NumBase, PositionManager, PackageInfo)
//     is not a Product in Scala either and has no children.
package frontend

import (
	"fmt"
	"reflect"
	"strings"

	parserast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
)

// rewritableTerm mirrors Kiama's trait Rewritable, which takes priority over Product in
// `all`. PImplicitQualifiedImport uses it to hide its preconditions from traversals.
type rewritableTerm interface {
	Arity() int
	Deconstruct() []any
	Reconstruct(components []any) any
}

var frontendASTPackage = reflect.TypeOf(parserast.PPackage{}).PkgPath()

// positionedDeepClone mirrors Cloner.deepclone: everywherebu(rule { case n if isLeaf(n) =>
// copy(n) }). Copying the leaves makes every ancestor change, so `all` duplicates those.
// As in Kiama, the preconditions of a PImplicitQualifiedImport are shared, not cloned.
func positionedDeepClone(positions *sourcebase.Positions, term any) any {
	if isNullTerm(term) {
		panic("deepclone: null term") // isLeaf(null) throws a NullPointerException.
	}
	cloned := allTerms(positions, term, func(child any) any { return positionedDeepClone(positions, child) })
	node, ok := cloned.(parserast.PNode)
	// Cloner.deepclone applies its leaf-copy rule after bottom-up rewriting, even
	// when allProduct already duplicated this leaf while rewriting nested children.
	if !ok || !isLeafNode(node) {
		return cloned
	}
	return duplicateNode(positions, node, productChildren(reflect.ValueOf(node).Elem()))
}

// positionedRewriteTopDown mirrors rewrite(topdown(attempt(s)))(term), where
// topdown(s) = s <* all(topdown(s)). A failing s selects id without dispatching
// a rewriting callback; a successful s dispatches even when it returns the same term.
// Children of the term returned by attempt are visited.
func positionedRewriteTopDown(positions *sourcebase.Positions, term any, attempt func(any) (any, bool)) any {
	rewritten := term
	if result, ok := attempt(term); ok {
		rewritten = notifyRewriting(positions, term, result)
	}
	return allTerms(positions, rewritten, func(child any) any {
		return positionedRewriteTopDown(positions, child, attempt)
	})
}

// positionedRewriteAllTopDown mirrors rewrite(alltd(s))(term), where
// alltd(s) = s <+ all(alltd(s)): traversal stops at every term on which s succeeds.
func positionedRewriteAllTopDown(positions *sourcebase.Positions, term any, strategy func(any) (any, bool)) any {
	if rewritten, ok := strategy(term); ok {
		return notifyRewriting(positions, term, rewritten)
	}
	return allTerms(positions, term, func(child any) any {
		return positionedRewriteAllTopDown(positions, child, strategy)
	})
}

// notifyRewriting mirrors PositionedRewriter.rewriting as called by dispatch. Positions
// are keyed by identity: nodes, admitted retained Option objects, and the
// concrete body Tuple2 participate; value-only strings/slices are not admitted position keys.
func notifyRewriting(positions *sourcebase.Positions, oldTerm, newTerm any) any {
	if isNullTerm(oldTerm) || isNullTerm(newTerm) {
		return newTerm
	}
	// The admitted retained Option views participate in the source
	// Any position callback using the actual shared Positions owner.
	if parserast.IsRetainedSourceAstNodeOption(oldTerm) && parserast.IsRetainedSourceAstNodeOption(newTerm) {
		return sourcebase.DupPos(positions,oldTerm,newTerm)
	}
	if parserast.IsRetainedSourceAstVector(oldTerm) && parserast.IsRetainedSourceAstVector(newTerm) {
        return sourcebase.DupPos(positions,oldTerm,newTerm)
    }
    if _,ok:=oldTerm.(*parserast.SourceBodyPair);ok {
		if _,ok:=newTerm.(*parserast.SourceBodyPair);ok { return sourcebase.DupPos(positions,oldTerm,newTerm) }
	}
	oldNode, oldOK := oldTerm.(parserast.PNode)
	newNode, newOK := newTerm.(parserast.PNode)
	if oldOK && newOK {
		sourcebase.DupPos(positions, oldNode, newNode)
	}
	return newTerm
}

// allTerms mirrors RewriterCore.all for a strategy that always succeeds. The term itself
// is returned if s returns the same term for each child.
func allTerms(positions *sourcebase.Positions, term any, s func(any) any) any {
	if isNullTerm(term) {
		return term
	}
	switch o:=term.(type) {
	case parserast.SourceImportPresVector: return allRetainedSourceImportPresVector(o,s)
	case parserast.SourceShareableParametersVector: return allRetainedSourceShareableParametersVector(o,s)
	case parserast.SourceTriggerExpressionsVector: return allRetainedSourceTriggerExpressionsVector(o,s)
	case parserast.SourceDomainFunctionsVector: return allRetainedSourceDomainFunctionsVector(o,s)
	case parserast.SourceDomainAxiomsVector: return allRetainedSourceDomainAxiomsVector(o,s)
	case parserast.SourceInterfaceEmbeddedVector: return allRetainedSourceInterfaceEmbeddedVector(o,s)
	case parserast.SourceInterfaceMethodSpecsVector: return allRetainedSourceInterfaceMethodSpecsVector(o,s)
	case parserast.SourceInterfacePredSpecsVector: return allRetainedSourceInterfacePredSpecsVector(o,s)
	case parserast.SourcePredTypeArgsVector: return allRetainedSourcePredTypeArgsVector(o,s)
	case parserast.SourceMatchExpClausesVector: return allRetainedSourceMatchExpClausesVector(o,s)
	case parserast.SourceMatchExpDefaultsVector: return allRetainedSourceMatchExpDefaultsVector(o,s)
	case parserast.SourceMatchExpCasesVector: return allRetainedSourceMatchExpCasesVector(o,s)
	case parserast.SourceIfClausesVector: return allRetainedSourceIfClausesVector(o,s)
	case parserast.SourceDefLikeIDsVector: return allRetainedSourceDefLikeIDsVector(o,s)
	case parserast.SourceSelectDfltVector: return allRetainedSourceSelectDfltVector(o,s)
	case parserast.SourceSelectShortRecvVector: return allRetainedSourceSelectShortRecvVector(o,s)
	case parserast.SourceSelectAssRecvVector: return allRetainedSourceSelectAssRecvVector(o,s)
	case parserast.SourceSelectRecvVector: return allRetainedSourceSelectRecvVector(o,s)
	case parserast.SourceSelectSendVector: return allRetainedSourceSelectSendVector(o,s)
	case parserast.SourceSwitchDefaultBlocksVector: return allRetainedSourceSwitchDefaultBlocksVector(o,s)
	case parserast.SourceTypeSwitchCasesVector: return allRetainedSourceTypeSwitchCasesVector(o,s)
	case parserast.SourceExprSwitchCasesVector: return allRetainedSourceExprSwitchCasesVector(o,s)
	case parserast.SourceMethodImplementationProofsVector: return allRetainedSourceMethodImplementationProofsVector(o,s)
	case parserast.SourceImplementationProofAliasesVector: return allRetainedSourceImplementationProofAliasesVector(o,s)
	case parserast.SourceConstSpecsVector: return allRetainedSourceConstSpecsVector(o,s)
	case parserast.SourceGhostCollectionUpdateClausesVector: return allRetainedSourceGhostCollectionUpdateClausesVector(o,s)
	case parserast.SourceMatchPatternVector: return allRetainedSourceMatchPatternVector(o,s)
	case parserast.SourceMatchStmtClausesVector: return allRetainedSourceMatchStmtClausesVector(o,s)
	case parserast.SourceTriggerListVector: return allRetainedSourceTriggerListVector(o,s)
	case parserast.SourceBoundVariablesVector: return allRetainedSourceBoundVariablesVector(o,s)
	case parserast.SourcePredArgsVector: return allRetainedSourcePredArgsVector(o,s)
	case parserast.SourceMeasureTupleVector: return allRetainedSourceMeasureTupleVector(o,s)
	case parserast.SourceUnkLikeIdVector: return allRetainedUnknownIdsVector(o,o.Values(),s,parserast.NewSourceUnkLikeIdVectorFromBuilderResult)
	case parserast.SourceIdnUnkVector: return allRetainedUnknownIdsVector(o,o.Values(),s,parserast.NewSourceIdnUnkVectorFromBuilderResult)
	case parserast.SourceAssigneeVector: return allRetainedSourceAssigneeVector(o,s)
	case parserast.SourceBackendAnnotationValuesVector: return allRetainedSourceBackendAnnotationValuesVector(o,s)
	case parserast.SourceAddressabilityVector: return allRetainedSourceAddressabilityVector(o,s)
	case parserast.SourceAdtClausesVector: return allRetainedSourceAdtClausesVector(o,s)
	case parserast.SourceFieldDeclsVector: return allRetainedSourceFieldDeclsVector(o,s)
	case parserast.SourceStructEmbeddedVector: return allRetainedSourceStructEmbeddedVector(o,s)
	case parserast.SourceAdtFieldGroupsVector: return allRetainedSourceAdtFieldGroupsVector(o,s)
	case parserast.SourceStructClausesVector: return allRetainedSourceStructClausesVector(o,s)
	case parserast.SourcePkgInvariantsVector: return allRetainedSourcePkgInvariantsVector(o,s)
	case parserast.SourceFriendPkgDeclsVector: return allRetainedSourceFriendPkgDeclsVector(o,s)
	case parserast.SourceProgramImportsVector: return allRetainedSourceProgramImportsVector(o,s)
	case parserast.SourcePackageProgramsVector: return allRetainedSourcePackageProgramsVector(o,s)
	case parserast.SourceProgramDeclarationsVector: return allRetainedSourceProgramDeclarationsVector(o,s)
	case parserast.SourceTypeSwitchCaseLeftVector: return allRetainedSourceTypeSwitchCaseLeftVector(o,s)
	case parserast.SourceFunctionSpecClausesVector: return allRetainedFunctionSpecVector(o,o.Values(),s,parserast.NewSourceFunctionSpecClausesVectorFromBuilderResult)
	case parserast.SourceFunctionSpecMeasuresVector: return allRetainedFunctionSpecVector(o,o.Values(),s,parserast.NewSourceFunctionSpecMeasuresVectorFromBuilderResult)
	case parserast.SourceFunctionSpecAnnotationsVector: return allRetainedFunctionSpecVector(o,o.Values(),s,parserast.NewSourceFunctionSpecAnnotationsVectorFromBuilderResult)
	case parserast.SourceLoopInvariantsVector: return allRetainedSourceLoopInvariantsVector(o,s)
	case parserast.SourceResultOutsVector: return allRetainedSourceResultOutsVector(o,s)
	case parserast.SourceStatementVector: return allRetainedSourceStatementVector(o,s)
	case parserast.SourceClosureSpecParamsVector: return allRetainedSourceClosureSpecParamsVector(o,s)
	case *parserast.SourceBodyPair: return allRetainedSourceBodyPair(positions,o,s)
	case parserast.SourceAstOption[*parserast.SourceBodyPair]: return allRetainedBodyOption(positions,o,s)
	case parserast.SourceAstOption[*parserast.PLabelUse]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[parserast.PCompositeKey]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[*parserast.PIdnDef]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[*parserast.PClosureSpecInstance]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[parserast.PType]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[parserast.PTerminationMeasure]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[parserast.PExpression]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[parserast.PSimpleStmt]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[*parserast.PBlock]: return allRetainedAstNodeOption(positions,o,s)
	case parserast.SourceAstOption[parserast.PStatement]: return allRetainedAstNodeOption(positions,o,s)
	}
	if r, ok := term.(rewritableTerm); ok {
		return allRewritable(r, s)
	}
	if node, ok := term.(parserast.PNode); ok {
		children, changed := mapTerms(productChildren(reflect.ValueOf(node).Elem()), s)
		if !changed {
			return term
		}
		return duplicateNode(positions, node, children)
	}
	v := reflect.ValueOf(term)
	switch {
	case isASTTuple(v.Type()):
		return allTuple(term, s)
	case v.Kind() == reflect.Slice:
		return allIterable(term, s)
	case v.Kind() == reflect.Map || v.Kind() == reflect.Array:
		// No frontend AST node has such a field. Do not silently skip its children.
		panic(fmt.Sprintf("all: unsupported term type %T", term))
	default:
		return term
	}
}

// Source allIterable for the admitted import-precondition Vector. An
// unchanged or empty collection returns the original value. A changed
// builder result is fresh and does not receive a dup/position callback.
func allRetainedSourceImportPresVector(v parserast.SourceImportPresVector,s func(any)any) any {
    values,_:=parserast.SourceImportPresVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PExpression,len(updated))
    for i,value:=range updated {
        expr,ok:=value.(parserast.PExpression)
        if !ok { panic(fmt.Sprintf("unsupported source import-precondition Vector child %T",value)) }
        result[i]=expr
    }
    return parserast.NewSourceImportPresVectorFromBuilderResult(result)
}

// Source allIterable for actual shareable identifiers; preserve an
// unchanged Vector and the canonical empty object. A changed builder
// result is fresh, without a dup/position callback.
func allRetainedSourceShareableParametersVector(v parserast.SourceShareableParametersVector,s func(any)any) any {
    values,_:=parserast.SourceShareableParametersVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PIdnUse,len(updated))
    for i,value:=range updated {
        id,ok:=value.(*parserast.PIdnUse)
        if !ok { panic(fmt.Sprintf("unsupported source shareable-parameter Vector child %T",value)) }
        result[i]=id
    }
    return parserast.NewSourceShareableParametersVectorFromBuilderResult(result)
}

// Source allIterable for actual trigger expressions. An unchanged or
// empty vector is returned as-is. Changed builder result is a fresh
// Vector and receives no dup/position callback.
func allRetainedSourceTriggerExpressionsVector(v parserast.SourceTriggerExpressionsVector,s func(any)any) any {
    values,_:=parserast.SourceTriggerExpressionsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PExpression,len(updated))
    for i,value:=range updated {
        expr,ok:=value.(parserast.PExpression)
        if !ok { panic(fmt.Sprintf("unsupported source trigger-expression Vector child %T",value)) }
        result[i]=expr
    }
    return parserast.NewSourceTriggerExpressionsVectorFromBuilderResult(result)
}

// Source allIterable for domain functions; unchanged and empty retain the
// original Vector, changed results are fresh and unpositioned.
func allRetainedSourceDomainFunctionsVector(v parserast.SourceDomainFunctionsVector,s func(any)any) any {
    values,_:=parserast.SourceDomainFunctionsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PDomainFunction,len(updated))
    for i,value:=range updated {
        item,ok:=value.(*parserast.PDomainFunction)
        if !ok { panic(fmt.Sprintf("unsupported source domain functions Vector child %T",value)) }
        result[i]=item
    }
    return parserast.NewSourceDomainFunctionsVectorFromBuilderResult(result)
}

// Source allIterable for domain axioms; unchanged and empty retain the
// original Vector, changed results are fresh and unpositioned.
func allRetainedSourceDomainAxiomsVector(v parserast.SourceDomainAxiomsVector,s func(any)any) any {
    values,_:=parserast.SourceDomainAxiomsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PDomainAxiom,len(updated))
    for i,value:=range updated {
        item,ok:=value.(*parserast.PDomainAxiom)
        if !ok { panic(fmt.Sprintf("unsupported source domain axioms Vector child %T",value)) }
        result[i]=item
    }
    return parserast.NewSourceDomainAxiomsVectorFromBuilderResult(result)
}

// Source allIterable for interface embedded names; unchanged and empty retain their
// original Vector, changed results are fresh and unpositioned.
func allRetainedSourceInterfaceEmbeddedVector(v parserast.SourceInterfaceEmbeddedVector,s func(any)any) any {
    values,_:=parserast.SourceInterfaceEmbeddedVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PInterfaceName,len(updated))
    for i,value:=range updated {
        item,ok:=value.(*parserast.PInterfaceName)
        if !ok { panic(fmt.Sprintf("unsupported source interface embedded names Vector child %T",value)) }
        result[i]=item
    }
    return parserast.NewSourceInterfaceEmbeddedVectorFromBuilderResult(result)
}

// Source allIterable for interface method specifications; unchanged and empty retain their
// original Vector, changed results are fresh and unpositioned.
func allRetainedSourceInterfaceMethodSpecsVector(v parserast.SourceInterfaceMethodSpecsVector,s func(any)any) any {
    values,_:=parserast.SourceInterfaceMethodSpecsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PMethodSig,len(updated))
    for i,value:=range updated {
        item,ok:=value.(*parserast.PMethodSig)
        if !ok { panic(fmt.Sprintf("unsupported source interface method specifications Vector child %T",value)) }
        result[i]=item
    }
    return parserast.NewSourceInterfaceMethodSpecsVectorFromBuilderResult(result)
}

// Source allIterable for interface predicate specifications; unchanged and empty retain their
// original Vector, changed results are fresh and unpositioned.
func allRetainedSourceInterfacePredSpecsVector(v parserast.SourceInterfacePredSpecsVector,s func(any)any) any {
    values,_:=parserast.SourceInterfacePredSpecsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PMPredicateSig,len(updated))
    for i,value:=range updated {
        item,ok:=value.(*parserast.PMPredicateSig)
        if !ok { panic(fmt.Sprintf("unsupported source interface predicate specifications Vector child %T",value)) }
        result[i]=item
    }
    return parserast.NewSourceInterfacePredSpecsVectorFromBuilderResult(result)
}

// Source allIterable for predicate-type arguments. Unchanged and empty
// Vectors retain the same cell; changed builder results are unpositioned.
func allRetainedSourcePredTypeArgsVector(v parserast.SourcePredTypeArgsVector,s func(any)any) any {
    values,_:=parserast.SourcePredTypeArgsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PType,len(updated))
    for i,value:=range updated {
        typ,ok:=value.(parserast.PType)
        if !ok { panic(fmt.Sprintf("unsupported source predicate-type argument Vector child %T",value)) }
        result[i]=typ
    }
    return parserast.NewSourcePredTypeArgsVectorFromBuilderResult(result)
}

// Source allIterable for match-expression clauses. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourceMatchExpClausesVector(v parserast.SourceMatchExpClausesVector,s func(any)any) any {
    values,_:=parserast.SourceMatchExpClausesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PMatchExpClause,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(parserast.PMatchExpClause)
        if !ok { panic(fmt.Sprintf("unsupported source match-expression clauses Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceMatchExpClausesVectorFromBuilderResult(result)
}
func allRetainedSourceMatchExpDefaultsVector(v parserast.SourceMatchExpDefaultsVector,s func(any)any) any {
    values,_:=parserast.SourceMatchExpDefaultsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PMatchExpDefault,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PMatchExpDefault)
        if !ok { panic(fmt.Sprintf("unsupported source match-expression defaults Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceMatchExpDefaultsVectorFromBuilderResult(result)
}
func allRetainedSourceMatchExpCasesVector(v parserast.SourceMatchExpCasesVector,s func(any)any) any {
    values,_:=parserast.SourceMatchExpCasesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PMatchExpCase,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PMatchExpCase)
        if !ok { panic(fmt.Sprintf("unsupported source match-expression cases Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceMatchExpCasesVectorFromBuilderResult(result)
}

// Source allIterable for if clauses. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourceIfClausesVector(v parserast.SourceIfClausesVector,s func(any)any) any {
    values,_:=parserast.SourceIfClausesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PIfClause,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PIfClause)
        if !ok { panic(fmt.Sprintf("unsupported source if-clause Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceIfClausesVectorFromBuilderResult(result)
}
func allRetainedSourceDefLikeIDsVector(v parserast.SourceDefLikeIDsVector,s func(any)any) any {
    values,_:=parserast.SourceDefLikeIDsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PDefLikeId,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(parserast.PDefLikeId)
        if !ok { panic(fmt.Sprintf("unsupported source definition-identifier Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceDefLikeIDsVectorFromBuilderResult(result)
}
func allRetainedSourceSelectDfltVector(v parserast.SourceSelectDfltVector,s func(any)any) any {
    values,_:=parserast.SourceSelectDfltVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PSelectDflt,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PSelectDflt)
        if !ok { panic(fmt.Sprintf("unsupported source select-dflt Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceSelectDfltVectorFromBuilderResult(result)
}
func allRetainedSourceSelectShortRecvVector(v parserast.SourceSelectShortRecvVector,s func(any)any) any {
    values,_:=parserast.SourceSelectShortRecvVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PSelectShortRecv,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PSelectShortRecv)
        if !ok { panic(fmt.Sprintf("unsupported source select-short-recv Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceSelectShortRecvVectorFromBuilderResult(result)
}
func allRetainedSourceSelectAssRecvVector(v parserast.SourceSelectAssRecvVector,s func(any)any) any {
    values,_:=parserast.SourceSelectAssRecvVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PSelectAssRecv,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PSelectAssRecv)
        if !ok { panic(fmt.Sprintf("unsupported source select-ass-recv Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceSelectAssRecvVectorFromBuilderResult(result)
}
func allRetainedSourceSelectRecvVector(v parserast.SourceSelectRecvVector,s func(any)any) any {
    values,_:=parserast.SourceSelectRecvVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PSelectRecv,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PSelectRecv)
        if !ok { panic(fmt.Sprintf("unsupported source select-recv Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceSelectRecvVectorFromBuilderResult(result)
}
func allRetainedSourceSelectSendVector(v parserast.SourceSelectSendVector,s func(any)any) any {
    values,_:=parserast.SourceSelectSendVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PSelectSend,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PSelectSend)
        if !ok { panic(fmt.Sprintf("unsupported source select-send Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceSelectSendVectorFromBuilderResult(result)
}
func allRetainedSourceSwitchDefaultBlocksVector(v parserast.SourceSwitchDefaultBlocksVector,s func(any)any) any {
    values,_:=parserast.SourceSwitchDefaultBlocksVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PBlock,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PBlock)
        if !ok { panic(fmt.Sprintf("unsupported source switch-default-blocks Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceSwitchDefaultBlocksVectorFromBuilderResult(result)
}
func allRetainedSourceTypeSwitchCasesVector(v parserast.SourceTypeSwitchCasesVector,s func(any)any) any {
    values,_:=parserast.SourceTypeSwitchCasesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PTypeSwitchCase,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PTypeSwitchCase)
        if !ok { panic(fmt.Sprintf("unsupported source type-switch-cases Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceTypeSwitchCasesVectorFromBuilderResult(result)
}
func allRetainedSourceExprSwitchCasesVector(v parserast.SourceExprSwitchCasesVector,s func(any)any) any {
    values,_:=parserast.SourceExprSwitchCasesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PExprSwitchCase,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PExprSwitchCase)
        if !ok { panic(fmt.Sprintf("unsupported source expression-switch-cases Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceExprSwitchCasesVectorFromBuilderResult(result)
}
func allRetainedSourceMethodImplementationProofsVector(v parserast.SourceMethodImplementationProofsVector,s func(any)any) any {
    values,_:=parserast.SourceMethodImplementationProofsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PMethodImplementationProof,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PMethodImplementationProof)
        if !ok { panic(fmt.Sprintf("unsupported source method-implementation-proofs Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceMethodImplementationProofsVectorFromBuilderResult(result)
}
func allRetainedSourceImplementationProofAliasesVector(v parserast.SourceImplementationProofAliasesVector,s func(any)any) any {
    values,_:=parserast.SourceImplementationProofAliasesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PImplementationProofPredicateAlias,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PImplementationProofPredicateAlias)
        if !ok { panic(fmt.Sprintf("unsupported source implementation-proof-aliases Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceImplementationProofAliasesVectorFromBuilderResult(result)
}
func allRetainedSourceConstSpecsVector(v parserast.SourceConstSpecsVector,s func(any)any) any {
    values,_:=parserast.SourceConstSpecsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PConstSpec,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PConstSpec)
        if !ok { panic(fmt.Sprintf("unsupported source constant-spec Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceConstSpecsVectorFromBuilderResult(result)
}

// Source allIterable: unchanged vector cell retained, changed builder fresh.
func allRetainedSourceGhostCollectionUpdateClausesVector(v parserast.SourceGhostCollectionUpdateClausesVector,s func(any)any) any {
    values,_:=parserast.SourceGhostCollectionUpdateClausesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PGhostCollectionUpdateClause,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PGhostCollectionUpdateClause)
        if !ok { panic(fmt.Sprintf("unsupported source ghost-collection-update-clause Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceGhostCollectionUpdateClausesVectorFromBuilderResult(result)
}
func allRetainedSourceMatchPatternVector(v parserast.SourceMatchPatternVector,s func(any)any) any {
    values,_:=parserast.SourceMatchPatternVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PMatchPattern,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(parserast.PMatchPattern)
        if !ok { panic(fmt.Sprintf("unsupported source match-pattern Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceMatchPatternVectorFromBuilderResult(result)
}

// Source allIterable for the quantifier trigger list. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourceTriggerListVector(v parserast.SourceTriggerListVector,s func(any)any) any {
    values,_:=parserast.SourceTriggerListVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PTrigger,len(updated))
    for i,value:=range updated {
        trigger,ok:=value.(*parserast.PTrigger)
        if !ok { panic(fmt.Sprintf("unsupported source trigger-list Vector child %T",value)) }
        result[i]=trigger
    }
    return parserast.NewSourceTriggerListVectorFromBuilderResult(result)
}

// Source allIterable for the quantifier bound variables. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourceBoundVariablesVector(v parserast.SourceBoundVariablesVector,s func(any)any) any {
    values,_:=parserast.SourceBoundVariablesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PBoundVariable,len(updated))
    for i,value:=range updated {
        variable,ok:=value.(*parserast.PBoundVariable)
        if !ok { panic(fmt.Sprintf("unsupported source bound-variable Vector child %T",value)) }
        result[i]=variable
    }
    return parserast.NewSourceBoundVariablesVectorFromBuilderResult(result)
}

// Source allIterable for the predicate constructor arguments. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourcePredArgsVector(v parserast.SourcePredArgsVector,s func(any)any) any {
    values,_:=parserast.SourcePredArgsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.SourceAstOption[parserast.PExpression],len(updated))
    for i,value:=range updated {
        arg,ok:=value.(parserast.SourceAstOption[parserast.PExpression])
        if !ok { panic(fmt.Sprintf("unsupported source predicate-argument Vector child %T",value)) }
        result[i]=arg
    }
    return parserast.NewSourcePredArgsVectorFromBuilderResult(result)
}

// Source allIterable for the termination-measure tuple. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedFunctionSpecVector[T parserast.PNode,V any](original V,values []T,s func(any)any,build func([]T)V) any {
    if len(values)==0 { return original }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return original }
    result:=make([]T,len(updated))
    for i,value:=range updated {
        node,ok:=value.(T)
        if !ok { panic(fmt.Sprintf("unsupported source function-spec Vector child %T",value)) }
        result[i]=node
    }
    return build(result)
}

func allRetainedSourceMeasureTupleVector(v parserast.SourceMeasureTupleVector,s func(any)any) any {
    values,_:=parserast.SourceMeasureTupleVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PExpression,len(updated))
    for i,value:=range updated {
        expr,ok:=value.(parserast.PExpression)
        if !ok { panic(fmt.Sprintf("unsupported source termination-measure tuple Vector child %T",value)) }
        result[i]=expr
    }
    return parserast.NewSourceMeasureTupleVectorFromBuilderResult(result)
}

// Source allIterable for the loop-invariant. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourceLoopInvariantsVector(v parserast.SourceLoopInvariantsVector,s func(any)any) any {
    values,_:=parserast.SourceLoopInvariantsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PExpression,len(updated))
    for i,value:=range updated {
        expr,ok:=value.(parserast.PExpression)
        if !ok { panic(fmt.Sprintf("unsupported source loop-invariant Vector child %T",value)) }
        result[i]=expr
    }
    return parserast.NewSourceLoopInvariantsVectorFromBuilderResult(result)
}

// Source allIterable for the result-parameter. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourceResultOutsVector(v parserast.SourceResultOutsVector,s func(any)any) any {
    values,_:=parserast.SourceResultOutsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PParameter,len(updated))
    for i,value:=range updated {
        expr,ok:=value.(parserast.PParameter)
        if !ok { panic(fmt.Sprintf("unsupported source result-parameter Vector child %T",value)) }
        result[i]=expr
    }
    return parserast.NewSourceResultOutsVectorFromBuilderResult(result)
}

func allRetainedSourceStatementVector(v parserast.SourceStatementVector,s func(any)any) any {
    values,_:=parserast.SourceStatementVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PStatement,len(updated))
    for i,value:=range updated {
        stmt,ok:=value.(parserast.PStatement)
        if !ok { panic(fmt.Sprintf("unsupported source statement Vector child %T",value)) }
        result[i]=stmt
    }
    return parserast.NewSourceStatementVectorFromBuilderResult(result)
}

// Source allIterable for the closure specification parameters. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourceClosureSpecParamsVector(v parserast.SourceClosureSpecParamsVector,s func(any)any) any {
    values,_:=parserast.SourceClosureSpecParamsVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PKeyedElement,len(updated))
    for i,value:=range updated {
        param,ok:=value.(*parserast.PKeyedElement)
        if !ok { panic(fmt.Sprintf("unsupported source closure-spec parameter Vector child %T",value)) }
        result[i]=param
    }
    return parserast.NewSourceClosureSpecParamsVectorFromBuilderResult(result)
}

// Source allIterable for the match statement clauses. An unchanged or
// empty Vector is returned as-is. Changed builder result is fresh and
// is not assigned the old collection's positions by allIterable.
func allRetainedSourceMatchStmtClausesVector(v parserast.SourceMatchStmtClausesVector,s func(any)any) any {
    values,_:=parserast.SourceMatchStmtClausesVectorElements(v)
    if len(values)==0 { return v }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PMatchStmtCase,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PMatchStmtCase)
        if !ok { panic(fmt.Sprintf("unsupported source match-statement clauses Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceMatchStmtClausesVectorFromBuilderResult(result)
}

// Source allProduct for the concrete body Tuple2. Visit both children
// in source order, preserve the tuple on unchanged Kiama same, otherwise
// duplicate to a new source tuple and transfer the original positions.
func allRetainedSourceBodyPair(positions *sourcebase.Positions,p *parserast.SourceBodyPair,s func(any)any) any {
    children,_:=parserast.SourceBodyPairProduct(p)
    updated,changed:=mapTerms(children,s)
    if !changed { return p }
    first,ok:=updated[0].(*parserast.PBodyParameterInfo)
    if !ok { panic(fmt.Sprintf("unsupported source body pair first child %T",updated[0])) }
    second,ok:=updated[1].(*parserast.PBlock)
    if !ok { panic(fmt.Sprintf("unsupported source body pair second child %T",updated[1])) }
    return sourcebase.DupPos(positions,p,parserast.NewSourceBodyPair(first,second))
}

// Source Some(body tuple) uses Kiama same on the tuple child. A different
// Tuple2 allocation with identical component references is unchanged here;
// positions still use that tuple's own occurrence identity separately.
func allRetainedBodyOption(positions *sourcebase.Positions,o parserast.SourceAstOption[*parserast.SourceBodyPair],s func(any)any) any {
    if o.IsEmpty() { return o }
    child:=o.Get()
    updated:=s(child)
    if sameTerm(child,updated) { return o }
    pair,ok:=updated.(*parserast.SourceBodyPair)
    if !ok { panic(fmt.Sprintf("unsupported source body Option child %T",updated)) }
    return sourcebase.DupPos(positions,o,parserast.NewSourceAstSome(pair))
}

// Source allProduct for the admitted Some/None node fields: one source
// child, identity change causes actual fresh Some plus source dup callback.
func allRetainedAstNodeOption[V parserast.PNode](positions *sourcebase.Positions,o parserast.SourceAstOption[V],s func(any)any) any {
	if o.IsEmpty() { return o }
	child:=o.Get()
	updated:=s(child)
	if sameTerm(child,updated) { return o }
	value,ok:=updated.(V)
	if !ok { panic(fmt.Sprintf("unsupported source Option child %T",updated)) }
	return sourcebase.DupPos(positions,o,parserast.NewSourceAstSome(value))
}

// allRewritable mirrors RewriterCore.allRewritable. Unlike dup, reconstruct does not
// notify the rewriter, so the reconstructed term has no positions.
func allRewritable(r rewritableTerm, s func(any) any) any {
	if r.Arity() == 0 {
		return r
	}
	children, changed := mapTerms(r.Deconstruct(), s)
	if !changed {
		return r
	}
	result := r.Reconstruct(children)
	if node, ok := result.(parserast.PNode); ok {
		parserast.Init(node)
	}
	return result
}

// allTuple is RewriterCore.allProduct for Option, Either and Tuple2 values.
func allTuple(term any, s func(any) any) any {
	v := reflect.ValueOf(term)
	children, changed := mapTerms(productChildren(v), s)
	if !changed {
		return term
	}
	updated := reflect.New(v.Type()).Elem()
	updated.Set(v)
	for i, field := range productFields(v) {
		assignTerm(updated.Field(field), children[i])
	}
	return updated.Interface()
}

// allIterable mirrors RewriterCore.allIterable for Vector values.
func allIterable(term any, s func(any) any) any {
	v := reflect.ValueOf(term)
	elems := make([]any, v.Len())
	for i := range elems {
		elems[i] = v.Index(i).Interface()
	}
	children, changed := mapTerms(elems, s)
	if !changed {
		return term
	}
	updated := reflect.MakeSlice(v.Type(), len(children), len(children))
	for i, child := range children {
		assignTerm(updated.Index(i), child)
	}
	return updated.Interface()
}

// mapTerms applies s to each child in order and reports whether any result differs.
func mapTerms(children []any, s func(any) any) ([]any, bool) {
	results := make([]any, len(children))
	changed := false
	for i, child := range children {
		results[i] = s(child)
		changed = changed || !sameTerm(child, results[i])
	}
	return results, changed
}

// duplicateNode mirrors CallbackRewriter.dup and, given the node's own children, copy:
// it constructs a node of the same class and gives it the positions of the original.
// The marker is left zero for Init to wire, so no memoised formatting is carried over.
func duplicateNode(positions *sourcebase.Positions, node parserast.PNode, children []any) parserast.PNode {
	if lit, ok := node.(*parserast.PFloatLit); ok && len(children) == 1 && sameTerm(lit.Lit, children[0]) {
		return sourcebase.DupPos(positions, node, parserast.Init(lit.CopyFloatLiteral()))
	}
	original := reflect.ValueOf(node).Elem()
	fresh := reflect.New(original.Type())
	for i, field := range productFields(original) {
		assignTerm(fresh.Elem().Field(field), children[i])
	}
	duplicate := constructDuplicate(fresh.Interface().(parserast.PNode))
	return sourcebase.DupPos(positions, node, duplicate)
}

// constructDuplicate returns the actual constructor result, as Kiama's Duplicator
// does. For case classes with require clauses or eager body vals, invoke the
// translated constructor on the assembled children before publishing
// the fresh node or copying positions.
func constructDuplicate(node parserast.PNode) parserast.PNode {
	switch n := node.(type) {
	case *parserast.PNamedOperand:
		return parserast.NewPNamedOperand(n.Id)
	case *parserast.PDot:
		return parserast.NewPDot(n.Base, n.Id)
	case *parserast.PClosureSpecInstance:
		return parserast.NewPClosureSpecInstance(n.Func, n.Params)
	case *parserast.PInvoke:
		return parserast.NewPInvoke(n.Base, n.Args, n.Spec, n.Reveal)
	case *parserast.PEmbeddedDecl:
		return parserast.NewPEmbeddedDecl(n.Typ, n.Id)
	case *parserast.PMatchExp:
		return parserast.NewPMatchExp(n.Exp, n.Clauses)
	case *parserast.PFunctionLit:
		return parserast.NewPFunctionLit(n.Id, n.Decl)
	case *parserast.PDottedBase:
		return parserast.NewPDottedBase(n.RecvWithId)
	default:
		return parserast.Init(node)
	}
}

// assignTerm stores a new child. As in Duplicator, a child of the wrong type is an error.
func assignTerm(target reflect.Value, term any) {
	v := reflect.ValueOf(term)
	if !v.IsValid() && target.Kind() == reflect.Interface {
		target.SetZero()
		return
	}
	if !v.IsValid() || !v.Type().AssignableTo(target.Type()) {
		panic(fmt.Sprintf("dup illegal arguments: %s got %T", target.Type(), term))
	}
	target.Set(v)
}

// isLeafNode mirrors TreeRelation.isLeaf: no direct child is a Product other than an
// Option, Either or tuple. Vectors are not Products, so nodes inside them do not count.
func isLeafNode(node parserast.PNode) bool {
	for _, child := range productChildren(reflect.ValueOf(node).Elem()) {
		if _, ok := child.(parserast.PNode); ok {
			return false
		}
	}
	return true
}

// productChildren mirrors productIterator for a node's struct or a tuple value.
func productChildren(v reflect.Value) []any {
	fields := productFields(v)
	children := make([]any, len(fields))
	for i, field := range fields {
		children[i] = v.Field(field).Interface()
	}
	return children
}

// productFields returns the indices of the fields that are product elements. None has no
// elements, and an Either has only the side that is present.
func productFields(v reflect.Value) []int {
	t := v.Type()
	if isASTTuple(t) {
		switch {
		case strings.HasPrefix(t.Name(), "AstOption["):
			if !v.FieldByName("Defined").Bool() {
				return nil
			}
			return []int{0} // Value
		case strings.HasPrefix(t.Name(), "AstEither["):
			if v.FieldByName("IsLeft").Bool() {
				return []int{0} // Left
			}
			return []int{1} // Right
		}
	}
	var fields []int
	for i := 0; i < t.NumField(); i++ {
		if t.Field(i).IsExported() {
			fields = append(fields, i)
		}
	}
	return fields
}

// isASTTuple reports whether t is AstOption, AstEither or AstPair.
func isASTTuple(t reflect.Type) bool {
	if t.Kind() != reflect.Struct || t.PkgPath() != frontendASTPackage {
		return false
	}
	name := t.Name()
	return strings.HasPrefix(name, "AstOption[") || strings.HasPrefix(name, "AstEither[") || strings.HasPrefix(name, "AstPair[")
}

// sameTerm mirrors Comparison.same: identity for references, equality for other values.
func sameTerm(a, b any) bool {
	if same,handled:=parserast.SameRetainedSourceAstVectors(a,b);handled { return same }
	if same,handled:=parserast.SameRetainedSourceBodyPairs(a,b);handled { return same }
	if same,handled:=parserast.SameRetainedSourceAstNodeOptions(a,b);handled { return same }
	va, vb := reflect.ValueOf(a), reflect.ValueOf(b)
	if !va.IsValid() || !vb.IsValid() {
		return va.IsValid() == vb.IsValid()
	}
	if va.Type() != vb.Type() {
		return false
	}
	if va.Kind() == reflect.Slice {
		return va.Len() == vb.Len() && va.UnsafePointer() == vb.UnsafePointer()
	}
	if !isASTTuple(va.Type()) {
		return a == b
	}
	for i := 0; i < va.NumField(); i++ {
		if !sameTerm(va.Field(i).Interface(), vb.Field(i).Interface()) {
			return false
		}
	}
	return true
}

func isNullTerm(term any) bool {
	v := reflect.ValueOf(term)
	return !v.IsValid() || v.Kind() == reflect.Pointer && v.IsNil()
}

// Source allIterable for the actual type-switch case vector.
func allRetainedSourceTypeSwitchCaseLeftVector(v parserast.SourceTypeSwitchCaseLeftVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PExpressionOrType,len(updated))
    for i,value:=range updated {
        expr,ok:=value.(parserast.PExpressionOrType)
        if !ok { panic(fmt.Sprintf("unsupported source type-switch case Vector child %T",value)) }
        result[i]=expr
    }
    return parserast.NewSourceTypeSwitchCaseLeftVectorFromBuilderResult(result)
}

// Source allIterable for the actual ADT-clause vector.
func allRetainedSourceAdtClausesVector(v parserast.SourceAdtClausesVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PAdtClause,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PAdtClause)
        if !ok { panic(fmt.Sprintf("unsupported source ADT-clause Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceAdtClausesVectorFromBuilderResult(result)
}

// Source allIterable: retain unchanged cell; changed builder fresh.
func allRetainedSourceFieldDeclsVector(v parserast.SourceFieldDeclsVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PFieldDecl,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PFieldDecl)
        if !ok { panic(fmt.Sprintf("unsupported source field declaration Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceFieldDeclsVectorFromBuilderResult(result)
}

// Source allIterable: retain unchanged cell; changed builder fresh.
func allRetainedSourceAdtFieldGroupsVector(v parserast.SourceAdtFieldGroupsVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PFieldDecls,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PFieldDecls)
        if !ok { panic(fmt.Sprintf("unsupported source ADT field group Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceAdtFieldGroupsVectorFromBuilderResult(result)
}

// Source allIterable for the actual scalar backend-annotation Vector.
// The existing scalar sameTerm/strategy semantics are kept, not node identities.
func allRetainedSourceBackendAnnotationValuesVector(v parserast.SourceBackendAnnotationValuesVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]string,len(updated))
    for i,value:=range updated {
        scalar,ok:=value.(string)
        if !ok { panic(fmt.Sprintf("unsupported source backend-annotation Vector child %T",value)) }
        result[i]=scalar
    }
    return parserast.NewSourceBackendAnnotationValuesVectorFromBuilderResult(result)
}
func allRetainedSourceAddressabilityVector(v parserast.SourceAddressabilityVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]bool,len(updated))
    for i,value:=range updated {
        scalar,ok:=value.(bool)
        if !ok { panic(fmt.Sprintf("unsupported source addressability Vector child %T",value)) }
        result[i]=scalar
    }
    return parserast.NewSourceAddressabilityVectorFromBuilderResult(result)
}

// Source allIterable: retain unchanged cell; changed builder fresh.
func allRetainedSourceStructClausesVector(v parserast.SourceStructClausesVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PStructClause,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(parserast.PStructClause)
        if !ok { panic(fmt.Sprintf("unsupported source struct clause Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceStructClausesVectorFromBuilderResult(result)
}

// Source allIterable for the actual assignee-list Vector.
func allRetainedSourceAssigneeVector(v parserast.SourceAssigneeVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PAssignee,len(updated))
    for i,value:=range updated {
        assignee,ok:=value.(parserast.PAssignee)
        if !ok { panic(fmt.Sprintf("unsupported source assignee Vector child %T",value)) }
        result[i]=assignee
    }
    return parserast.NewSourceAssigneeVectorFromBuilderResult(result)
}

// Source allIterable: retain unchanged cell; changed builder fresh.
func allRetainedSourcePkgInvariantsVector(v parserast.SourcePkgInvariantsVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PPkgInvariant,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PPkgInvariant)
        if !ok { panic(fmt.Sprintf("unsupported source package invariant Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourcePkgInvariantsVectorFromBuilderResult(result)
}

// Source allIterable: retain unchanged cell; changed builder fresh.
func allRetainedSourceFriendPkgDeclsVector(v parserast.SourceFriendPkgDeclsVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PFriendPkgDecl,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PFriendPkgDecl)
        if !ok { panic(fmt.Sprintf("unsupported source friend package declaration Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceFriendPkgDeclsVectorFromBuilderResult(result)
}

// Source allIterable: retain unchanged cell; changed builder fresh.
func allRetainedSourceProgramImportsVector(v parserast.SourceProgramImportsVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PImport,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(parserast.PImport)
        if !ok { panic(fmt.Sprintf("unsupported source program import Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceProgramImportsVectorFromBuilderResult(result)
}

// Source allIterable: retain unchanged cell; changed builder fresh.
func allRetainedSourcePackageProgramsVector(v parserast.SourcePackageProgramsVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PProgram,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PProgram)
        if !ok { panic(fmt.Sprintf("unsupported source package program Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourcePackageProgramsVectorFromBuilderResult(result)
}

// Source allIterable for the two admitted covariant unknown-ID views.
func allRetainedUnknownIdsVector[T parserast.PUnkLikeId,V any](original V,values []T,s func(any)any,build func([]T)V) any {
    if len(values)==0 { return original }
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return original }
    result:=make([]T,len(updated))
    for i,value:=range updated {
        id,ok:=value.(T)
        if !ok { panic(fmt.Sprintf("unsupported source unknown identifier Vector child %T",value)) }
        result[i]=id
    }
    return build(result)
}

// Source allIterable: retain unchanged cell; changed builder fresh.
func allRetainedSourceProgramDeclarationsVector(v parserast.SourceProgramDeclarationsVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]parserast.PMember,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(parserast.PMember)
        if !ok { panic(fmt.Sprintf("unsupported source program declaration Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceProgramDeclarationsVectorFromBuilderResult(result)
}


func allRetainedSourceStructEmbeddedVector(v parserast.SourceStructEmbeddedVector,s func(any)any) any {
    if v.Len()==0 { return v }
    values:=v.Values()
    children:=make([]any,len(values))
    for i,value:=range values { children[i]=value }
    updated,changed:=mapTerms(children,s)
    if !changed { return v }
    result:=make([]*parserast.PEmbeddedDecl,len(updated))
    for i,value:=range updated {
        clause,ok:=value.(*parserast.PEmbeddedDecl)
        if !ok { panic(fmt.Sprintf("unsupported source embedded declaration Vector child %T",value)) }
        result[i]=clause
    }
    return parserast.NewSourceStructEmbeddedVectorFromBuilderResult(result)
}
