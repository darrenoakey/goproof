// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Desugar.scala39–66 and TypeInfoImpl.scala162,166–174.
// Dormant scoped selection of the original top-level package queries only.
// No operation is opened, no desugarer is bound and no public caller selects it.
package desugar

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info"
)

type desugarRootPackageQueries struct {
    attribution *scopedLoweringAttribution
}

// Source reads the main owner's tree.root before allocating the shared
// collector or requesting the transitive owner set.
func (q desugarRootPackageQueries) mainPackage(ti info.TypeInfo) *ast.PPackage {
    if a:=q.attribution;a!=nil {
        pkg,ok:=a.owner(ti).ScopedDesugarMainPackageIn(a.scope)
        if !ok { panic(scopedLoweringAttributionUnavailable{stage:"main package source root"}) }
        return pkg
    }
    return ti.Tree().Root().(*ast.PPackage)
}

// Source obtains getTransitiveTypeInfos(includeThis=false).toSeq as one
// phase. Do not call getTypeInfo or originalRoot on its elements yet.
// The old ordinary path retains its existing sorted native projection;
// the scoped path requires the actual admitted source Set iteration order.
func (q desugarRootPackageQueries) importedOwners(ti info.TypeInfo) []info.ExternalTypeInfo {
    if a:=q.attribution;a!=nil {
        owners,ok:=a.owner(ti).ScopedDesugarImportedOwnersIn(a.scope)
        if !ok { panic(scopedLoweringAttributionUnavailable{stage:"transitive imported source owner order"}) }
        result:=make([]info.ExternalTypeInfo,len(owners))
        for i,owner:=range owners { result[i]=owner }
        return result
    }
    return sortedImportContexts(ti.GetTransitiveTypeInfosWith(false))
}

// Source executes each getTypeInfo and tree.originalRoot inside its own
// timed, sequential package-lowering body. The scoped original-root query
// verifies that getTypeInfo returns the same actual concrete owner; retain
// that owner as the result instead of calling getTypeInfo a second time.
// Positions retain the package's actual PositionManager through the root.
func (q desugarRootPackageQueries) importedPackage(ext info.ExternalTypeInfo) (info.TypeInfo,*ast.PPackage) {
    if a:=q.attribution;a!=nil {
        owner:=a.owner(ext)
        pkg,ok:=owner.ScopedDesugarOriginalPackageIn(a.scope)
        if !ok { panic(scopedLoweringAttributionUnavailable{stage:"imported original package source root"}) }
        return owner,pkg
    }
    owner:=ext.GetTypeInfo()
    return owner,owner.Tree().OriginalRoot().(*ast.PPackage)
}
