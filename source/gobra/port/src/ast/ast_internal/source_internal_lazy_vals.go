// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:453–465,597–602,1227–1230,1258–1274;
// Rewritable.scala:19–47. 1278–1280, actual selected constructor recreation.
package internal

import "gobra-direct/reporting"

// A private lazy cell belongs to each actual constructor occurrence.
// A selected source create must never copy initialized cache state. The
// seven original receiver initializers are acyclic on actual immutable
// AST inputs; NewSliceLit.asArrayLit can demand its independent length
// cell but length never demands asArrayLit. rt.Lazy publishes only on
// success, retries after panic. Native projected Vector/BigInt values
// don't witness source collection or BigInt reference identity.
func recreateSourceInternalLazy(n Node,info func()reporting.ParserInfo)(Node,bool){
    if isNilNode(n){return nil,false}
    switch x:=n.(type){
    case *Fold:return NewFold(x.Acc,info()),true
    case *Unfold:return NewUnfold(x.Acc,info()),true
    case *Unfolding:return NewUnfolding(x.Acc,x.In,info()),true
    case *ClosureSpec:return NewClosureSpec(x.Func,x.Params,info()),true
    case *Tuple:return NewTuple(x.Args,info()),true
    case *ArrayLit:return NewArrayLit(x.Length,x.MemberType,x.Elems,info()),true
    case *NewSliceLit:return NewNewSliceLit(x.Target,x.MemberType,x.Elems,info()),true
    case *NewMapLit:return NewNewMapLit(x.Target,x.Keys,x.Values,x.Entries,info()),true
    default:return nil,false
    }
}
