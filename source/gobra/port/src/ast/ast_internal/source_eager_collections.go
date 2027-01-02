// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06
// Program.scala:825–890,937–1013; Rewritable.scala:21–51.
// Exact selected original eager collection type constructor state.
package internal

import (
    "gobra-direct/reporting"
)

// Recreate selected primary constructors only after the existing native
// rewrite selection. The eager non-product typ is constructed anew.
// SequenceLit retains the selected actual source map and rechecks bounds.
func recreateSourceEagerCollection(n Node,info func()reporting.ParserInfo)(Node,bool){
    if isNilNode(n){return nil,false}
    switch x:=n.(type){
    case *SequenceLit:return NewSequenceLit(x.Length,x.MemberType,x.Elems,info()),true
    case *RangeSequence:return NewRangeSequence(x.Low,x.High,info()),true
    case *GhostCollectionUpdate:return NewGhostCollectionUpdate(x.Base,x.Left,x.Right,x.BaseUnderlyingType,info()),true
    case *SequenceDrop:return NewSequenceDrop(x.Left,x.Right,info()),true
    case *SequenceTake:return NewSequenceTake(x.Left,x.Right,info()),true
    case *SequenceConversion:return NewSequenceConversion(x.Expr,info()),true
    case *SetLit:return NewSetLit(x.MemberType,x.Exprs,info()),true
    case *SetConversion:return NewSetConversion(x.Expr,info()),true
    case *MultisetLit:return NewMultisetLit(x.MemberType,x.Exprs,info()),true
    case *MultisetConversion:return NewMultisetConversion(x.Expr,info()),true
    case *MathMapLit:return NewMathMapLit(x.Keys,x.Values,x.Entries,info()),true
    case *MapKeys:return NewMapKeys(x.Exp,x.ExpUnderlyingType,info()),true
    case *MapValues:return NewMapValues(x.Exp,x.ExpUnderlyingType,info()),true
    case *MapConversion:return NewMapConversion(x.Expr,info()),true
    default:return nil,false
    }
}
