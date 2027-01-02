// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06
// Program.scala:655–658,910–925,1077–1085,1118–1147;
// Rewritable.scala:21–51. Exact selected source eager constructor state.
package internal

import "gobra-direct/reporting"

// Source Rewritable.create calls the primary constructor when WithInfo
// or an already selected WithChildren replacement occurs. The eager typ
// must be initialized again, not copied. Generic unchanged-children
// structural comparison is a separate preexisting native residual.
// The supplied metadata getter is demanded only for these selected
// source constructors; unrelated native routes are not evaluated.
func recreateSourceEagerBoolShift(n Node,info func()reporting.ParserInfo)(Node,bool){
    if isNilNode(n){return nil,false}
    switch x:=n.(type){
    case *PermLtCmp:return NewPermLtCmp(x.Left,x.Right,info()),true
    case *PermLeCmp:return NewPermLeCmp(x.Left,x.Right,info()),true
    case *PermGtCmp:return NewPermGtCmp(x.Left,x.Right,info()),true
    case *PermGeCmp:return NewPermGeCmp(x.Left,x.Right,info()),true
    case *Negation:return NewNegation(x.Operand,info()),true
    case *EqCmp:return NewEqCmp(x.Left,x.Right,info()),true
    case *UneqCmp:return NewUneqCmp(x.Left,x.Right,info()),true
    case *GhostEqCmp:return NewGhostEqCmp(x.Left,x.Right,info()),true
    case *GhostUneqCmp:return NewGhostUneqCmp(x.Left,x.Right,info()),true
    case *LessCmp:return NewLessCmp(x.Left,x.Right,info()),true
    case *AtMostCmp:return NewAtMostCmp(x.Left,x.Right,info()),true
    case *GreaterCmp:return NewGreaterCmp(x.Left,x.Right,info()),true
    case *AtLeastCmp:return NewAtLeastCmp(x.Left,x.Right,info()),true
    case *And:return NewAnd(x.Left,x.Right,info()),true
    case *Or:return NewOr(x.Left,x.Right,info()),true
    case *Subset:return NewSubset(x.Left,x.Right,info()),true
    case *Contains:return NewContains(x.Left,x.Right,info()),true
    case *ShiftLeft:return NewShiftLeft(x.Left,x.Right,info()),true
    case *ShiftRight:return NewShiftRight(x.Left,x.Right,info()),true
    default:return nil,false
    }
}
