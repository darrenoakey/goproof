// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Program.scala:670–680,712–727; Rewritable.scala:19–47.
package internal

import "gobra-direct/reporting"

// Only selected creation, not the inherited generic equality/selection law.
func recreateSourceEagerPredInfoFlow(n Node,info func()reporting.ParserInfo)(Node,bool){
    if isNilNode(n){return nil,false}
    switch x:=n.(type){
    case *IsComparableType:return NewIsComparableType(x.Exp,info()),true
    case *IsComparableInterface:return NewIsComparableInterface(x.Exp,info()),true
    case *IsBehaviouralSubtype:return NewIsBehaviouralSubtype(x.Subtype,x.Supertype,info()),true
    case *Low:return NewLow(x.Exp,info()),true
    case *LowContext:return NewLowContext(info()),true
    case *Rel:return NewRel(x.Exp,x.Lit,info()),true
    case *PredicateConstructor:return NewPredicateConstructor(x.Proxy,x.ProxyT,x.Args,info()),true
    default:return nil,false
    }
}
