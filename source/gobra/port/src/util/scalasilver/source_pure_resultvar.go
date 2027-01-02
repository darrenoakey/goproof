// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original DefaultPureMethodEncoding.scala result-variable rule and
// Silver Ast.scala123–127 default Innermost Strategy on the admitted
// actual source expression product domain.
package scalasilver

import vpr "gobra-direct/viper/silver"

// Actual x.transform {case v:LocalVar if v.name == results.head.id =>
// Result(resultType)(outer pos,info,errT)}. No eager product preflight
// beyond constructor ownership; matched differing root suppresses
// child traversal even if the old LocalVar type is not demanded.
func SourcePureResultvar(root vpr.Exp,target func()string,resultType vpr.Type,pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)(vpr.Exp,bool){
    if !sourceGoCallOwnedOccurrence(root)||target==nil{return nil,false}
    result,known:=sourceSelectedInnermost(root,make(map[vpr.Node]bool),func(n vpr.Node)(vpr.Node,bool){
        v,ok:=n.(*vpr.LocalVar)
        if !ok{return n,true}
        same,known:=sourceCauseStringEqual(v.Name(),target())
        if !known{return nil,false}
        if !same{return n,true}
        // Actual partial-function apply repeats its pattern guard.
        same,known=sourceCauseStringEqual(v.Name(),target())
        if !known||!same{return nil,false}
        return vpr.NewResult(resultType,pos,info,errT),true
    })
    if !known{return nil,false}
    out,ok:=result.(vpr.Exp)
    if !ok{return nil,false}
    if out!=root{out.InitProperties()}
    return out,true
}
