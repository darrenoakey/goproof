// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Outline body Innermost Strategy on Silver MethodCall,
// first-list name then args then targets; actual selected owner only.
package scalasilver

import(
    "gobra-direct/viper/deps/sourcewritervec"
    vpr "gobra-direct/viper/silver"
)

func sourceOutlineTransformMethodCall(call *vpr.MethodCall,active map[vpr.Node]bool)(vpr.Node,bool){
    if active[call]{return nil,false}
    active[call]=true
    defer delete(active,call)
    name,args,targets,known:=vpr.ScopedSourceMethodCallReadChildren(call)
    if !known{return nil,false}
    mappedArgs,known:=sourcewritervec.Map(args,func(arg vpr.Exp)(vpr.Exp,bool){
        result,known:=sourceOutlineTransformOccurrence(arg,active,nil,nil,nil,true)
        if !known{return nil,false}
        exp,ok:=result.(vpr.Exp);return exp,ok
    })
    if !known{return nil,false}
    mappedTargets,known:=sourcewritervec.Map(targets,func(target *vpr.LocalVar)(*vpr.LocalVar,bool){
        result,known:=sourceOutlineTransformOccurrence(target,active,nil,nil,nil,true)
        if !known{return nil,false}
        lv,ok:=result.(*vpr.LocalVar);return lv,ok
    })
    if !known{return nil,false}
    same,known:=vpr.ScopedSourceMethodCallChildrenEqual(call,name,mappedArgs,mappedTargets,func(a,b vpr.Exp)(bool,bool){return SourceCauseNodeEqual(a,b)})
    if !known{return nil,false}
    if same{return call,true}
    return vpr.ScopedSourceRebuildMethodCall(call,name,mappedArgs,mappedTargets)
}
