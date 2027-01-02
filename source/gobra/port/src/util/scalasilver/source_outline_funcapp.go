// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Silver Expression.scala396–409, Strategy.scala TopDown/
// Innermost and Rewritable.scala40–94. Same retained actual Writer
// Vector and shared FuncApp source constructor as selected GoCall.
package scalasilver

import vpr "gobra-direct/viper/silver"

// Actual unmatched source first-list children: the String does not
// match either original rule; argument Vector is mapped in order.
// Independently supplied original Sanitizer or Outline transform
// callback carries its actual retained context. Re-read lazy product
// for withChildren comparison rather than reading fields as a slice.
func sourceOutlineMapFuncApp(app *vpr.FuncApp,mapChild func(vpr.Node)(vpr.Node,bool))(vpr.Node,bool){
    if !sourceOutlineNodeAdmitted(app)||mapChild==nil{return nil,false}
    name,args,known:=vpr.ScopedSourceFuncAppReadChildren(app)
    if !known{return nil,false}
    mapped,known:=args.Map(func(arg vpr.Exp)(vpr.Exp,bool){
        result,known:=mapChild(arg)
        if !known{return nil,false}
        exp,ok:=result.(vpr.Exp)
        return exp,ok
    })
    if !known{return nil,false}
    same,known:=vpr.ScopedSourceFuncAppChildrenEqual(app,name,mapped,func(a,b vpr.Exp)(bool,bool){
        return SourceCauseNodeEqual(a,b)
    })
    if !known{return nil,false}
    if same{return app,true}
    return vpr.ScopedSourceRebuildFuncApp(app,name,mapped)
}

// The selected actual DomainFuncApp adds an empty source Map first-list
// field after args. No entry callbacks; actual Map.map returns EmptyMap.
func sourceOutlineMapDomainApp(app *vpr.DomainFuncApp,mapChild func(vpr.Node)(vpr.Node,bool))(vpr.Node,bool){
    if !sourceOutlineNodeAdmitted(app)||mapChild==nil{return nil,false}
    name,args,types,known:=vpr.ScopedSourceDomainAppReadChildren(app)
    if !known{return nil,false}
    mapped,known:=args.Map(func(arg vpr.Exp)(vpr.Exp,bool){
        result,known:=mapChild(arg)
        if !known{return nil,false}
        exp,ok:=result.(vpr.Exp)
        return exp,ok
    })
    if !known{return nil,false}
    mappedTypes,known:=types.MapEmpty()
    if !known{return nil,false}
    same,known:=vpr.ScopedSourceDomainAppChildrenEqual(app,name,mapped,mappedTypes,func(a,b vpr.Exp)(bool,bool){
        return SourceCauseNodeEqual(a,b)
    })
    if !known{return nil,false}
    if same{return app,true}
    return vpr.ScopedSourceRebuildDomainApp(app,name,mapped,mappedTypes)
}
