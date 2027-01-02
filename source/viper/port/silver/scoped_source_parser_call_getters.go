// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala955–964 actual PCall MethodDecl Option.filter/map
// and IsPredicate independent Option.map/getOrElse.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceParserCallMethodDecl(x *PCall)(sourceoption.Option[*PMethod],bool){
    no:=sourceoption.None[*PMethod]()
    if _,known:=sourcePCallFields(x);!known{return no,false}
    decl,known:=sourceIdnUseDecl(x.CallableIdnref());if !known{return no,false}
    if decl.IsEmpty(){return no,true}
    if _,ok:=decl.Get().(*PMethod);!ok{return no,true}
    actual,ok:=decl.Get().(*PMethod);if !ok{return no,false}
    return sourceoption.Some(actual),true
}
func sourceParserCallIsPredicate(x *PCall)(bool,bool){
    decl,known:=sourceParserCallFuncDecl(x);if !known{return false,false}
    mapped:=sourceoption.None[bool]()
    if decl.IsDefined(){_,is:=decl.Get().(*PPredicate);mapped=sourceoption.Some(is)}
    if mapped.IsEmpty(){return false,true}
    return mapped.Get(),true
}
