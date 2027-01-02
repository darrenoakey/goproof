// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala18–43 actual selected normal-completion source path.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceResolverFields(x *Resolver)(*sourceNameAnalyserOwner,*sourceTypeCheckerOwner,bool){
    if x==nil{return nil,nil,false}
    if _,known:=sourcePProgramFields(x.p);!known{return nil,nil,false}
    names,known:=sourceNameAnalyserFields(x.names);if !known{return nil,nil,false}
    checker,known:=sourceTypeCheckerFields(x.typechecker)
    return names,checker,known&&checker.names==x.names
}
func sourceResolverRun(x *Resolver,warn bool)(sourceoption.Option[*PProgram],bool){
    no:=sourceoption.None[*PProgram]()
    if _,_,known:=sourceResolverFields(x);!known{return no,false}
    nameSuccess,known:=sourceNameAnalyserRun(x.names,x.p);if !known{return no,false}
    // Original typechecker runs even if name resolution failed.
    // Actual Throwable catch/Scala stack frames and diagnostic
    // rendering not qualified; technical source errors propagate,
    // never turn an unavailable source operation into false.
    typeckSuccess,known:=sourceTypeCheckerRun(x.typechecker,x.p,warn);if !known{return no,false}
    if nameSuccess&&typeckSuccess{return sourceoption.Some(x.p),true}
    return no,true
}
func sourceResolverMessages(x *Resolver)(sourcewriterlist.List[*FastMessage],bool){
    var no sourcewriterlist.List[*FastMessage]
    names,checker,known:=sourceResolverFields(x);if !known{return no,false}
    // Original independent name messages then checker messages,
    // actual List concat retains Nil/left/right identities.
    first:=names.messages
    second:=checker.messages
    return sourcewriterlist.Concat(first,second),true
}
