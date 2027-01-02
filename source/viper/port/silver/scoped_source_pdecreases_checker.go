// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPASTExtension.scala31–63 and Resolver.scala552
// actual PExtender expected typecheck result None.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTypeCheckerPDecreases(x *TypeChecker,d PDecreasesClause,expected PType)(sourceoption.Option[sourcewriterlist.List[string]],bool){
 var no sourceoption.Option[sourcewriterlist.List[string]]
 if _,known:=sourceTypeCheckerFields(x);!known{return no,false}
 o,known:=sourcePDecreasesFields(d);if !known{return no,false}
 switch d.(type){
 case *PDecreasesTuple,*PDecreasesWildcard:
  // Actual condition.foreach invokes checkTopTyped directly with fresh
  // Some(Bool), then tuple independently performs complete foreach.
  if o.condition.IsDefined(){if !sourceTypeCheckerCheckSimpleTop(x,o.condition.Get().exp,sourceoption.Some[PType](TypeHelper.Bool())){return no,false}}
  if o.tuple!=nil{
   tuple,known:=sourcePDelimitedToSeq(o.tuple);if !known{return no,false}
   if !sourcewriterlist.Forall(tuple,func(e PExp)bool{return sourceTypeCheckerCheckSimpleTop(x,e,sourceoption.None[PType]())}){return no,false}
  }
 case *PDecreasesStar:
 default:return no,false
 }
 return sourceoption.None[sourcewriterlist.List[string]](),true
}
