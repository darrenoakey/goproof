// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original AdtPlugin.scala96–101/136–142 and
// TerminationPlugin.scala75–114 selected original rule/recursor callbacks.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceAdtBeforeResolve(x *AdtPlugin,input *PProgram)(*PProgram,bool){
 if _,known:=sourceDefaultPluginFields(x);!known{return nil,false}
 // Original initial config null disables deactivated guard.
 o,known:=sourcePProgramFields(input);if !known{return nil,false}
 for rest:=o.extensions;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
  if _,isAdt:=sourcewriterlist.Head(rest).(*PAdt);isAdt{return nil,false}
 }
 // Original no matched ADT returns input directly; transformation
 // branch remains technical until actual ADT callbacks qualified.
 return input,true
}
func sourceAdtBeforeVerify(x *AdtPlugin,input *Program)(*Program,bool){
 if _,known:=sourceDefaultPluginFields(x);!known{return nil,false}
 o,known:=ScopedSourceProgramFieldsOf(input);if !known{return nil,false}
 for rest:=o.Extensions;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){
  if _,isAdt:=sourcewriterlist.Head(rest).(*Adt);isAdt{return nil,false}
 }
 return input,true
}
func sourceTerminationResolveRule(x *TerminationPlugin,n PNode,transformPredicateInstances func(*PDecreasesTuple)(*PDecreasesTuple,bool))(PNode,bool){
 owner,known:=sourceDefaultPluginFields(x);if !known||!sourcePNodeOwned(n){return nil,false}
 switch d:=n.(type){
 case *PDecreasesTuple:
  if _,known:=sourcePDecreasesFields(d);!known||transformPredicateInstances==nil{return nil,false}
  transformed,known:=transformPredicateInstances(d);if !known{return nil,false}
  if _,known:=sourcePDecreasesFields(transformed);!known{return nil,false}
  // Original independent append after actual transformed tuple.
  owner.decreases=sourcewriterlist.AppendOne[PDecreasesClause](owner.decreases,transformed)
  x.decreasesClauses=owner.decreases.Values()
  return transformed,true
 case PDecreasesClause:
  if _,known:=sourcePDecreasesFields(d);!known{return nil,false}
  owner.decreases=sourcewriterlist.AppendOne(owner.decreases,d)
  x.decreasesClauses=owner.decreases.Values()
  return d,true
 default:return n,true // original case d => d, not unmatched
 }
}
// The original recurseFunc partial function returns Seq[AnyRef] and
// deliberately includes the actual retained Method body Option. The
// Strategy's general nested product mapping/selection is separate.
func sourceTerminationResolveRecurse(n PNode)(sourcewriterlist.List[any],bool,bool){
 var no sourcewriterlist.List[any]
 if !sourcePNodeOwned(n){return no,false,false}
 switch p:=n.(type){
 case *PFunction:
  o,known:=sourcePFunctionFields(p);if !known{return no,false,false}
  return sourcewriterlist.Literal[any](o.pres,o.posts),true,true
 case *PMethod:
  o,known:=sourcePMethodFields(p);if !known{return no,false,false}
  return sourcewriterlist.Literal[any](o.pres,o.posts,o.body),true,true
 case PMember:
  if _,extends:=p.(PExtender);!extends{return sourcewriterlist.Nil[any](),true,true}
 }
 return no,false,true
}
func sourceTerminationPredicateRecurse(n PNode)(sourcewriterlist.List[any],bool,bool){
 var no sourcewriterlist.List[any]
 if !sourcePNodeOwned(n){return no,false,false}
 switch p:=n.(type){
 case *PUnfolding:
  if _,known:=sourceParserOpFields(p);!known{return no,false,false}
  return sourcewriterlist.Literal[any](p.exp),true,true
 case *PApplying:
  if _,known:=sourceParserOpFields(p);!known{return no,false,false}
  return sourcewriterlist.Literal[any](p.exp),true,true
 case *PCurPerm:
  if _,known:=sourceParserOpFields(p);!known{return no,false,false}
  return sourcewriterlist.Nil[any](),true,true
 }
 return no,false,true
}
