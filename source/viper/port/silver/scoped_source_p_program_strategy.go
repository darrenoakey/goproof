// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Rewritable.scala40–45 actual source PProgram primary
// productIterator.toSeq and selected Strategy TopDown unchanged path.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourcePProgramStrategyChildren(p *PProgram)(sourcewriterlist.List[any],bool){
 var no sourcewriterlist.List[any]
 o,known:=sourcePProgramFields(p);if !known{return no,false}
 b:=&p.RewritableBase
 _,known=b.children.GetQualified(func()([]any,bool){
  // Original product iterator primary fields imported then members;
  // immutable Seq.from of an iterator uses actual List builder.
  i:=0
  list,known:=sourcewriterlist.FromIteratorQualified(func()(any,bool,bool){
   switch i{case 0:i++;return o.imported,true,true;case 1:i++;return o.members,true,true};return nil,false,true
  });if !known{return nil,false}
  o.strategyChildren=list
  return p.ProductElements(),true
 },func(raw []any)bool{
  if !o.strategyChildren.Known()||o.strategyChildren.Len()!=2||len(raw)!=2{return false}
  imported,ok:=raw[0].([]*PProgram);if !ok||!sourceProgramListMatches(o.imported,imported){return false}
  members,ok:=raw[1].([]PMember);if !ok||!sourceProgramListMatches(o.members,members){return false}
  a,ok:=sourcewriterlist.Head(o.strategyChildren).(sourcewriterlist.List[*PProgram]);if !ok{return false}
  same,known:=sourcewriterlist.Same(a,o.imported);if !known||!same{return false}
  b,ok:=sourcewriterlist.Head(sourcewriterlist.DropOne(o.strategyChildren)).(sourcewriterlist.List[PMember]);if !ok{return false}
  same,known=sourcewriterlist.Same(b,o.members);return known&&same
 })
 if !known{return no,false};return o.strategyChildren,true
}
// Original children.map each allowed root field, followed by independent
// withChildren re-demand and structural equality. Changed root requires
// exact HasExtraValList/constructor/copy protocol, deliberately held.
func sourceRewritePProgramUnchanged(p *PProgram,contains func(any)(bool,bool),rewrite func(PNode)(PNode,bool),equal func(PNode,PNode)(bool,bool))(*PProgram,bool){
 if contains==nil||rewrite==nil||equal==nil{return nil,false}
 children,known:=sourcePProgramStrategyChildren(p);if !known{return nil,false}
 mapped,known:=sourcewriterlist.MapQualified(children,func(slot any)(any,bool){
  // Original rewriteTopDown(collection) noRecursion.contains before its Iterable.map.
  excluded,known:=contains(slot);if !known{return nil,false};if excluded{return slot,true}
  switch v:=slot.(type){
  case sourcewriterlist.List[*PProgram]:
   return sourcewriterlist.MapQualified(v,func(x *PProgram)(*PProgram,bool){n,known:=rewrite(x);if !known{return nil,false};r,ok:=n.(*PProgram);if !ok{return nil,false};_,known=sourcePProgramFields(r);return r,known})
  case sourcewriterlist.List[PMember]:
   return sourcewriterlist.MapQualified(v,func(x PMember)(PMember,bool){n,known:=rewrite(x);if !known{return nil,false};r,ok:=n.(PMember);return r,ok&&sourcePNodeOwned(r)})
  default:return nil,false
  }
 });if !known{return nil,false}
 original,known:=sourcePProgramStrategyChildren(p);if !known{return nil,false}
 same,known:=sourcewriterlist.Equal(original,mapped,func(a,b any)(bool,bool){
  switch x:=a.(type){
  case sourcewriterlist.List[*PProgram]:
   y,ok:=b.(sourcewriterlist.List[*PProgram]);if !ok{return false,false}
   return sourcewriterlist.Equal(x,y,func(u,v *PProgram)(bool,bool){return equal(u,v)})
  case sourcewriterlist.List[PMember]:
   y,ok:=b.(sourcewriterlist.List[PMember]);if !ok{return false,false}
   return sourcewriterlist.Equal(x,y,func(u,v PMember)(bool,bool){return equal(u,v)})
  default:return false,false
  }
 });if !known{return nil,false}
 if !same{return sourceTerminationChangedPProgramConstructor(p,mapped)}
 return p,true
}
