// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Strategy.scala399–447 selected TopDown actual Option/Tuple2/
// List receiver recursion, unchanged primary PNode withChildren.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceTerminationRewriteOption[A any](s *sourcePNodeSlim,c *sourcePNodeSlimContext,o sourceoption.Option[A])(any,bool){
 if !o.Known(){return nil,false}
 if o.IsEmpty(){return o,true}
 // Original Some(value) recursive demand before fresh Some.
 next,known:=s.rewriteTerminationSlot(o.Get(),c);if !known{return nil,false}
 v,ok:=next.(A);if !ok{return nil,false}
 return sourceoption.Some(v),true
}
func sourceTerminationRewritePair[T,D any](s *sourcePNodeSlim,c *sourcePNodeSlimContext,p *sourcePDelimitedPair[T,D])(*sourcePDelimitedPair[T,D],bool){
 if p==nil{return nil,false}
 excluded,known:=s.noRecursion.contains(p);if !known{return nil,false};if excluded{return p,true}
 delimiter,known:=s.rewriteTerminationSlot(p.delimiter,c);if !known{return nil,false}
 d,ok:=delimiter.(D);if !ok{return nil,false}
 term,known:=s.rewriteTerminationSlot(p.term,c);if !known{return nil,false}
 t,ok:=term.(T);if !ok{return nil,false}
 return &sourcePDelimitedPair[T,D]{delimiter:d,term:t},true
}
func(s *sourcePNodeSlim)rewriteTerminationSlot(v any,c *sourcePNodeSlimContext)(any,bool){
 if s==nil||s.noRecursion==nil||c==nil||c.strategy!=s{return nil,false}
 // PNode path performs its own first original contains per entry.
 if n,ok:=v.(PNode);ok{return s.visit(n,c)}
 excluded,known:=s.noRecursion.contains(v);if !known{return nil,false};if excluded{return v,true}
 switch x:=v.(type){
 case sourceoption.Option[PStmt]:return sourceTerminationRewriteOption(s,c,x)
 case sourceoption.Option[*sourcePCallAnnotation]:if !x.Known()||!x.IsEmpty(){return nil,false};return x,true
 case sourceoption.Option[*PSpecification]:return sourceTerminationRewriteOption(s,c,x)
 case sourceoption.Option[PExp]:return sourceTerminationRewriteOption(s,c,x)
 case sourceoption.Option[*ND[rt.Option[*PReserved]]]:return sourceTerminationRewriteOption(s,c,x)
 case sourceoption.Option[*PReserved]:return sourceTerminationRewriteOption(s,c,x)
 case sourceoption.Option[*sourcePDecreasesCondition]:return sourceTerminationRewriteOption(s,c,x)
 case sourceoption.Option[*PSeqn]:return sourceTerminationRewriteOption(s,c,x)
 case sourceoption.Option[*PMethodReturns]:return sourceTerminationRewriteOption(s,c,x)
 case *sourcePDecreasesCondition:
  if x==nil{return nil,false}
  kw,known:=s.rewriteTerminationSlot(x.keyword,c);if !known{return nil,false}
  k,ok:=kw.(*PReserved);if !ok{return nil,false}
  exp,known:=s.rewriteTerminationSlot(x.exp,c);if !known{return nil,false}
  e,ok:=exp.(PExp);if !ok{return nil,false}
  return &sourcePDecreasesCondition{keyword:k,exp:e},true
 case sourcewriterlist.List[*sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]]]:
  return sourcewriterlist.MapQualified(x,func(p *sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]])(*sourcePDelimitedPair[PStmt,*ND[rt.Option[*PReserved]]],bool){return sourceTerminationRewritePair(s,c,p)})
 case sourcewriterlist.List[*sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]]]:
  return sourcewriterlist.MapQualified(x,func(p *sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]])(*sourcePDelimitedPair[*PSpecification,*ND[rt.Option[*PReserved]]],bool){return sourceTerminationRewritePair(s,c,p)})
 case sourcewriterlist.List[*sourcePDelimitedPair[PExp,*PReserved]]:
  return sourcewriterlist.MapQualified(x,func(p *sourcePDelimitedPair[PExp,*PReserved])(*sourcePDelimitedPair[PExp,*PReserved],bool){return sourceTerminationRewritePair(s,c,p)})
 case *ND[rt.Option[*PReserved]]:
  // Actual ND is not a Rewritable/PNode, Tuple or Iterable. Original
  // default value retains same wrapper without recursing into Option.
  if !sourceParserNDKnown(x){return nil,false};return x,true
 case PReservedString:return x,true
 case string:return x,true
 }
 return nil,false
}
func sourceTerminationRewriteSelectedUnchanged(s *sourcePNodeSlim,n PNode,c *sourcePNodeSlimContext)(PNode,bool){
 // Actual lifted None.fold allow-all; strict children map completes
 // before independently repeated lazy Children and structural equality.
 children,known:=sourceTerminationStrategyChildren(n);if !known{return nil,false}
 mapped,known:=sourcewriterlist.MapQualified(children,func(v any)(any,bool){return s.rewriteTerminationSlot(v,c)});if !known{return nil,false}
 original,known:=sourceTerminationStrategyChildren(n);if !known{return nil,false}
 same,known:=sourcewriterlist.Equal(original,mapped,sourceTerminationStrategySlotEqual)
 if !known{return nil,false}
 if !same{return sourceTerminationChangedSpecConstructor(n,mapped)}
 return n,true
}
