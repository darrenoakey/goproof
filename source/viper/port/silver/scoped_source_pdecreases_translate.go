// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPASTExtension.scala40–63 and Translator782–794
// selected source decreases tuple/wildcard translation.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceLiftTranslatorPosition(n PNode)(*SourcePosition,bool){
 if !sourcePNodeOwned(n){return nil,false}
 if _,ok:=n.Pos().F1.(*FilePosition);ok{
  if _,ok:=n.Pos().F2.(*FilePosition);!ok{return nil,false}
  begin,ok:=n.Pos().F1.(*FilePosition);if !ok||begin==nil{return nil,false}
  end,ok:=n.Pos().F2.(*FilePosition);if !ok||end==nil{return nil,false}
  // Original SourcePosition first file then fresh start/end line-column
  // objects, then actual companion Some(end) and eager members List.
  file:=begin.File()
  start:=NewLineColumnPosition(begin.Line(),begin.Column())
  finish:=NewLineColumnPosition(end.Line(),end.Column())
  return newSourceDiagnosticPosition(file,start,sourceoption.Some[HasLineColumn](finish))
 }
 return newSourceDiagnosticPosition(nil,NewLineColumnPosition(0,0),sourceoption.None[HasLineColumn]())
}
func sourceTranslatePDecreasesCondition(t *Translator,o *sourcePDecreasesOwner)(sourceoption.Option[Exp],bool){
 if !o.condition.Known(){return sourceoption.Option[Exp]{},false}
 // Original independent condition.map(_._2) then map(t.exp).
 parsed:=sourceoption.None[PExp]()
 if o.condition.IsDefined(){parsed=sourceoption.Some(o.condition.Get().exp)}
 if parsed.IsEmpty(){return sourceoption.None[Exp](),true}
 exp:=t.Exp(parsed.Get());if !sourcePureFunctionNodeOwned(exp){return sourceoption.Option[Exp]{},false}
 return sourceoption.Some(exp),true
}
func sourceTranslatePDecreases(t *Translator,d PDecreasesClause)(Exp,bool){
 o,known:=sourcePDecreasesFields(d);if !known{return nil,false}
 switch d.(type){
 case *PDecreasesTuple:
  tuple,known:=sourcePDelimitedToSeq(o.tuple);if !known{return nil,false}
  translated,known:=sourcewriterlist.MapQualified(tuple,func(e PExp)(Exp,bool){v:=t.Exp(e);return v,sourcePureFunctionNodeOwned(v)});if !known{return nil,false}
  cond,known:=sourceTranslatePDecreasesCondition(t,o);if !known{return nil,false}
  pos,known:=sourceLiftTranslatorPosition(d);if !known{return nil,false}
  return NewScopedSourceDecreasesTuple(SourceDomainSeqList(translated),cond,pos,NoInfo,NoTrafos)
 case *PDecreasesWildcard:
  cond,known:=sourceTranslatePDecreasesCondition(t,o);if !known{return nil,false}
  pos,known:=sourceLiftTranslatorPosition(d);if !known{return nil,false}
  return NewScopedSourceDecreasesWildcard(cond,pos,NoInfo,NoTrafos)
 case *PDecreasesStar:
  pos,known:=sourceLiftTranslatorPosition(d);if !known{return nil,false}
  return NewScopedSourceDecreasesStar(pos,NoInfo,NoTrafos)
 }
 return nil,false
}
