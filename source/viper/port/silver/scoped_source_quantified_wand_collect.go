// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original QuantifiedPermissions.quantifiedMagicWands: inherited
// Node Iterable.collect (actual Node.iterator builds Queue first),
// complete Seq result toSet, then independent Set.flatten.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceQPWandHash(w *MagicWand)(uint32,bool){if !sourcePermissionNodeProductAdmitted(w){return 0,false};return ScopedSourceFunctionChildHash(w)}
func sourceQPWandEqual(a,b *MagicWand)(bool,bool){return sourcePermissionNodeProductEqual(a,b)}
func sourceQPWandSeqHash(s SourceDomainSeq[*MagicWand])(uint32,bool){return sourceChopperDomainSeqHash(s,sourceQPWandHash)}
func sourceQPWandSeqSame(a,b SourceDomainSeq[*MagicWand])(bool,bool){
 if !a.known()||!b.known(){return false,false}
 if a.list.Known()&&b.list.Known(){return sourcewriterlist.Same(a.list,b.list)}
 if a.vector.Known()&&b.vector.Known(){return sourcewritervec.Same(a.vector,b.vector)}
 return false,true
}
func sourceQPWandSeqEqual(a,b SourceDomainSeq[*MagicWand])(bool,bool){
 if !a.known()||!b.known(){return false,false}
 if a.list.Known()&&b.list.Known(){return sourcewriterlist.Equal(a.list,b.list,sourceQPWandEqual)}
 if a.vector.Known()&&b.vector.Known(){return scopedSourceMethodCallVectorEqual(a.vector,b.vector,sourceQPWandEqual)}
 // Original mixed immutable Seq sameElements, actual iterators.
 ka:=sourceTerminationSeqKnownSize(a);if ka!=-1{kb:=sourceTerminationSeqKnownSize(b);if kb!=-1{if ka!=kb{return false,true};if ka==0{return true,true}}}
 l,k:=sourceOpenDomainSeqIterator(a);if !k{return false,false};r,k:=sourceOpenDomainSeqIterator(b);if !k{return false,false}
 for{more,k:=l.hasNext();if !k{return false,false};if !more{right,k:=r.hasNext();return !right,k};more,k=r.hasNext();if !k||!more{return false,k};x,k:=l.next();if !k{return false,false};y,k:=r.next();if !k{return false,false};same,k:=sourceQPWandEqual(x,y);if !k||!same{return same,k}}
}
func sourceQPWandTriggerStructures(q QuantifiedExp,structure func(*MagicWand)(*MagicWand,bool))(SourceDomainSeq[*MagicWand],bool){
 var no SourceDomainSeq[*MagicWand]
 triggers,k:=sourceQuantifiedFieldsTriggerSeq(q);if !k{return no,false}
 terms,k:=sourceSiliconQPStrictFlatMap(triggers,sourcePrettyTriggerTerms);if !k{return no,false}
 f:=func(e Exp)(*MagicWand,bool,bool){w,matched:=e.(*MagicWand);if !matched{return nil,false,true};if !sourcePermissionNodeProductAdmitted(w){return nil,false,false};r,k:=structure(w);return r,true,k&&sourcePermissionNodeProductAdmitted(r)}
 if terms.list.Known(){result,k:=sourcewriterlist.CollectQualified(terms.list,f);return SourceDomainSeqList(result),k}
 result,k:=sourcewritervec.CollectFittingVectorIterator(terms.vector,f);return SourceDomainSeqVector(result),k
}
func ScopedSourceSiliconQuantifiedWands(root Node,p *Program,sourceStructure func(*MagicWand,*Program)(*MagicWand,bool))(scalachamp.Set[*MagicWand],bool){
 var no scalachamp.Set[*MagicWand]
 if _,k:=ScopedSourceProgramFieldsOf(p);!k||sourceStructure==nil{return no,false}
 structure:=func(w *MagicWand)(*MagicWand,bool){return sourceStructure(w,p)} // actual source structure callback, no native fallback
 // Original View.Collect has unknown size: List.from demands actual
 // Node.iterator (complete Queue) and seek/applyOrElse, before result.
 it,k:=sourceProgramIterator(root);if !k{return no,false}
 groups,k:=sourcewriterlist.FromIteratorQualified(func()(SourceDomainSeq[*MagicWand],bool,bool){
  var empty SourceDomainSeq[*MagicWand]
  for{n,more,k:=it.next();if !k||!more{return empty,false,k}
   switch x:=n.(type){
   case *Forall:
    m,k:=sourceQuantifiedPermissionMatch(x);if !k{return empty,false,false};if m.IsDefined(){if w,yes:=m.Get().access.(*MagicWand);yes{r,k:=structure(w);if !k||!sourcePermissionNodeProductAdmitted(r){return empty,false,false};return SourceDomainSeqList(sourcewriterlist.Literal(r)),true,true}}
    seq,k:=sourceQPWandTriggerStructures(x,structure);return seq,k,k
   case *Exists:seq,k:=sourceQPWandTriggerStructures(x,structure);return seq,k,k
   }
  }
 });if !k{return no,false}
 // Original complete List then toSet. Logical canonical empty at
 // knownSize0, positive immutable Set builder and actual List iterator.
 seqKeys,k:=scalachamp.NewOps(sourceQPWandSeqHash,sourceQPWandSeqEqual,sourceQPWandSeqSame);if !k{return no,false}
 var grouped scalachamp.Set[SourceDomainSeq[*MagicWand]]
 if groups.IsEmpty(){grouped,k=scalachamp.Empty(seqKeys,scalachamp.SetFactory);if !k{return no,false}}else{
  b,k:=scalachamp.NewBuilder(seqKeys,scalachamp.SetFactory);if !k{return no,false}
  cursor,k:=sourcewriterlist.NewSourceListIterator(groups);if !k{return no,false}
  for{more,k:=cursor.HasNext();if !k{return no,false};if !more{break};v,k:=cursor.Next();if !k||!b.Add(v){return no,false}}
  grouped=b.Result()
 }
 keys,k:=scalachamp.NewOps(sourceQPWandHash,sourceQPWandEqual,func(a,b *MagicWand)(bool,bool){return a==b,sourcePermissionNodeProductAdmitted(a)&&sourcePermissionNodeProductAdmitted(b)});if !k{return no,false}
 // Original independent Set.flatten via inherited generic EmptySet
 // or strict positive source factory before outer iterator.
 if grouped.Factory()==scalachamp.SetFactory&&grouped.Len()==0{return scalachamp.Empty(keys,scalachamp.SetFactory)}
 b,k:=scalachamp.NewBuilder(keys,grouped.Factory());if !k{return no,false}
 outer,k:=scalachamp.NewSourceSetIterator(grouped);if !k{return no,false}
 for{more,k:=outer.HasNext();if !k{return no,false};if !more{return b.Result(),true};v,k:=outer.Next();if !k{return no,false};inner,k:=sourceOpenDomainSeqIterator(v);if !k{return no,false}
  for{has,k:=inner.hasNext();if !k{return no,false};if !has{break};w,k:=inner.next();if !k||!b.Add(w){return no,false}}
 }
}
