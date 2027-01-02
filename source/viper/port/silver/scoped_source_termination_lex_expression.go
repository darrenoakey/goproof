// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original DecreasesCheck.scala125–169 actual recursive tuple check.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceTerminationSeqEmpty[A any](v SourceDomainSeq[A])(bool,bool){
 if !v.known(){return false,false}
 if v.list.Known(){return v.list.IsEmpty(),true};return v.vector.Len()==0,true
}
func sourceTerminationSeqHead[A any](v SourceDomainSeq[A])(A,bool){
 var no A;empty,k:=sourceTerminationSeqEmpty(v);if !k||empty{return no,false}
 if v.list.Known(){return sourcewriterlist.Head(v.list),true};return v.vector.At(0),true
}
func sourceTerminationSeqLast[A any](v SourceDomainSeq[A])(A,bool){
 var no A;empty,k:=sourceTerminationSeqEmpty(v);if !k||empty{return no,false}
 if v.list.Known(){return sourcewriterlist.LastNonEmpty(v.list)}
 return v.vector.At(v.vector.Len()-1),true
}
func sourceTerminationSeqTail[A any](v SourceDomainSeq[A])(SourceDomainSeq[A],bool){
 var no SourceDomainSeq[A];empty,k:=sourceTerminationSeqEmpty(v);if !k||empty{return no,false}
 if v.list.Known(){return SourceDomainSeqList(sourcewriterlist.DropOne(v.list)),true}
 tail,k:=sourcewritervec.Tail(v.vector);return SourceDomainSeqVector(tail),k
}
func sourceTerminationTypeMap2(a,b *ScopedSourceTypeBinding)(ScopedSourceDomainTypeMapN,bool){
 var no ScopedSourceDomainTypeMapN
 if !a.known()||!b.known(){return no,false}
 // Original immutable.Map factory accepts actual two supplied pair
 // arguments; same original builder and duplicate key law.
 builder,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return no,false}
 if !builder.Add(a.key,a.value)||!builder.Add(b.key,b.value){return no,false}
 return sourceDomainTypeMapNResult(builder.Result())
}
func sourceTerminationExpSubtype(a,b Exp)(bool,bool){
 if !sourcePureFunctionNodeOwned(a)||!sourcePureFunctionNodeOwned(b){return false,false}
 left:=a.Typ();right:=b.Typ()
 return sourceSingletonDomainSubtype(left,right)
}
func sourceTerminationLexExpression(base *DecreasesCheckBase,biggerTuple,smallerTuple SourceDomainSeq[Exp],factory *ReasonTrafoFactory)(Exp,bool){
 setup,k:=sourceNewTerminationLexSetup(base,factory);if !k{return nil,false}
 var createExp func(SourceDomainSeq[Exp],SourceDomainSeq[Exp])(Exp,bool)
 createExp=func(bTuple,sTuple SourceDomainSeq[Exp])(Exp,bool){
   smallEmpty,k:=sourceTerminationSeqEmpty(sTuple);if !k{return nil,false}
   if smallEmpty{return NewFalseLit(NoPosition,NoInfo,setup.decreases),true}
   bigEmpty,k:=sourceTerminationSeqEmpty(bTuple);if !k{return nil,false}
   if bigEmpty{return NewTrueLit(NoPosition,NoInfo,setup.simple),true}
   bigger,k:=sourceTerminationSeqHead(bTuple);if !k{return nil,false}
   smaller,k:=sourceTerminationSeqHead(sTuple);if !k{return nil,false}
   same,k:=sourceTerminationExpSubtype(bigger,smaller);if !k{return nil,false}
   if !same{same,k=sourceTerminationExpSubtype(smaller,bigger);if !k{return nil,false}}
   if !same{return NewFalseLit(NoPosition,NoInfo,setup.decreases),true}
   o,k:=sourceDecreasesCheckFields(base);if !k||o.decreasingFunc.IsEmpty(){return nil,false}
   decreasing:=o.decreasingFunc.Get()
   decArgs:=sourcewriterlist.Literal[Exp](smaller,bigger)
   first,k:=sourceTerminationSeqHead(setup.decreasingVars);if !k{return nil,false}
   a:=NewScopedSourceTypeBinding(first,smaller.Typ())
   last,k:=sourceTerminationSeqLast(setup.decreasingVars);if !k{return nil,false}
   b:=NewScopedSourceTypeBinding(last,bigger.Typ())
   decMap,k:=sourceTerminationTypeMap2(a,b);if !k{return nil,false}
   dec,k:=ScopedSourceDomainAppMapNApply(decreasing,SourceDomainSeqList(decArgs),decMap,NoPosition,NoInfo,setup.decreases);if !k{return nil,false}
   o,k=sourceDecreasesCheckFields(base);if !k||o.boundedFunc.IsEmpty(){return nil,false}
   bounded:=o.boundedFunc.Get()
   boundArgs:=sourcewriterlist.Literal[Exp](bigger)
   key,k:=sourceTerminationSeqHead(setup.boundedVars);if !k{return nil,false}
   c:=NewScopedSourceTypeBinding(key,bigger.Typ())
   key,k=sourceTerminationSeqLast(setup.decreasingVars);if !k{return nil,false}
   d:=NewScopedSourceTypeBinding(key,bigger.Typ())
   boundMap,k:=sourceTerminationListMap2(c,d);if !k{return nil,false}
   bound,k:=sourceNewTerminationListMapApp(bounded,boundArgs,boundMap,NoPosition,NoInfo,setup.bound);if !k{return nil,false}
   andPart:=NewAnd(dec,bound,smaller.Pos(),smaller.Info(),setup.simple)
   eq:=NewEqCmp(smaller,bigger,smaller.Pos(),smaller.Info(),setup.decreases)
   bt,k:=sourceTerminationSeqTail(bTuple);if !k{return nil,false}
   st,k:=sourceTerminationSeqTail(sTuple);if !k{return nil,false}
   next,k:=createExp(bt,st);if !k{return nil,false}
   nextPart:=NewAnd(eq,next,eq.Pos(),eq.Info(),setup.simple)
   return NewOr(andPart,nextPart,smaller.Pos(),smaller.Info(),setup.simple),true
 }
 return createExp(biggerTuple,smallerTuple)
}
