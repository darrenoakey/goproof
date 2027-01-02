// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ExpTransformer.scala227–242 and Expressions.scala240–245.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceTerminationFreshDeclPair struct{old,new *LocalVarDecl}
type sourceTerminationFreshDeclResult struct{mapping SourceDomainSeq[*sourceTerminationFreshDeclPair];expression Exp}
type sourceTerminationSanitizer func(Exp,scalachamp.Map[string,Exp],scalachamp.Set[string])(Exp,bool)
type sourceTerminationNamedReplacement struct{name string;replacement Exp}
func sourceTerminationSeqZip[A,B,C any](left SourceDomainSeq[A],right SourceDomainSeq[B],pair func(A,B)C)(SourceDomainSeq[C],bool){
 var no SourceDomainSeq[C]
 if !left.known()||!right.known()||pair==nil{return no,false}
 if left.list.Known(){
    if right.list.Known(){return SourceDomainSeqList(sourcewriterlist.ZipWith(left.list,right.list,pair)),true}
    r,k:=sourcewriterlist.ZipWithVector(left.list,right.vector,pair);return SourceDomainSeqList(r),k
 }
 var v []C
 if right.list.Known(){
    rest:=right.list
    for i:=0;i<left.vector.Len()&&!rest.IsEmpty();i++{a:=left.vector.At(i);b:=sourcewriterlist.Head(rest);rest=sourcewriterlist.DropOne(rest);v=append(v,pair(a,b))}
 }else{
    n:=left.vector.Len();if right.vector.Len()<n{n=right.vector.Len()}
    for i:=0;i<n;i++{v=append(v,pair(left.vector.At(i),right.vector.At(i)))}
 }
 r,k:=sourcewritervec.BuildFrom(left.vector,v);return SourceDomainSeqVector(r),k
}
func sourceTerminationSeqLength[A any](s SourceDomainSeq[A])int{
 if s.list.Known(){return s.list.Len()};return s.vector.Len()
}
func sourceTerminationInstantiate(exp Exp,vars SourceDomainSeq[*LocalVar],values SourceDomainSeq[Exp],sanitize sourceTerminationSanitizer)(Exp,bool){
 if !sourcePureFunctionNodeOwned(exp)||!vars.known()||!values.known()||sanitize==nil{return nil,false}
 // Original size assertion before map; technical mismatch is held.
 if sourceTerminationSeqLength(vars)!=sourceTerminationSeqLength(values){return nil,false}
 names,k:=sourceLibrarySeqMap(vars,func(v *LocalVar)(string,bool){if !sourcePureFunctionNodeOwned(v){return "",false};return v.Name(),true});if !k{return nil,false}
 pairs,k:=sourceTerminationSeqZip(names,values,func(name string,e Exp)*sourceTerminationNamedReplacement{return &sourceTerminationNamedReplacement{name,e}});if !k{return nil,false}
 keyOps,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false});if !k{return nil,false}
 ops,k:=scalachamp.NewMapOps(keyOps,func(a,b Exp)(bool,bool){return a==b,sourcePureFunctionNodeOwned(a)&&sourcePureFunctionNodeOwned(b)});if !k{return nil,false}
 var replacements scalachamp.Map[string,Exp]
 if pairs.IsEmpty(){replacements,k=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory);if !k{return nil,false}}else{
    builder,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return nil,false}
    if !sourceLibrarySeqForall(pairs,func(p *sourceTerminationNamedReplacement)bool{return p!=nil&&sourcePureFunctionNodeOwned(p.replacement)&&builder.Add(p.name,p.replacement)}){return nil,false}
    replacements=builder.Result()
 }
 // Original separate Set() argument after complete names map/zip/toMap.
 scope,k:=scalachamp.Empty(keyOps,scalachamp.SetFactory);if !k{return nil,false}
 return sanitize(exp,replacements,scope)
}
func sourceTerminationApplySubstitution(mapping SourceDomainSeq[*sourceTerminationFreshDeclPair],e Exp,sanitize sourceTerminationSanitizer)(Exp,bool){
 if !mapping.known(){return nil,false}
 // Original two independent complete maps, old decl.localVar then
 // new decl.localVar; second sequence widened without copying.
 vars,k:=sourceLibrarySeqMap(mapping,func(p *sourceTerminationFreshDeclPair)(*LocalVar,bool){if p==nil||p.old==nil||p.old.Self()!=p.old{return nil,false};v:=p.old.LocalVar();return v,sourcePureFunctionNodeOwned(v)});if !k{return nil,false}
 newVars,k:=sourceLibrarySeqMap(mapping,func(p *sourceTerminationFreshDeclPair)(*LocalVar,bool){if p==nil||p.new==nil||p.new.Self()!=p.new{return nil,false};v:=p.new.LocalVar();return v,sourcePureFunctionNodeOwned(v)});if !k{return nil,false}
 values,k:=sourceDomainCovariant[*LocalVar,Exp](newVars);if !k{return nil,false}
 return sourceTerminationInstantiate(e,vars,values,sanitize)
}
func sourceTerminationSubstituteFreshVars(b *ExpTransformerBase,vars SourceDomainSeq[*LocalVarDecl],e Exp,sanitize sourceTerminationSanitizer)(*sourceTerminationFreshDeclResult,bool){
 o,k:=sourceExpTransformerFields(b);if !k{return nil,false}
 t,k:=o.self.(*Trafo);if !k{return nil,false}
 // Original complete actual map, each old decl then uniqueName,
 // old type, second-list metadata and fresh LocalVarDecl then Tuple2.
 mapping,k:=sourceLibrarySeqMap(vars,func(old *LocalVarDecl)(*sourceTerminationFreshDeclPair,bool){
    if old==nil||old.Self()!=old{return nil,false}
    name,k:=sourceProgramManagerUniqueName(&t.ProgramManagerBase,old.Name());if !k{return nil,false}
    fresh:=NewLocalVarDecl(name,old.Typ(),old.Pos(),old.Info(),old.ErrT())
    return &sourceTerminationFreshDeclPair{old,fresh},true
 });if !k{return nil,false}
 transformed,k:=sourceTerminationApplySubstitution(mapping,e,sanitize);if !k{return nil,false}
 return &sourceTerminationFreshDeclResult{mapping,transformed},true
}
