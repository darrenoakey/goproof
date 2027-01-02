// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala432–437 original topLevelConjuncts lazy List And and non-And Vector(other).
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec";"gobra-direct/viper/deps/sourcearrayseq")
type sourceTermTopLevelWitness struct{self *sourceTermTopLevelWitness;vectorModule func()bool;singletonVarargs func(Term)bool;arraySeqTag func(sourcearrayseq.ArraySeq[Term])(bool,bool);unsafeArray func(sourcearrayseq.ArraySeq[Term])bool;newArr1 func(int)bool;copyArray func(sourcearrayseq.ArraySeq[Term],int)bool;vector1Class,utilsModule func()bool}
type sourceTermTopLevelOwner struct{self Term;base *TermBase;w *sourceTermTopLevelWitness;terms sourceTermConjunctFamily}
type sourceTermConjunctFamily struct{list sourcewriterlist.List[Term];vector sourcewritervec.SourceWriterEffectVector[Term]}
func(f sourceTermConjunctFamily)known()bool{return f.list.Known()!=f.vector.Known()}
func(f sourceTermConjunctFamily)matches(raw []Term)bool{
 if !f.known(){return false}
 if f.list.Known(){if len(raw)!=f.list.Len(){return false};i:=0;return sourcewriterlist.Forall(f.list,func(t Term)bool{same:=sourcePathNonGlobalTermKnown(t)&&t==raw[i];i++;return same})}
 if len(raw)!=f.vector.Len(){return false};for i,t:=range raw{if t!=f.vector.At(i)||!sourceSelectedTermKnown(t){return false}};return true
}
func sourceTermTopLevel(t Term,w *sourceTermTopLevelWitness)(sourceTermConjunctFamily,bool){
 var no sourceTermConjunctFamily;var b *TermBase
 if w==nil||w.self!=w||w.vectorModule==nil||w.singletonVarargs==nil||w.arraySeqTag==nil||w.unsafeArray==nil||w.newArr1==nil||w.copyArray==nil||w.vector1Class==nil||!sourceSelectedTermKnown(t){return no,false}
 switch x:=t.(type){case *And:b=&x.TermBase;case *BuiltinEquals:b=&x.TermBase;case *TrueObjT:b=&x.TermBase;case *FalseObjT:b=&x.TermBase;case *Var:b=&x.TermBase;case *UnitObjT:b=&x.TermBase;default:return no,false}
 if b.Self()!=t{return no,false}
 _,k:=b.topLevelConjuncts.GetQualified(func()([]Term,bool){
  if and,isAnd:=t.(*And);isAnd{
   // Original actual And.subterms same original Lazy; strict retained
   // List.flatMap each actual child cached Seq and inner iterator.
   if !sourcePathAssumptionTermKnown(and)||w.utilsModule==nil{return nil,false}
   sub,k:=sourceSelectedSubterms(and,w.utilsModule);if !k{return nil,false}
   list,k:=sourcewriterlist.FlatMapSeqIteratorQualified(sub,func(child Term)(sourcewriterlist.List[Term],sourcewritervec.SourceWriterEffectVector[Term],bool){
    result,k:=sourceTermTopLevel(child,w);return result.list,result.vector,k&&result.known()
   });if !k{return nil,false}
   b.sourceTopLevel=&sourceTermTopLevelOwner{self:t,base:b,w:w,terms:sourceTermConjunctFamily{list:list}}
   return list.Values(),true
  }
  // Original actual Vector companion receiver then single retained
  // non-And term as varargs. Selected logical Vector1 owner.
  if !w.vectorModule(){return nil,false}
  array,k:=sourcearrayseq.WrapSourceRefOne(t,w.singletonVarargs);if !k{return nil,false}
  result,k:=sourcewritervec.SourceVectorFromRefArrayOne(array,w.arraySeqTag,w.unsafeArray,w.newArr1,w.copyArray,w.vector1Class);if !k{return nil,false}
  b.sourceTopLevel=&sourceTermTopLevelOwner{self:t,base:b,w:w,terms:sourceTermConjunctFamily{vector:result}}
  return result.Values(),true
 },func(raw []Term)bool{
  o:=b.sourceTopLevel;return o!=nil&&o.self==t&&o.base==b&&o.w==w&&o.terms.matches(raw)&&sourceTopLevelConjunctShape(t,o.terms)
 });if !k{return no,false};return b.sourceTopLevel.terms,true
}

func sourceTopLevelConjunctShape(t Term,f sourceTermConjunctFamily)bool{
 if _,k:=t.(*And);k{return f.list.Known()&&!f.list.IsEmpty()}
 return f.vector.Known()&&f.vector.Len()==1&&f.vector.At(0)==t
}
