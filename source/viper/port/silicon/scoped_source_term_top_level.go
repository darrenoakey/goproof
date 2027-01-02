// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala432–437 original topLevelConjuncts lazy non-And Vector(other).
package silicon
import "gobra-direct/viper/deps/sourcewritervec"
type sourceTermTopLevelWitness struct{self *sourceTermTopLevelWitness;vectorModule func()bool;singletonVarargs func(Term)bool}
type sourceTermTopLevelOwner struct{self Term;base *TermBase;w *sourceTermTopLevelWitness;terms sourcewritervec.SourceWriterEffectVector[Term]}
func sourceTermTopLevel(t Term,w *sourceTermTopLevelWitness)(sourcewritervec.SourceWriterEffectVector[Term],bool){
 var no sourcewritervec.SourceWriterEffectVector[Term];var b *TermBase
 if w==nil||w.self!=w||w.vectorModule==nil||w.singletonVarargs==nil||!sourceSelectedTermKnown(t){return no,false}
 switch x:=t.(type){case *BuiltinEquals:b=&x.TermBase;case *TrueObjT:b=&x.TermBase;case *FalseObjT:b=&x.TermBase;case *Var:b=&x.TermBase;case *UnitObjT:b=&x.TermBase;default:return no,false}
 if b.Self()!=t{return no,false}
 _,k:=b.topLevelConjuncts.GetQualified(func()([]Term,bool){
  // Original actual Vector companion receiver then single retained
  // non-And term as varargs. Selected logical Vector1 owner.
  if !w.vectorModule()||!w.singletonVarargs(t){return nil,false}
  result,k:=sourcewritervec.AppendOne(sourcewritervec.EmptySourceVector[Term](),t);if !k{return nil,false}
  b.sourceTopLevel=&sourceTermTopLevelOwner{self:t,base:b,w:w,terms:result}
  return result.Values(),true
 },func(raw []Term)bool{
  o:=b.sourceTopLevel;return o!=nil&&o.self==t&&o.base==b&&o.w==w&&o.terms.Known()&&o.terms.Len()==1&&len(raw)==1&&raw[0]==t&&o.terms.At(0)==t
 });if !k{return no,false};return b.sourceTopLevel.terms,true
}
