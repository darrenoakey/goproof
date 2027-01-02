// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Program.scala Method primary/retained scope declarations.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func ScopedSourceSiliconMethodFormalList(m *Method,args bool)(sourcewriterlist.List[*LocalVarDecl],bool){
 o,k:=sourceProgramMethodCallFields(m);if !k{return sourcewriterlist.List[*LocalVarDecl]{},false}
 if args{return ScopedSourceSiliconDomainSeqList(o.args)}
 return ScopedSourceSiliconDomainSeqList(o.returns)
}
func ScopedSourceSiliconMethodScopedLocalList(m *Method)(sourcewriterlist.List[*LocalVarDecl],bool){
 var no sourcewriterlist.List[*LocalVarDecl]
 s,k:=sourceProgramScopeDeclarations(m);if !k{return no,false}
 xs,k:=ScopedSourceSiliconDomainSeqList(s);if !k{return no,false}
 return sourcewriterlist.CollectQualified(xs,func(d Declaration)(*LocalVarDecl,bool,bool){
  if !sourceProgramDeclarationKnown(d){return nil,false,false}
  x,matched:=d.(*LocalVarDecl);return x,matched,true
 })
}

func ScopedSourceSiliconMethodFormalVector(m *Method,args bool)(sourcewritervec.SourceWriterEffectVector[*LocalVarDecl],bool){
 o,k:=sourceProgramMethodCallFields(m);if !k{return sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]{},false}
 if args{return ScopedSourceSiliconDomainSeqVector(o.args)}
 return ScopedSourceSiliconDomainSeqVector(o.returns)
}
func ScopedSourceSiliconMethodScopedLocalVector(m *Method)(sourcewritervec.SourceWriterEffectVector[*LocalVarDecl],bool){
 var no sourcewritervec.SourceWriterEffectVector[*LocalVarDecl]
 s,k:=sourceProgramScopeDeclarations(m);if !k{return no,false}
 xs,k:=ScopedSourceSiliconDomainSeqVector(s);if !k{return no,false}
 return sourcewritervec.CollectFittingVectorIterator(xs,func(d Declaration)(*LocalVarDecl,bool,bool){
  if !sourceProgramDeclarationKnown(d){return nil,false,false};x,matched:=d.(*LocalVarDecl);return x,matched,true
 })
}

func ScopedSourceSiliconMethodFormalFamily(m *Method,args bool)(SourceDomainSeq[*LocalVarDecl],bool){
 o,k:=sourceProgramMethodCallFields(m);if !k{return SourceDomainSeq[*LocalVarDecl]{},false};if args{return o.args,true};return o.returns,true
}
