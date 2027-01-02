// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Program.scala Method primary/retained scope declarations.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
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
