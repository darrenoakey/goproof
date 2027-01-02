// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ParseAst.scala1636–1668 actual FastParser source PProgram List
// fields, independent strict collect/flatMap and source ctor copies.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
type sourcePProgramOwner struct{
 self *PProgram
 imported sourcewriterlist.List[*PProgram]
 members sourcewriterlist.List[PMember]
 localErrors sourcewriterlist.List[ParseReport]
 imports sourcewriterlist.List[*PImport]
 macros sourcewriterlist.List[*PDefine]
 domains sourcewriterlist.List[*PDomain]
 fields sourcewriterlist.List[*PFields]
 functions sourcewriterlist.List[*PFunction]
 predicates sourcewriterlist.List[*PPredicate]
 methods sourcewriterlist.List[*PMethod]
 extensions sourcewriterlist.List[PExtender]
 errors sourcewriterlist.List[ParseReport]
 strategyChildren sourcewriterlist.List[any]
 sourceOffsets *sourceProgramOffsets
}
func sourcePNodeOwned(n PNode)bool{
 v:=reflect.ValueOf(n)
 if !v.IsValid()||v.Kind()!=reflect.Pointer||v.IsNil(){return false}
 s,ok:=any(n).(interface{Self()any});if !ok{return false}
 w:=reflect.ValueOf(s.Self())
 return w.IsValid()&&w.Type()==v.Type()&&!w.IsNil()&&w.Pointer()==v.Pointer()
}
func sourcePProgramMarked(x *PProgram)bool{return x!=nil&&x.sourcePProgram!=nil}
func sourcePProgramGroup[A any](o *sourcePProgramOwner,from func(*sourcePProgramOwner)sourcewriterlist.List[A])sourcewriterlist.List[A]{
 // Original members.collect and separate imported.flatMap; source
 // actual selected type pattern yields the same member reference.
 own:=sourcewriterlist.Collect(o.members,func(m PMember)(A,bool){v,ok:=any(m).(A);return v,ok})
 imported,known:=sourcewriterlist.FlatMapSeq(o.imported,func(p *PProgram)(sourcewriterlist.List[A],sourcewritervec.SourceWriterEffectVector[A],bool){
    x,known:=sourcePProgramFields(p)
    if !known{return sourcewriterlist.List[A]{},sourcewritervec.SourceWriterEffectVector[A]{},false}
    return from(x),sourcewritervec.SourceWriterEffectVector[A]{},true
 })
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source imported PProgram collect"})}
 return sourcewriterlist.Concat(own,imported)
}
func newSourcePProgram(imported sourcewriterlist.List[*PProgram],members sourcewriterlist.List[PMember],pos Pos,localErrors sourcewriterlist.List[ParseReport],offsets []int,raw string,offsetOwners ...*sourceProgramOffsets)*PProgram{
 if !imported.Known()||!members.Known()||!localErrors.Known()||!sourcewriterlist.Forall(members,func(m PMember)bool{return sourcePNodeOwned(m)})||
    !sourcewriterlist.Forall(imported,func(p *PProgram)bool{_,known:=sourcePProgramFields(p);return known}){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram fields"})}
 offsetOwner:=sourceCanonicalProgramOffsetNil
 if len(offsetOwners)==1{offsetOwner=offsetOwners[0]}else if len(offsetOwners)!=0||offsets!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram offset owner"})}
 if !sourceProgramOffsetsMatch(offsetOwner,offsets){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram offsets"})}
 x:=&PProgram{imported:imported.Values(),members:members.Values(),localErrors:localErrors.Values(),offsets:offsets,rawProgram:raw}
 x.InitPNode(x,pos)
 o:=&sourcePProgramOwner{self:x,imported:imported,members:members,localErrors:localErrors,sourceOffsets:offsetOwner}
 // Original independent eager val sequence, not grouped single pass.
 o.imports=sourcePProgramGroup(o,func(p *sourcePProgramOwner)sourcewriterlist.List[*PImport]{return p.imports});x.imports=o.imports.Values()
 o.macros=sourcePProgramGroup(o,func(p *sourcePProgramOwner)sourcewriterlist.List[*PDefine]{return p.macros});x.macros=o.macros.Values()
 o.domains=sourcePProgramGroup(o,func(p *sourcePProgramOwner)sourcewriterlist.List[*PDomain]{return p.domains});x.domains=o.domains.Values()
 o.fields=sourcePProgramGroup(o,func(p *sourcePProgramOwner)sourcewriterlist.List[*PFields]{return p.fields});x.fields=o.fields.Values()
 o.functions=sourcePProgramGroup(o,func(p *sourcePProgramOwner)sourcewriterlist.List[*PFunction]{return p.functions});x.functions=o.functions.Values()
 o.predicates=sourcePProgramGroup(o,func(p *sourcePProgramOwner)sourcewriterlist.List[*PPredicate]{return p.predicates});x.predicates=o.predicates.Values()
 o.methods=sourcePProgramGroup(o,func(p *sourcePProgramOwner)sourcewriterlist.List[*PMethod]{return p.methods});x.methods=o.methods.Values()
 o.extensions=sourcePProgramGroup(o,func(p *sourcePProgramOwner)sourcewriterlist.List[PExtender]{return p.extensions});x.extensions=o.extensions.Values()
 errors,known:=sourcewriterlist.FlatMapSeq(imported,func(p *PProgram)(sourcewriterlist.List[ParseReport],sourcewritervec.SourceWriterEffectVector[ParseReport],bool){
    owner,known:=sourcePProgramFields(p)
    if !known{return sourcewriterlist.List[ParseReport]{},sourcewritervec.SourceWriterEffectVector[ParseReport]{},false}
    return owner.errors,sourcewritervec.SourceWriterEffectVector[ParseReport]{},true
 })
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram errors"})}
 o.errors=sourcewriterlist.Concat(localErrors,errors);x.errors=o.errors.Values()
 x.sourcePProgram=o
 if _,known:=sourcePProgramFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram owner"})}
 return x
}
func sourcePProgramFields(x *PProgram)(*sourcePProgramOwner,bool){
 if !sourcePProgramMarked(x)||!sourcePNodeOwned(x){return nil,false}
 o:=x.sourcePProgram
 if o.self!=x||!sourceProgramOffsetsMatch(o.sourceOffsets,x.offsets)||!sourceProgramListMatches(o.imported,x.imported)||!sourceProgramListMatches(o.members,x.members)||!sourceProgramListMatches(o.localErrors,x.localErrors)||
 !sourceProgramListMatches(o.imports,x.imports)||!sourceProgramListMatches(o.macros,x.macros)||!sourceProgramListMatches(o.domains,x.domains)||!sourceProgramListMatches(o.fields,x.fields)||
 !sourceProgramListMatches(o.functions,x.functions)||!sourceProgramListMatches(o.predicates,x.predicates)||!sourceProgramListMatches(o.methods,x.methods)||!sourceProgramListMatches(o.extensions,x.extensions)||!sourceProgramListMatches(o.errors,x.errors){return nil,false}
 return o,true
}
func sourcePProgramFilter(x *PProgram,f func(PMember)bool)*PProgram{
 o,known:=sourcePProgramFields(x);if !known||f==nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram filterMembers"})}
 imported:=sourcewriterlist.Map(o.imported,func(p *PProgram)*PProgram{return sourcePProgramFilter(p,f)})
 members:=sourcewriterlist.Filter(o.members,f)
 return newSourcePProgram(imported,members,x.Pos(),o.localErrors,x.offsets,x.rawProgram,o.sourceOffsets)
}
func sourcePProgramNewImported(x *PProgram,imported sourcewriterlist.List[*PProgram])*PProgram{
 o,known:=sourcePProgramFields(x);if !known||!imported.Known(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PProgram.newImported"})}
 if imported.IsEmpty(){return x}
 all:=sourcewriterlist.Concat(o.imported,imported)
 return newSourcePProgram(all,o.members,x.Pos(),o.localErrors,x.offsets,x.rawProgram,o.sourceOffsets)
}
func sourcePProgramError(err ParseReport)*PProgram{
 return newSourcePProgram(sourcewriterlist.Nil[*PProgram](),sourcewriterlist.Nil[PMember](),rt.T2[Position,Position](err.Pos(),err.Pos()),sourcewriterlist.Literal(err),nil,"")
}
