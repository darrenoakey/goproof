// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala39–69 actual PProgram declarations source Lists
// before the independent ImpureAssumeRewriter result/check suffix.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
type sourceTranslatorDeclarations struct{
 domains sourcewriterlist.List[*PDomain]
 fields sourcewriterlist.List[*PFields]
 functions sourcewriterlist.List[*PFunction]
 predicates sourcewriterlist.List[*PPredicate]
 methods sourcewriterlist.List[*PMethod]
 extensions sourcewriterlist.List[PExtender]
}
func sourceTranslatorDeclarationLists(p *PProgram)(*sourceTranslatorDeclarations,bool){
 o,known:=sourcePProgramFields(p);if !known{return nil,false}
 // Actual fresh Tuple6 after all six direct getters.
 return &sourceTranslatorDeclarations{o.domains,o.fields,o.functions,o.predicates,o.methods,o.extensions},true
}
func(x *Translator)sourceTranslatorSignatures(f *sourceTranslatorDeclarations)bool{
 if f==nil{return false}
 f.domains.Each(func(d *PDomain){x.translateMemberSignature(d)})
 f.extensions.Each(x.translateMemberSignature2)
 // Original completes flatMap of every Domain's funcs before any
 // domain function signature callback, not nested per-domain foreach.
 funcs,known:=sourcewriterlist.FlatMapSeq(f.domains,func(d *PDomain)(sourcewriterlist.List[*PDomainFunction],sourcewritervec.SourceWriterEffectVector[*PDomainFunction],bool){
    values,known:=sourcePDomainFuncs(d)
    return values,sourcewritervec.SourceWriterEffectVector[*PDomainFunction]{},known
 })
 if !known{return false}
 funcs.Each(func(d *PDomainFunction){x.translateMemberSignature(d)})
 a,known:=sourcewriterlist.CovariantView[*PFields,PMember](f.fields);if !known{return false}
 b,known:=sourcewriterlist.CovariantView[*PFunction,PMember](f.functions);if !known{return false}
 members:=sourcewriterlist.Concat(a,b)
 c,known:=sourcewriterlist.CovariantView[*PPredicate,PMember](f.predicates);if !known{return false}
 members=sourcewriterlist.Concat(members,c)
 d,known:=sourcewriterlist.CovariantView[*PMethod,PMember](f.methods);if !known{return false}
 members=sourcewriterlist.Concat(members,d)
 members.Each(x.translateMemberSignature)
 return true
}
func sourceTranslatorCombine[A Member](base sourcewriterlist.List[A],extensions sourcewriterlist.List[Member])(sourcewriterlist.List[Member],bool){
 var no sourcewriterlist.List[Member]
 widened,known:=sourcewriterlist.CovariantView[A,Member](base);if !known{return no,false}
 // Actual Scala ++ precedence is higher than alphabetic filter.
 // Strict concat completes first; filter applies to whole combined List.
 combined:=sourcewriterlist.Concat(widened,extensions)
 return sourcewriterlist.Filter(combined,func(v Member)bool{_,ok:=v.(A);return ok}),true
}
func sourceTranslatorCast[A Member](all sourcewriterlist.List[Member])(sourcewriterlist.List[A],bool){
 return sourcewriterlist.NarrowView[Member,A](all)
}
func(x *Translator)sourceTranslatorFullProgram(f *sourceTranslatorDeclarations)(*Program,bool){
 if f==nil{return nil,false}
 extensions:=sourcewriterlist.Map(f.extensions,x.translate)
 domains,known:=sourceTranslatorCombine(sourcewriterlist.Map(f.domains,x.translate3),extensions);if !known{return nil,false}
 fieldsBase,known:=sourcewriterlist.FlatMapSeq(f.fields,func(v *PFields)(sourcewriterlist.List[*Field],sourcewritervec.SourceWriterEffectVector[*Field],bool){
    var no sourcewritervec.SourceWriterEffectVector[*Field]
    parsed,known:=sourcePFieldsFields(v);if !known{return sourcewriterlist.List[*Field]{},no,false}
    return sourcewriterlist.Map(parsed,x.translate7),no,true
 })
 if !known{return nil,false}
 fields,known:=sourceTranslatorCombine(fieldsBase,extensions);if !known{return nil,false}
 functions,known:=sourceTranslatorCombine(sourcewriterlist.Map(f.functions,x.translate5),extensions);if !known{return nil,false}
 predicates,known:=sourceTranslatorCombine(sourcewriterlist.Map(f.predicates,x.translate6),extensions);if !known{return nil,false}
 methods,known:=sourceTranslatorCombine(sourcewriterlist.Map(f.methods,x.translate2),extensions);if !known{return nil,false}
 // Original constructor arguments: five casts, final independent
 // extension filter cast, then Program's curried position metadata.
 d,known:=sourceTranslatorCast[*Domain](domains);if !known{return nil,false}
 fi,known:=sourceTranslatorCast[*Field](fields);if !known{return nil,false}
 fu,known:=sourceTranslatorCast[*Function](functions);if !known{return nil,false}
 p,known:=sourceTranslatorCast[*Predicate](predicates);if !known{return nil,false}
 m,known:=sourceTranslatorCast[*Method](methods);if !known{return nil,false}
 e,known:=sourceTranslatorCast[ExtensionMember](sourcewriterlist.Filter(extensions,func(v Member)bool{_,ok:=v.(ExtensionMember);return ok}));if !known{return nil,false}
 return NewScopedSourceProgram(ScopedSourceProgramFields{Domains:d,Fields:fi,Functions:fu,Predicates:p,Methods:m,Extensions:e},TranslatorObj.LiftWhere(x.program),NoInfo,NoTrafos)
}
