// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst350–353 / Resolver177–183 actual PFieldDecl mutable
// decl Option and independently recomputed annotations List.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
type sourcePFieldParentOwner struct{
    self *PFieldDecl
    decl sourceoption.Option[*PFields]
}
func sourcePFieldParent(x *PFieldDecl)(*sourcePFieldParentOwner,bool){
    if !sourcePNodeOwned(x)||x.sourceFieldParent==nil{return nil,false}
    o:=x.sourceFieldParent
    return o,o.self==x&&sourcePDelimitedOptionMatches(x.decl,o.decl)
}
func sourceSetFieldParent(x *PFieldDecl,f *PFields)bool{
    if !sourcePNodeOwned(x)||!sourcePNodeOwned(f)||f.sourceFields==nil{return false}
    // Actual selected field declaration from retained source
    // PFields.fields owner, not an inferred native slice.
    o:=x.sourceFieldParent
    if o==nil{
        if !x.decl.IsEmpty(){return false}
        o=&sourcePFieldParentOwner{x,sourceoption.None[*PFields]()}
        x.sourceFieldParent=o
    }
    if _,k:=sourcePFieldParent(x);!k{return false}
    o.decl=sourceoption.Some(f)
    x.decl=sourcePDelimitedProjection(o.decl)
    return true
}
func sourcePFieldAnnotations(x *PFieldDecl)(sourcewriterlist.List[*PAnnotation],bool){
    var no sourcewriterlist.List[*PAnnotation]
    o,k:=sourcePFieldParent(x);if !k{return no,false}
    // Original decl.toSeq actual Nil or singleton List, followed
    // by independent strict List.flatMap before result.
    fields:=sourcewriterlist.Nil[*PFields]()
    if !o.decl.IsEmpty(){fields=sourcewriterlist.Literal(o.decl.Get())}
    return sourcewriterlist.FlatMapSeq(fields,func(f *PFields)(sourcewriterlist.List[*PAnnotation],sourcewritervec.SourceWriterEffectVector[*PAnnotation],bool){
        var no sourcewritervec.SourceWriterEffectVector[*PAnnotation]
        annotations,k:=sourceParsedMemberAnnotations(f)
        return annotations,no,k
    })
}
