// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original concrete builtin-domain contributor constructors and fields.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver";"gobra-direct/viper/rt";"reflect")
type sourceBuiltinConcreteEffects struct{
    self *sourceBuiltinConcreteEffects
    classTag func(string)(func(silver.Type)(silver.GenericType,bool,bool),bool)
    fileOption func(*Config,string)(sourceoption.Option[string],bool)
    useOld func()(bool,bool)
}
func(w *sourceBuiltinConcreteEffects)known()bool{return w!=nil&&w.self==w&&w.classTag!=nil&&w.fileOption!=nil&&w.useOld!=nil}
type sourceBuiltinConcreteOwner struct{
    self BuiltinDomainsContributor
    kind,name string
    config *Config
    translator DomainsTranslator[Term]
    tag func(silver.Type)(silver.GenericType,bool,bool)
    file sourceoption.Option[string]
    effects *sourceBuiltinConcreteEffects
    sourceResource string
    sourceResourceKnown bool
}
func sourceBuiltinConcreteFields(x BuiltinDomainsContributor)(*sourceBuiltinConcreteOwner,*Config,DomainsTranslator[Term],bool){
    switch v:=x.(type){
    case *DefaultSetsContributor:return v.sourceConcrete,v.config,v.domainTranslator,v!=nil
    case *DefaultSequencesContributor:return v.sourceConcrete,v.config,v.domainTranslator,v!=nil
    case *DefaultMultisetsContributor:return v.sourceConcrete,v.config,v.domainTranslator,v!=nil
    case *DefaultMapsContributor:return v.sourceConcrete,v.config,v.domainTranslator,v!=nil
    default:return nil,nil,nil,false
    }
}
func sourceBuiltinTranslatorSame(a,b DomainsTranslator[Term])bool{
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid()&&y.IsValid()&&x.Kind()==reflect.Pointer&&y.Kind()==reflect.Pointer&&x.Type()==y.Type()&&!x.IsNil()&&!y.IsNil()&&x.Pointer()==y.Pointer()
}
func sourceBuiltinConcreteKnown(x BuiltinDomainsContributor)bool{
    if !sourceBuiltinDomainKnown(x){return false}
    o,config,translator,k:=sourceBuiltinConcreteFields(x)
    if !k||o==nil||o.self!=x||o.config!=config||config==nil||!sourceBuiltinTranslatorSame(o.translator,translator)||!o.effects.known()||o.tag==nil{return false}
    switch v:=x.(type){
    case *DefaultSetsContributor:return o.kind=="Set"&&o.name=="$Set"&&v.sourceDomain==o.name&&o.file.Known()&&sourceBuiltinFileCorresponds(v.userProvidedFilepath,o.file)
    case *DefaultSequencesContributor:return o.kind=="Seq"&&o.name=="$Seq"&&v.sourceDomain==o.name&&o.file.Known()&&sourceBuiltinFileCorresponds(v.userProvidedFilepath,o.file)
    case *DefaultMultisetsContributor:return o.kind=="Multiset"&&o.name=="$Multiset"&&v.sourceDomain==o.name&&o.file.Known()&&sourceBuiltinFileCorresponds(v.userProvidedFilepath,o.file)
    case *DefaultMapsContributor:return o.kind=="Map"&&o.name=="$Map"&&!o.file.Known()
    };return false
}
func sourceBuiltinFileCorresponds(raw rt.Option[string],actual sourceoption.Option[string])bool{
    v,yes:=raw.Unpack();if !actual.Known()||yes!=actual.IsDefined(){return false};return !yes||v==actual.Get()
}
func sourceBuiltinConcreteFinish(x BuiltinDomainsContributor,kind string,w *sourceBuiltinConcreteEffects)bool{
    if !sourceBuiltinDomainKnown(x)||!w.known(){return false}
    previous,config,translator,k:=sourceBuiltinConcreteFields(x);if !k||previous!=nil||config==nil||!sourceBuiltinTranslatorSame(translator,translator){return false}
    // Original concrete eager ClassTag after base constructor.
    tag,k:=w.classTag(kind);if !k||tag==nil{return false}
    o:=&sourceBuiltinConcreteOwner{self:x,kind:kind,name:"$"+kind,config:config,translator:translator,tag:tag,effects:w}
    if kind!="Map"{
        // Original concrete lazy defaultSourceResource untouched,
        // then config.*AxiomatizationFile.toOption, then source name.
        file,k:=w.fileOption(config,kind);if !k||!file.Known(){return false};o.file=file
        raw:=rt.None[string]();if file.IsDefined(){raw=rt.Some(file.Get())}
        switch v:=x.(type){
        case *DefaultSetsContributor:if kind!="Set"{return false};v.userProvidedFilepath,v.sourceDomain,v.sourceConcrete=raw,o.name,o
        case *DefaultSequencesContributor:if kind!="Seq"{return false};v.userProvidedFilepath,v.sourceDomain,v.sourceConcrete=raw,o.name,o
        case *DefaultMultisetsContributor:if kind!="Multiset"{return false};v.userProvidedFilepath,v.sourceDomain,v.sourceConcrete=raw,o.name,o
        default:return false
        }
    }else{
        v,k:=x.(*DefaultMapsContributor);if !k{return false}
        // Map original userProvidedSourceFilepath is def, not eager.
        v.sourceConcrete=o
    }
    return sourceBuiltinConcreteKnown(x)
}
func sourceBuiltinConcreteFile(x BuiltinDomainsContributor)(sourceoption.Option[string],bool){
    var no sourceoption.Option[string]
    if !sourceBuiltinConcreteKnown(x){return no,false}
    o,_,_,_:=sourceBuiltinConcreteFields(x)
    if o.kind=="Map"{v,k:=o.effects.fileOption(o.config,o.kind);return v,k&&v.Known()}
    return o.file,true
}
func sourceBuiltinConcreteResource(x BuiltinDomainsContributor)(string,bool){
    if !sourceBuiltinConcreteKnown(x){return "",false}
    o,_,_,_:=sourceBuiltinConcreteFields(x)
    var cell *rt.Lazy[string];var resource string
    switch v:=x.(type){
    case *DefaultMapsContributor:return "/dafny_axioms/maps.vpr",true
    case *DefaultSetsContributor:cell=&v.defaultSourceRes;resource="sets"
    case *DefaultSequencesContributor:cell=&v.defaultSourceRes;resource="sequences"
    case *DefaultMultisetsContributor:cell=&v.defaultSourceRes;resource="multisets"
    default:return "",false
    }
    return cell.GetQualified(func()(string,bool){
        old,k:=o.effects.useOld();if !k{return "",false}
        if old{resource+="_old"}
        o.sourceResource="/dafny_axioms/"+resource+".vpr";o.sourceResourceKnown=true
        return o.sourceResource,true
    },func(v string)bool{return o.sourceResourceKnown&&v==o.sourceResource})
}
