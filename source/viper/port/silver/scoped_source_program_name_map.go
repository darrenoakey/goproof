// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Program.scala27–32,278–328: actual selected List.map(name,value).toMap
// and Map.get. Source map retained in the same original lazy lock; the
// existing native map API is only its compatibility projection.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourceNamedProgramMember interface{Node;Name()string}
type sourceProgramNamePair[V sourceNamedProgramMember]struct{name string;value V}
type sourceProgramNameMap[V sourceNamedProgramMember]struct{
    source scalachamp.Map[string,V]
    native rt.Map[string,V]
}
func sourceProgramNameFailure() {panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program name map"})}
func sourceProgramNamedMap[V sourceNamedProgramMember](lazy *rt.Lazy[rt.Map[string,V]],owner *sourceProgramNameMap[V],input func()sourcewriterlist.List[V])rt.Map[string,V]{
    result,known:=lazy.GetQualified(func()(rt.Map[string,V],bool){
        var no rt.Map[string,V]
        receiver:=input()
        if !receiver.Known(){return no,false}
        // All fresh Tuple2 callbacks complete before Map builder.
        pairs:=sourcewriterlist.Map(receiver,func(v V)*sourceProgramNamePair[V]{return &sourceProgramNamePair[V]{v.Name(),v}})
        keys,known:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,func(a,b string)(bool,bool){
            return a==b,utf8.ValidString(a)&&utf8.ValidString(b)
        },func(a,b string)(bool,bool){return false,false})
        if !known{return no,false}
        ops,known:=scalachamp.NewMapOps(keys,func(a,b V)(bool,bool){return false,false})
        if !known{return no,false}
        builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
        if !known{return no,false}
        pairs.Each(func(p *sourceProgramNamePair[V]){
            if known{known=builder.Add(p.name,p.value)}
        })
        if !known{return no,false}
        m:=builder.Result()
        // Defensive native map projection, no source Map callback replay.
        var entries []rt.Tuple2[string,V]
        if !m.Each(func(e scalachamp.MapEntry[string,V])bool{entries=append(entries,rt.T2(e.Key,e.Value));return true}){return no,false}
        native:=rt.MapOf(entries...)
        *owner=sourceProgramNameMap[V]{source:m,native:native}
        return native,true
    },func(v rt.Map[string,V])bool{return owner.source.Valid()&&owner.native==v})
    if !known{sourceProgramNameFailure()};return result
}
func sourceProgramNameGet[V sourceNamedProgramMember](m *sourceProgramNameMap[V],name string)sourceoption.Option[V]{
    if !m.source.Valid()||!utf8.ValidString(name){sourceProgramNameFailure()}
    v,found,known:=m.source.Get(name)
    if !known{sourceProgramNameFailure()}
    if !found{return sourceoption.None[V]()};return sourceoption.Some(v)
}
func sourceProgramNameProjection[V sourceNamedProgramMember](o sourceoption.Option[V])rt.Option[V]{
    if o.IsEmpty(){return rt.None[V]()};return rt.Some(o.Get())
}
func sourceProgramDomainFunctions(d *Domain)(sourcewriterlist.List[*DomainFunc],sourcewritervec.SourceWriterEffectVector[*DomainFunc],bool){
    var noL sourcewriterlist.List[*DomainFunc]
    var noV sourcewritervec.SourceWriterEffectVector[*DomainFunc]
    switch{
    case ScopedSourceDomainVectorMarked(d):
        f,known:=ScopedSourceDomainVectorFieldsOf(d);return noL,f.Functions,known
    case ScopedSourceDomainListMarked(d):
        f,known:=ScopedSourceDomainListFieldsOf(d);return f.Functions,noV,known
    case ScopedSourceDomainMixedMarked(d):
        f,known:=scopedSourceMixedDomainFields(d);return f.Functions.list,f.Functions.vector,known
    default:return noL,noV,false
    }
}
func sourceProgramDomainFunctionList(f ScopedSourceProgramFields)sourcewriterlist.List[*DomainFunc]{
    v,known:=sourcewriterlist.FlatMapSeq(f.Domains,sourceProgramDomainFunctions)
    if !known{sourceProgramNameFailure()};return v
}
