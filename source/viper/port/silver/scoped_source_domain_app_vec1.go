// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala410–428 actual library Vector(args), singleton
// type Map1 companion. Separate owner from List/Map1 and Vec/Map0.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
type scopedSourceDomainAppVec1Owner struct{
    self *DomainFuncApp
    name,domain string
    args sourcewritervec.SourceWriterEffectVector[Exp]
    types ScopedSourceDomainTypeMap1
    typ Type
    check sourceFunctionErrors
}
func scopedSourceDomainAppVec1Marked(x *DomainFuncApp)bool{return x!=nil&&x.sourceDomainAppVec1!=nil}
func scopedSourceNewDomainAppVec1(name string,args sourcewritervec.SourceWriterEffectVector[Exp],types ScopedSourceDomainTypeMap1,pos Position,info Info,typ Type,domain string,errT ErrorTrafo)(*DomainFuncApp,bool){
    if !args.Known()||!types.known()||!sourcePureFunctionNodeOwned(typ){return nil,false}
    for i:=0;i<args.Len();i++{if !sourcePureFunctionNodeOwned(args.At(i)){return nil,false}}
    x:=NewDomainFuncApp(name,args.Values(),types.owner.native,pos,info,typ,domain,errT)
    x.sourceDomainAppVec1=&scopedSourceDomainAppVec1Owner{self:x,name:name,domain:domain,args:args,types:types,typ:typ}
    return x,scopedSourceDomainAppVec1Known(x)
}
func ScopedSourceDomainAppVec1Apply(f *DomainFunc,args sourcewritervec.SourceWriterEffectVector[Exp],types ScopedSourceDomainTypeMap1,pos Position,info Info,errT ErrorTrafo)(*DomainFuncApp,bool){
    if !scopedSourceDomainFuncKnown(f)||!args.Known()||!types.known(){return nil,false}
    name:=f.Name()
    typ,known:=sourceDomainTypeSubstitute(f.Typ(),types)
    if !known{return nil,false}
    domain:=f.DomainName()
    return scopedSourceNewDomainAppVec1(name,args,types,pos,info,typ,domain,errT)
}
func scopedSourceDomainAppVec1Known(x *DomainFuncApp)bool{
    if !scopedSourceDomainAppVec1Marked(x)||x.Self()!=x||x.sourceDomainApp!=nil||x.sourceDomainAppList1!=nil||x.sourceDomainAppMapN!=nil{return false}
    o:=x.sourceDomainAppVec1
    if o.self!=x||o.name!=x.funcname||o.domain!=x.domainName||o.typ!=x.typ||!sourcePureFunctionNodeOwned(x.typ)||!o.types.known()||o.types.owner.native!=x.typVarMap||!o.args.Known()||o.args.Len()!=len(x.args){return false}
    for i,e:=range x.args{if !sourcePureFunctionNodeOwned(e)||o.args.At(i)!=e{return false}}
    return true
}
func sourceDomainAppVec1Hash(x *DomainFuncApp,hash func(Exp)(uint32,bool))(uint32,bool){
    if !scopedSourceDomainAppVec1Known(x)||hash==nil{return 0,false}
    o:=x.sourceDomainAppVec1
    name,known:=scalavalue.ScalaUTF16StringHash(o.name);if !known{return 0,false}
    var hashes []uint32
    for i:=0;i<o.args.Len();i++{h,known:=hash(o.args.At(i));if !known{return 0,false};hashes=append(hashes,h)}
    ah:=scalavalue.ScalaStrictSeqValueHash(hashes)
    p:=o.types.owner.pair
    kh,known:=SourceTypeHash(p.key);if !known{return 0,false}
    vh,known:=SourceTypeHash(p.value);if !known{return 0,false}
    h,known:=scalavalue.ScalaCaseClassValueHash("Tuple2",kh,vh);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DomainFuncApp",name,ah,scalavalue.ScalaMapValueHash([]uint32{h}))
}
func sourceDomainAppVec1Equal(a,b *DomainFuncApp,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !scopedSourceDomainAppVec1Known(a)||!scopedSourceDomainAppVec1Known(b)||equal==nil{return false,false}
    if a==b{return true,true}
    x,y:=a.sourceDomainAppVec1,b.sourceDomainAppVec1
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known}
    same,known=sourcewritervec.Same(x.args,y.args)
    if !known{return false,false}
    if !same{
        if x.args.Len()!=y.args.Len(){return false,true}
        for i:=0;i<x.args.Len();i++{same,known=equal(x.args.At(i),y.args.At(i));if !known||!same{return same,known}}
    }
    if x.types.owner==y.types.owner{return true,true}
    p:=x.types.owner.pair
    v,found,known:=y.types.owner.value.Get(p.key)
    if !known||!found{return false,known};return SourceTypeEqual(v,p.value)
}
func sourceDomainAppVec1Nodes(x *DomainFuncApp)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    if !scopedSourceDomainAppVec1Known(x){return no,false}
    o:=x.sourceDomainAppVec1
    nodes,known:=sourcewritervec.CovariantView[Exp,Node](o.args);if !known{return no,false}
    keys:=&sourceDomainTypeKeySet{mapOwner:o.types.owner}
    nodes,known=sourcewritervec.AppendIterableResult(nodes,[]Node{keys.mapOwner.pair.key});if !known{return no,false}
    values:=&sourceDomainTypeValuesView{owner:o.types.owner}
    nodes,known=sourcewritervec.AppendIterableResult(nodes,[]Node{values.owner.pair.value});if !known{return no,false}
    // Original Typed Seq(typ) actual singleton List; existing
    // fitting append consumes it after the two distinct views.
    singleton:=sourceTriggerListCons[Node](x.Typ(),nil)
    return sourcewritervec.AppendIterableResult(nodes,sourceTriggerListValues(singleton))
}
func sourceDomainAppVec1Check(x *DomainFuncApp)[]*ConsistencyError{
    if !scopedSourceDomainAppVec1Known(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Vector Map1 DomainFuncApp check owner"})}
    o:=x.sourceDomainAppVec1
    actual,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        result,k:=sourceApplicationPureVector(o.args);if !k{return nil,false};o.check=result
        return o.check.Values(),true
    },func(v []*ConsistencyError)bool{
        if !o.check.Known()||o.check.Len()!=len(v){return false}
        for i,e:=range v{if e!=o.check.At(i){return false}}
        return true
    })
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Vector Map1 DomainFuncApp check cache"})};return actual
}
func sourceDomainAppVec1WithMeta(x *DomainFuncApp,second []any)(*DomainFuncApp,bool){
    if !scopedSourceDomainAppVec1Known(x)||len(second)!=5{return nil,false}
    o:=x.sourceDomainAppVec1;c:=x.Children();if len(c)!=3{return nil,false}
    name,ok:=c[0].(string);if !ok||name!=o.name{return nil,false}
    args,ok:=c[1].([]Exp);if !ok||len(args)!=o.args.Len()||reflect.ValueOf(args).Pointer()!=reflect.ValueOf(x.args).Pointer(){return nil,false}
    for i,e:=range args{if e!=o.args.At(i){return nil,false}}
    m,ok:=c[2].(rt.Map[*TypeVar,Type]);if !ok||m!=x.typVarMap{return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    typ,ok:=second[2].(Type);if !ok||typ!=o.typ{return nil,false}
    domain,ok:=second[3].(string);if !ok||domain!=o.domain{return nil,false}
    trafo,ok:=second[4].(ErrorTrafo);if !ok{return nil,false}
    return scopedSourceNewDomainAppVec1(name,o.args,o.types,pos,info,typ,domain,trafo)
}
