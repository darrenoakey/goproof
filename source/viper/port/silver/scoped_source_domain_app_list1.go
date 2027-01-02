// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala410–428 actual selected library DomainFuncApp
// List args and singleton type Map, distinct from existing Vector/Map0.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/rt"
)
type scopedSourceDomainAppList1Owner struct{
    self *DomainFuncApp
    name,domain string
    args sourcewriterlist.List[Exp]
    types ScopedSourceDomainTypeMap1
    typ Type
    check sourcewriterlist.List[*ConsistencyError]
}
func scopedSourceDomainAppList1Marked(x *DomainFuncApp)bool{return x!=nil&&x.sourceDomainAppList1!=nil}
func scopedSourceNewDomainAppList1(name string,args sourcewriterlist.List[Exp],types ScopedSourceDomainTypeMap1,pos Position,info Info,typ Type,domain string,errT ErrorTrafo)(*DomainFuncApp,bool){
    if !args.Known()||!types.known()||!sourcePureFunctionNodeOwned(typ){return nil,false}
    known:=true
    args.Each(func(e Exp){if !sourcePureFunctionNodeOwned(e){known=false}})
    if !known{return nil,false}
    x:=NewDomainFuncApp(name,args.Values(),types.owner.native,pos,info,typ,domain,errT)
    x.sourceDomainAppList1=&scopedSourceDomainAppList1Owner{self:x,name:name,domain:domain,args:args,types:types,typ:typ}
    return x,scopedSourceDomainAppList1Known(x)
}
func ScopedSourceDomainAppList1Apply(f *DomainFunc,args sourcewriterlist.List[Exp],types ScopedSourceDomainTypeMap1,pos Position,info Info,errT ErrorTrafo)(*DomainFuncApp,bool){
    if !scopedSourceDomainFuncKnown(f)||!args.Known()||!types.known(){return nil,false}
    // Original companion applies first-list name/args/map then
    // original second-list position/info and actual substituted Type
    // before independent domainName and constructor.
    name:=f.Name()
    typ,known:=sourceDomainTypeSubstitute(f.Typ(),types)
    if !known{return nil,false}
    domain:=f.DomainName()
    return scopedSourceNewDomainAppList1(name,args,types,pos,info,typ,domain,errT)
}
func scopedSourceDomainAppList1Known(x *DomainFuncApp)bool{
    if !scopedSourceDomainAppList1Marked(x)||x.Self()!=x||x.sourceDomainApp!=nil||x.sourceDomainAppVec1!=nil||x.sourceDomainAppMapN!=nil{return false}
    o:=x.sourceDomainAppList1
    if o.self!=x||o.name!=x.funcname||o.domain!=x.domainName||o.typ!=x.typ||!sourcePureFunctionNodeOwned(x.typ)||!o.types.known()||o.types.owner.native!=x.typVarMap||!sourceProgramListMatches(o.args,x.args){return false}
    known:=true
    o.args.Each(func(v Exp){if !sourcePureFunctionNodeOwned(v){known=false}})
    return known
}
func sourceDomainAppList1Hash(x *DomainFuncApp,hash func(Exp)(uint32,bool))(uint32,bool){
    if !scopedSourceDomainAppList1Known(x)||hash==nil{return 0,false}
    o:=x.sourceDomainAppList1
    name,known:=scalavalue.ScalaUTF16StringHash(o.name);if !known{return 0,false}
    argHash,known:=sourcewriterlist.Hash(o.args,hash);if !known{return 0,false}
    p:=o.types.owner.pair
    kh,known:=SourceTypeHash(p.key);if !known{return 0,false}
    vh,known:=SourceTypeHash(p.value);if !known{return 0,false}
    tuple,known:=scalavalue.ScalaCaseClassValueHash("Tuple2",kh,vh);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DomainFuncApp",name,argHash,scalavalue.ScalaMapValueHash([]uint32{tuple}))
}
func sourceDomainAppList1Equal(a,b *DomainFuncApp,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !scopedSourceDomainAppList1Known(a)||!scopedSourceDomainAppList1Known(b)||equal==nil{return false,false}
    if a==b{return true,true}
    x,y:=a.sourceDomainAppList1,b.sourceDomainAppList1
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known}
    same,known=sourcewriterlist.Equal(x.args,y.args,equal);if !known||!same{return same,known}
    if x.types.owner==y.types.owner{return true,true}
    p:=x.types.owner.pair
    v,found,known:=y.types.owner.value.Get(p.key)
    if !known||!found{return false,known}
    return SourceTypeEqual(v,p.value)
}
func sourceDomainAppList1Nodes(x *DomainFuncApp)(sourcewriterlist.List[Node],bool){
    var no sourcewriterlist.List[Node]
    if !scopedSourceDomainAppList1Known(x){return no,false}
    o:=x.sourceDomainAppList1
    args,known:=sourcewriterlist.CovariantView[Exp,Node](o.args);if !known{return no,false}
    // Original List ++ fresh keySet view (not a List), then fresh
    // values Iterable view, then independent Typed singleton List.
    keys:=&sourceDomainTypeKeySet{mapOwner:o.types.owner}
    left:=sourcewriterlist.Literal(append(args.Values(),Node(keys.mapOwner.pair.key))...)
    values:=&sourceDomainTypeValuesView{owner:o.types.owner}
    middle:=sourcewriterlist.Literal(append(left.Values(),Node(values.owner.pair.value))...)
    return sourcewriterlist.Concat(middle,sourcewriterlist.Literal[Node](x.Typ())),true
}
func sourceDomainAppList1Check(x *DomainFuncApp)[]*ConsistencyError{
    if !scopedSourceDomainAppList1Known(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainFuncApp check owner"})}
    o:=x.sourceDomainAppList1
    actual,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        // Original List.flatMap selected outer builder, existing
        // inner Consistency.checkPure projections consumed once.
        result,k:=sourceApplicationPureList(o.args);if !k{return nil,false};o.check=result
        return o.check.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainFuncApp check cache"})};return actual
}
func sourceDomainAppList1WithMeta(x *DomainFuncApp,second []any)(*DomainFuncApp,bool){
    if !scopedSourceDomainAppList1Known(x)||len(second)!=5{return nil,false}
    o:=x.sourceDomainAppList1;c:=x.Children();if len(c)!=3{return nil,false}
    name,ok:=c[0].(string);if !ok||name!=o.name{return nil,false}
    args,ok:=c[1].([]Exp);if !ok||reflect.ValueOf(args).Pointer()!=reflect.ValueOf(x.args).Pointer()||!sourceProgramListMatches(o.args,args){return nil,false}
    m,ok:=c[2].(rt.Map[*TypeVar,Type]);if !ok||m!=x.typVarMap{return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    typ,ok:=second[2].(Type);if !ok||typ!=o.typ{return nil,false}
    domain,ok:=second[3].(string);if !ok||domain!=o.domain{return nil,false}
    trafo,ok:=second[4].(ErrorTrafo);if !ok{return nil,false}
    return scopedSourceNewDomainAppList1(name,o.args,o.types,pos,info,typ,domain,trafo)
}
