// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Expression.scala410–428 actual Tuple library List/Vector args and
// source type MapN (Map0/compact/CHAMP), original companion.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
type scopedSourceDomainAppMapNOwner struct{
    self *DomainFuncApp
    name,domain string
    args SourceDomainSeq[Exp]
    types ScopedSourceDomainTypeMapN
    typ Type
    checkList sourcewriterlist.List[*ConsistencyError]
    checkVec sourceFunctionErrors
}
func scopedSourceDomainAppMapNMarked(x *DomainFuncApp)bool{return x!=nil&&x.sourceDomainAppMapN!=nil}
func sourceDomainAppSeqArgsKnown(v SourceDomainSeq[Exp])bool{
    if !v.known(){return false}
    if v.list.Known(){return sourcewriterlist.Forall(v.list,func(e Exp)bool{return sourcePureFunctionNodeOwned(e)})}
    for i:=0;i<v.vector.Len();i++{if !sourcePureFunctionNodeOwned(v.vector.At(i)){return false}}
    return true
}
func scopedSourceNewDomainAppMapN(name string,args SourceDomainSeq[Exp],types ScopedSourceDomainTypeMapN,pos Position,info Info,typ Type,domain string,errT ErrorTrafo)(*DomainFuncApp,bool){
    if !sourceDomainAppSeqArgsKnown(args)||!types.known()||!sourcePureFunctionNodeOwned(typ){return nil,false}
    x:=NewDomainFuncApp(name,args.values(),types.owner.native,pos,info,typ,domain,errT)
    x.sourceDomainAppMapN=&scopedSourceDomainAppMapNOwner{self:x,name:name,domain:domain,args:args,types:types,typ:typ}
    return x,scopedSourceDomainAppMapNKnown(x)
}
func ScopedSourceDomainAppMapNApply(f *DomainFunc,args SourceDomainSeq[Exp],types ScopedSourceDomainTypeMapN,pos Position,info Info,errT ErrorTrafo)(*DomainFuncApp,bool){
    if !scopedSourceDomainFuncKnown(f)||!args.known()||!types.known(){return nil,false}
    name:=f.Name()
    typ,known:=sourceVectorMapTypeSubstitute(f.Typ(),types)
    if !known{return nil,false}
    return scopedSourceNewDomainAppMapN(name,args,types,pos,info,typ,f.DomainName(),errT)
}
func scopedSourceDomainAppMapNKnown(x *DomainFuncApp)bool{
    if !scopedSourceDomainAppMapNMarked(x)||x.Self()!=x||x.sourceDomainApp!=nil||x.sourceDomainAppList1!=nil||x.sourceDomainAppVec1!=nil{return false}
    o:=x.sourceDomainAppMapN
    return o.self==x&&o.name==x.funcname&&o.domain==x.domainName&&o.typ==x.typ&&sourcePureFunctionNodeOwned(x.typ)&&o.types.known()&&o.types.owner.native==x.typVarMap&&sourceDomainAppSeqArgsKnown(o.args)&&o.args.matches(x.args)
}
func sourceDomainAppSeqHash(a SourceDomainSeq[Exp],hash func(Exp)(uint32,bool))(uint32,bool){
    if !a.known()||hash==nil{return 0,false}
    if a.list.Known(){return sourcewriterlist.Hash(a.list,hash)}
    var hashes []uint32
    for i:=0;i<a.vector.Len();i++{h,known:=hash(a.vector.At(i));if !known{return 0,false};hashes=append(hashes,h)}
    return scalavalue.ScalaStrictSeqValueHash(hashes),true
}
func sourceDomainAppMapNHash(x *DomainFuncApp,hash func(Exp)(uint32,bool))(uint32,bool){
    if !scopedSourceDomainAppMapNKnown(x)||hash==nil{return 0,false}
    o:=x.sourceDomainAppMapN
    name,known:=scalavalue.ScalaUTF16StringHash(o.name);if !known{return 0,false}
    args,known:=sourceDomainAppSeqHash(o.args,hash);if !known{return 0,false}
    m,known:=sourceDomainTypeMapNHash(o.types);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DomainFuncApp",name,args,m)
}
func sourceDomainAppSeqEqual(a,b SourceDomainSeq[Exp],equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !a.known()||!b.known()||equal==nil||a.list.Known()!=b.list.Known(){return false,false}
    if a.list.Known(){return sourcewriterlist.Equal(a.list,b.list,equal)}
    return scopedSourceMethodCallVectorEqual(a.vector,b.vector,equal)
}
func sourceDomainAppMapNEqual(a,b *DomainFuncApp,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !scopedSourceDomainAppMapNKnown(a)||!scopedSourceDomainAppMapNKnown(b)||equal==nil{return false,false}
    if a==b{return true,true}
    x,y:=a.sourceDomainAppMapN,b.sourceDomainAppMapN
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known}
    same,known=sourceDomainAppSeqEqual(x.args,y.args,equal);if !known||!same{return same,known}
    return sourceDomainTypeMapNEqual(x.types,y.types,SourceTypeEqual)
}
func sourceDomainAppMapNAppend(nodes SourceDomainSeq[Node],values []Node)(SourceDomainSeq[Node],bool){
    var no SourceDomainSeq[Node]
    if !nodes.known(){return no,false}
    if nodes.list.Known(){
        // Actual List ++ non-List Iterable view strict builder,
        // fresh positive List even empty suffix.
        return SourceDomainSeqList(sourcewriterlist.Literal(append(nodes.list.Values(),values...)...)),true
    }
    result,known:=sourcewritervec.AppendIterableResult(nodes.vector,values)
    return SourceDomainSeqVector(result),known
}
func sourceDomainAppMapNNodes(x *DomainFuncApp)(SourceDomainSeq[Node],bool){
    var no SourceDomainSeq[Node]
    if !scopedSourceDomainAppMapNKnown(x){return no,false}
    o:=x.sourceDomainAppMapN
    nodes,known:=sourceDomainCovariant[Exp,Node](o.args);if !known{return no,false}
    keys:=&sourceDomainTypeMapNKeySet{owner:o.types.owner}
    var k []Node
    if !keys.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{k=append(k,e.Key);return true}){return no,false}
    nodes,known=sourceDomainAppMapNAppend(nodes,k);if !known{return no,false}
    values:=&sourceDomainTypeMapNValues{owner:o.types.owner}
    var v []Node
    if !values.owner.source.Each(func(e scalachamp.MapEntry[*TypeVar,Type])bool{v=append(v,e.Value);return true}){return no,false}
    nodes,known=sourceDomainAppMapNAppend(nodes,v);if !known{return no,false}
    // Original independent Typed Seq(typ) singleton List.
    return sourceDomainConcat(nodes,SourceDomainSeqList(sourcewriterlist.Literal[Node](x.Typ())))
}
func sourceDomainAppMapNCheck(x *DomainFuncApp)[]*ConsistencyError{
    if !scopedSourceDomainAppMapNKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapN DomainFuncApp check owner"})}
    o:=x.sourceDomainAppMapN
    actual,known:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        if o.args.list.Known(){
            result,k:=sourceApplicationPureList(o.args.list);if !k{return nil,false};o.checkList=result;return result.Values(),true
        }
        result,k:=sourceApplicationPureVector(o.args.vector);if !k{return nil,false};o.checkVec=result;return result.Values(),true
    },func(v []*ConsistencyError)bool{
        if o.args.list.Known(){return sourceProgramListMatches(o.checkList,v)}
        if !o.checkVec.Known()||o.checkVec.Len()!=len(v){return false}
        for i,e:=range v{if e!=o.checkVec.At(i){return false}}
        return true
    })
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapN DomainFuncApp check cache"})};return actual
}
func sourceDomainAppMapNWithMeta(x *DomainFuncApp,second []any)(*DomainFuncApp,bool){
    if !scopedSourceDomainAppMapNKnown(x)||len(second)!=5{return nil,false}
    o:=x.sourceDomainAppMapN;c:=x.Children();if len(c)!=3{return nil,false}
    name,ok:=c[0].(string);if !ok||name!=o.name{return nil,false}
    args,ok:=c[1].([]Exp);if !ok||reflect.ValueOf(args).Pointer()!=reflect.ValueOf(x.args).Pointer()||!o.args.matches(args){return nil,false}
    m,ok:=c[2].(rt.Map[*TypeVar,Type]);if !ok||m!=x.typVarMap{return nil,false}
    pos,ok:=second[0].(Position);if !ok{return nil,false}
    info,ok:=second[1].(Info);if !ok{return nil,false}
    typ,ok:=second[2].(Type);if !ok||typ!=o.typ{return nil,false}
    domain,ok:=second[3].(string);if !ok||domain!=o.domain{return nil,false}
    trafo,ok:=second[4].(ErrorTrafo);if !ok{return nil,false}
    return scopedSourceNewDomainAppMapN(name,o.args,o.types,pos,info,typ,domain,trafo)
}
