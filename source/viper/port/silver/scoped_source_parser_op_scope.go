// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala875–877/985–987 original selected scalar extra
// type variables and localScope.toList.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
var sourceParserOpTypeSetOps=func()*scalachamp.Ops[*PDomainType]{
    ops,known:=scalachamp.NewOps(sourceParserNullaryDomainHash,sourceParserNullaryDomainEqual,func(a,b *PDomainType)(bool,bool){
        if _,known:=sourceParserNullaryDomain(a);!known{return false,false}
        if _,known:=sourceParserNullaryDomain(b);!known{return false,false}
        return a==b,true
    });if !known{return nil};return ops
}()
type sourceParserOpIndices struct{length int}
func sourceParserOpEmptyExtra()(scalachamp.Set[*PDomainType],bool){return scalachamp.Empty(sourceParserOpTypeSetOps,scalachamp.SetFactory)}
func sourceParserOpLocalScope(self POpApp)(sourcewriterlist.List[*PDomainType],bool){
    var no sourcewriterlist.List[*PDomainType]
    o,known:=sourceParserOpFields(self);if !known{return no,false}
    // Original extraLocalTypeVariables: selected scalar binary
    // eager Set.empty (retained in owner), default trait fresh
    // empty getter denotes the same canonical source Set0.
    extra:=o.extra
    if o.kind==10{state,ok:=sourceParserCallStateFields(self.(*PCall));if !ok{return no,false};extra=state.extra}else if o.kind!=0&&(o.kind<13||o.kind>15)&&o.kind!=17&&o.kind!=18&&o.kind!=19&&o.kind!=20&&o.kind!=22{extra,known=sourceParserOpEmptyExtra();if !known{return no,false}}
    if !extra.Valid(){return no,false}
    // Original Set(pRes) actual fresh TypeVar before Set varargs
    // and first union independent of later args.indices.
    resultVar:=POpAppObj.PRes()
    singletonArgs:=sourcewriterlist.Literal(resultVar)
    singleton,known:=scalachamp.NewBuilder(sourceParserOpTypeSetOps,scalachamp.SetFactory);if !known{return no,false}
    if !sourcewriterlist.Forall(singletonArgs,singleton.Add){return no,false}
    first,_,known:=scalachamp.Concat(extra,singleton.Result());if !known{return no,false}
    args,known:=sourceParserOpArgs(self);if !known{return no,false}
    indices:=&sourceParserOpIndices{length:args.Len()}
    // Actual indexed Range.map result Vector of fresh PArg, complete
    // before independent toSet builder; physical Range/backing held.
    var values []*PDomainType
    for i:=0;i<indices.length;i++{values=append(values,POpAppObj.PArg(i))}
    vector,known:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*PDomainType](),values);if !known{return no,false}
    builder,known:=scalachamp.NewBuilder(sourceParserOpTypeSetOps,scalachamp.SetFactory);if !known{return no,false}
    for i:=0;i<vector.Len();i++{if !builder.Add(vector.At(i)){return no,false}}
    local,_,known:=scalachamp.Concat(first,builder.Result());if !known{return no,false}
    // Actual source caller poa.localScope.toList fresh List.
    return sourcewriterlist.SetToList(local)
}
