// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ImpureAssumeRewriter.scala198–210 actual non-Forall branch:
// repeated subExps lazy, complete map then shorter zip, toMap and
// actual Ast.replace default Innermost rule. Forall inverse held.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceQPReplacementPair struct{original,replacement Exp}
func sourceQPReplacementMap(pairs sourcewriterlist.List[*sourceQPReplacementPair])(scalachamp.Map[Exp,Exp],bool){
 var no scalachamp.Map[Exp,Exp]
 keys,known:=scalachamp.NewOps(
    func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)},
    func(a,b Exp)(bool,bool){return sourceParsedNodeEqual(a,b)},
    func(a,b Exp)(bool,bool){if !sourceParsedProductAdmitted(a)||!sourceParsedProductAdmitted(b){return false,false};return a==b,true},
 )
 if !known{return no,false}
 ops,known:=scalachamp.NewMapOps(keys,func(a,b Exp)(bool,bool){if !sourcePureFunctionNodeOwned(a)||!sourcePureFunctionNodeOwned(b){return false,false};return a==b,true})
 if !known{return no,false}
 builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !known{return no,false}
 if !sourcewriterlist.Forall(pairs,func(v *sourceQPReplacementPair)bool{return v!=nil&&builder.Add(v.original,v.replacement)}){return no,false}
 return builder.Result(),true
}
func sourceImpureAssumeRewriteQPs(e Exp,program *Program,state *sourceImpureAssumeState,forall func(*Forall,*Program,*sourceImpureAssumeState)(Exp,bool),active map[Exp]bool)(Exp,bool){
 if !sourceParsedProductAdmitted(e)||active[e]{return nil,false}
 active[e]=true;defer delete(active,e)
 if q,ok:=e.(*Forall);ok{
    // Exact original inverse-producing rule is independently held.
    if forall==nil{return nil,false};return forall(q,program,state)
 }
 first,known:=sourceParsedExpSubExps(e);if !known{return nil,false}
 second,known:=sourceParsedExpSubExps(e);if !known{return nil,false}
 mapped,known:=sourcewriterlist.MapQualified(second,func(v Exp)(Exp,bool){return sourceImpureAssumeRewriteQPs(v,program,state,forall,active)})
 if !known{return nil,false}
 pairs:=sourcewriterlist.ZipWith(first,mapped,func(a,b Exp)*sourceQPReplacementPair{return &sourceQPReplacementPair{a,b}})
 replacements,known:=sourceQPReplacementMap(pairs);if !known{return nil,false}
 // Original Ast.replace(Map): isEmpty returns same reference before
 // even constructing the original Innermost Strategy.
 if replacements.Len()==0{return e,true}
 strategy:=newSourceParsedSlimStrategyQualified(func(n Node)(bool,bool){
    v,ok:=n.(Exp);if !ok{return false,true}
    return replacements.Contains(v)
 },func(n Node)(Node,bool){
    // Original guard repeated for actual partial-function apply,
    // then independent immutable Map.apply lookup.
    v,ok:=n.(Exp);if !ok{return nil,false}
    contained,known:=replacements.Contains(v);if !known||!contained{return nil,false}
    result,present,known:=replacements.Get(v);return result,known&&present
 })
 result,known:=strategy.executeInnermost(e);if !known{return nil,false}
 out,ok:=result.(Exp);return out,ok
}
