// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala479–609 Penalty default and selected lifts.
package silver
import("math";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceChopperFloatToInt(v float32)int32{
 // JVM f2i: NaN -> 0, saturate outside signed Int, truncate.
 if v!=v{return 0}
 if v>=float32(math.MaxInt32){return math.MaxInt32}
 if v<=float32(math.MinInt32){return math.MinInt32}
 return int32(v)
}
func sourceChopperDefaultMergePenalty(conf *PenaltyConfig,a,b,c int32)(int32,bool){
 if conf==nil||int(int32(conf.SharedThreshold()))!=conf.SharedThreshold(){return 0,false}
 // Original signed Int arithmetic around independent Float divide.
 exclusive:=a+b
 numerator:=float32(int32(conf.SharedThreshold())+c)
 denominator:=float32(int32(conf.SharedThreshold()))
 ratio:=float32(numerator/denominator)
 return exclusive*sourceChopperFloatToInt(ratio),true
}
func sourceChopperDefaultPenalty(v Penalty[Vertex])(*sourceChopperPenalty[Vertex],bool){
 var conf *PenaltyConfig;withoutForced:=false
 switch p:=v.(type){
 case *DefaultT:if p!=Default||p.Self()!=p{return nil,false};conf=p.conf
 case *DefaultWithoutForcedMergeT:if p!=DefaultWithoutForcedMerge||p.Self()!=p{return nil,false};conf=p.conf;withoutForced=true
 default:return nil,false
 }
 if conf==nil||conf!=PenaltyObj.DefaultPenaltyConfig(){return nil,false}
 if conf.Method()!=0||conf.MethodSpec()!=0||conf.Function()!=20||conf.FunctionSig()!=5||conf.Predicate()!=10||conf.PredicateSig()!=2||conf.Field()!=1||conf.DomainType()!=1||conf.DomainFunction()!=1||conf.DomainAxiom()!=5||conf.SharedThreshold()!=50{return nil,false}
 return sourceNewChopperPenalty(func(vertex Vertex)(int32,bool){
    if !sourceChopperVertexKnown(vertex){return 0,false}
    // Exact original selected named cases; Always constant, broader
    // DomainAxiom and extension vertices held until their actual owner.
    switch vertex.(type){
    case *Vertices_Method:return int32(conf.Method()),true
    case *MethodSpec:return int32(conf.MethodSpec()),true
    case *Vertices_Function:return int32(conf.Function()),true
    case *FunctionSpec:return int32(conf.FunctionSig()),true
    case *PredicateBody:return int32(conf.Predicate()),true
    case *PredicateSig:return int32(conf.PredicateSig()),true
    case *Vertices_Field:return int32(conf.Field()),true
    case *Vertices_DomainType:return int32(conf.DomainType()),true
    case *DomainFunction:return int32(conf.DomainFunction()),true
    case *Vertices_DomainAxiom:return int32(conf.DomainAxiom()),true
    case *AlwaysT:return 0,true
    }
    return 0,false
 },func(a,b,c int32)(int32,bool){
    v,k:=sourceChopperDefaultMergePenalty(conf,a,b,c);if !k{return 0,false}
    if withoutForced&&v<1{v=1}
    return v,true
 })
}
type sourceChopperPenaltySingle[A any]struct{value A}
func sourceChopperPenaltyLift[A,B any](p *sourceChopperPenalty[B],f func(A)(B,bool))(*sourceChopperPenalty[A],bool){
 if !sourceChopperPenaltyKnown(p)||f==nil{return nil,false}
 // Original new SumPenalty(p, x => Some(f(x))) with Some converted
 // to a fresh Iterable.single, then generic Iterable.map to List.
 return sourceNewChopperPenalty(func(x A)(int32,bool){
    value,k:=f(x);if !k{return 0,false}
    o:=sourceoption.Some(value)
    single:=&sourceChopperPenaltySingle[B]{o.Get()}
    score,k:=p.penalty(single.value);if !k{return 0,false}
    mapped:=sourcewriterlist.Literal(score)
    var sum int32;mapped.Each(func(n int32){sum+=n});return sum,true
 },p.mergePenalty)
}
func sourceChopperPenaltySumLift[A,B any](p *sourceChopperPenalty[B],f func(A)(sourcewriterlist.List[B],bool))(*sourceChopperPenalty[A],bool){
 if !sourceChopperPenaltyKnown(p)||f==nil{return nil,false}
 // Original SumPenalty.penalty: f(x).map(p.penalty).sum, source
 // selected List actual complete map before second traversal.
 return sourceNewChopperPenalty(func(x A)(int32,bool){
    list,k:=f(x);if !k{return 0,false}
    scores,k:=sourcewriterlist.MapQualified(list,p.penalty);if !k{return 0,false}
    var sum int32;scores.Each(func(n int32){sum+=n});return sum,true
 },p.mergePenalty)
}
