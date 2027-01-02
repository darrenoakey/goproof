// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DependencyAnalysisInfo.scala74 EvalStackDependencyAnalysisJoin,
// actual independently retained enum modules, selected Sink/Up, Source/Down.
package silver
type ScopedSourceSiliconEvalStackJoinWitness struct{
 Companion,CaseClass func()bool
 Enum *ScopedSourceSiliconJoinEnumWitness
}
type sourceEvalStackJoinOwner struct{
 self *EvalStackDependencyAnalysisJoin
 w *ScopedSourceSiliconEvalStackJoinWitness
 join,edge *sourceDependencyEnumValue
 pre bool
}
func ScopedSourceSiliconEvalStackJoinKnown(x *EvalStackDependencyAnalysisJoin)bool{
 if x==nil||x.sourceEvalStackJoin==nil{return false};o:=x.sourceEvalStackJoin
 if o.self!=x||x.Self()!=x||o.w==nil||o.w.Companion==nil||o.w.CaseClass==nil||o.join==nil||o.edge==nil||!sourceDependencyEnumKnown(o.join.outer)||!sourceDependencyEnumKnown(o.edge.outer)||o.join.outer.kind!="JoinType"||o.edge.outer.kind!="EdgeType"||o.join.outer.witness!=o.w.Enum||o.edge.outer.witness!=o.w.Enum||x.joinType!=o.join.raw||x.edgeType!=o.edge.raw{return false}
 if o.pre{return o.join.outer.values[1]==o.join&&o.edge.outer.values[0]==o.edge};return o.join.outer.values[0]==o.join&&o.edge.outer.values[1]==o.edge
}
func(x *EvalStackDependencyAnalysisJoin)requireOrdinaryEvalStackJoin(){if x.sourceEvalStackJoin!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source EvalStackDependencyAnalysisJoin native enum/product held"})}}
func(x *EvalStackDependencyAnalysisJoin)Comment()[]string{x.requireOrdinaryEvalStackJoin();return x.DependencyAnalysisJoinInfoBase.Comment()}
func(x *EvalStackDependencyAnalysisJoin)IsCached()bool{if x.sourceEvalStackJoin!=nil&&!ScopedSourceSiliconEvalStackJoinKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"invalid source EvalStackDependencyAnalysisJoin"})};return x.DependencyAnalysisJoinInfoBase.IsCached()}
func ScopedSourceSiliconEvalStackJoin(pre bool,w *ScopedSourceSiliconEvalStackJoinWitness)(*EvalStackDependencyAnalysisJoin,bool){
 if w==nil||w.Companion==nil||w.CaseClass==nil||!w.Companion(){return nil,false}
 // Original independent actual JoinType getter then EdgeType getter.
 j,k:=sourceDependencyEnumAccess("JoinType",w.Enum);if !k{return nil,false}
 join:=j.values[0];if pre{join=j.values[1]}
 e,k:=sourceDependencyEnumAccess("EdgeType",w.Enum);if !k{return nil,false}
 edge:=e.values[1];if pre{edge=e.values[0]}
 if !w.CaseClass(){return nil,false}
 x:=&EvalStackDependencyAnalysisJoin{joinType:join.raw,edgeType:edge.raw};x.InitSelf(x)
 x.sourceEvalStackJoin=&sourceEvalStackJoinOwner{self:x,w:w,join:join,edge:edge,pre:pre}
 return x,ScopedSourceSiliconEvalStackJoinKnown(x)
}
