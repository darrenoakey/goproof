// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala70–111 chop/chopWithMetrics.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
type sourceChopperProgramsWithMetrics struct{programs sourcewritervec.SourceWriterEffectVector[*Program];metrics *sourceChopperMetrics}
func sourceChopperChopWithMetrics(p *Program,selection sourceoption.Option[sourceChopperMemberSelector],bound sourceoption.Option[int],penalty *sourceChopperPenalty[Vertex],pluginAware bool,effects *sourceChopperMetricEffects)(*sourceChopperProgramsWithMetrics,bool){
 graph,k:=sourceChopperToViperGraph(p,selection,pluginAware,sourceChopperInverse);if !k{return nil,false}
 cut,k:=sourceChopperBoundedCut(graph,bound,penalty,effects);if !k{return nil,false}
 // Original programs.flatMap(list => graph.unapply(list)); each
 // fresh Some's actual IterableOnce value consumed before next.
 var values []*Program
 for i:=0;i<cut.programs.Len();i++{o,k:=graph.unapply(cut.programs.At(i));if !k{return nil,false};if o.IsDefined(){values=append(values,o.Get())}}
 out,k:=sourcewritervec.BuildFrom(cut.programs,values);if !k{return nil,false};return &sourceChopperProgramsWithMetrics{out,cut.metrics},true
}
func sourceChopperChop(p *Program,selection sourceoption.Option[sourceChopperMemberSelector],bound sourceoption.Option[int],penalty Penalty[Vertex],pluginAware bool,effects *sourceChopperMetricEffects)(sourcewritervec.SourceWriterEffectVector[*Program],bool){
 qualified,k:=sourceChopperDefaultPenalty(penalty);if !k{return sourcewritervec.SourceWriterEffectVector[*Program]{},false};result,k:=sourceChopperChopWithMetrics(p,selection,bound,qualified,pluginAware,effects);if !k{return sourcewritervec.SourceWriterEffectVector[*Program]{},false};return result.programs,true
}
func sourceChopperChopSelection(p *Program,selection scalachamp.Set[string],pluginAware bool,effects *sourceChopperMetricEffects)(sourceoption.Option[*Program],bool){
 if !selection.Valid(){return sourceoption.Option[*Program]{},false}
 selector:=sourceoption.Some[sourceChopperMemberSelector](func(m Member)(bool,bool){return selection.Contains(m.Name())})
 // Original second overload default bound Some(1), default penalty.
 bound:=sourceoption.Some(1)
 qualified,k:=sourceChopperDefaultPenalty(Default);if !k{return sourceoption.Option[*Program]{},false}
 result,k:=sourceChopperChopWithMetrics(p,selector,bound,qualified,pluginAware,effects);if !k{return sourceoption.Option[*Program]{},false}
 if result.programs.Len()==0{return sourceoption.None[*Program](),true};return sourceoption.Some(result.programs.At(0)),true
}
