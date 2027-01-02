// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceFunctionDataApplications struct{
 self *sourceFunctionDataApplications;prefix *sourceFunctionDataPrefix
 function,limited,trigger,precondition *App
}
func sourceFunctionDataApplicationArgs(o *sourceFunctionDataPrefix,withState bool)(sourcewriterlist.List[Term],bool){
 // Original independent Map.values and actual toSeq before List ++.
 view,k:=o.formalArgs.ValuesView();if !k{return sourcewriterlist.List[Term]{},false}
 values,k:=view.ToSeq();if !k{return sourcewriterlist.List[Term]{},false}
 if withState{values=sourcewriterlist.Concat(o.stateArgs,values)}
 return sourcewriterlist.CovariantView[*Var,Term](values)
}
func sourceFunctionDataBuildApplications(o *sourceFunctionDataPrefix,w *sourceAppFactoryEffects)(*sourceFunctionDataApplications,bool){
 if !sourceFunctionDataPrefixKnown(o)||o.arguments==nil||o.analysis==nil||o.applications!=nil||!w.known()||w.factories!=o.effects.versions.factories{return nil,false}
 a:=&sourceFunctionDataApplications{prefix:o};a.self=a
 // Original independent App module receiver before each argument list.
 if !sourceSelectedFactoryModule(AppObj,w.factories){return nil,false};args,k:=sourceFunctionDataApplicationArgs(o,true);if !k{return nil,false};a.function,k=sourceAppApply(AppObj,o.function,args,w);if !k{return nil,false}
 if !sourceSelectedFactoryModule(AppObj,w.factories){return nil,false};args,k=sourceFunctionDataApplicationArgs(o,true);if !k{return nil,false};a.limited,k=sourceAppApply(AppObj,o.limited,args,w);if !k{return nil,false}
 if !sourceSelectedFactoryModule(AppObj,w.factories){return nil,false};args,k=sourceFunctionDataApplicationArgs(o,false);if !k{return nil,false};a.trigger,k=sourceAppApply(AppObj,o.stateless,args,w);if !k{return nil,false}
 if !sourceSelectedFactoryModule(AppObj,w.factories){return nil,false};args,k=sourceFunctionDataApplicationArgs(o,true);if !k{return nil,false};a.precondition,k=sourceAppApply(AppObj,o.precondition,args,w);if !k{return nil,false}
 o.applications=a;return a,true
}
