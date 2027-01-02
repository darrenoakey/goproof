// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original selected AbstractDecider.start/stop.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
type sourceDeciderStartWitness struct{
 self *sourceDeciderStartWitness
 owner *DefaultDeciderT
 stack *sourcePathStackWitness
 functions *sourceBuiltinOrderedWitness[*FunctionDecl]
 parallelize func()(bool,bool)
 macroNameModule func()bool
 macroKeys *scalachamp.Ops[string]
 prover func()(string,bool)
 proverArgs func()(sourceoption.Option[string],bool)
}
func(w *sourceDeciderStartWitness)known(x *DefaultDeciderT)bool{return w!=nil&&w.self==w&&w.owner==x&&w.stack.known()&&w.functions.known()&&x.sourceDecider!=nil&&x.sourceDecider.witness.terms.known()&&w.functions.keys==x.sourceDecider.witness.terms.functionDecls&&w.parallelize!=nil&&w.macroNameModule!=nil&&w.macroKeys!=nil&&w.prover!=nil&&w.proverArgs!=nil}
type sourceDeciderStartOwner struct{
 self *DefaultDeciderT
 witness *sourceDeciderStartWitness
 path *LayeredPathConditionStack
 functions *sourceBuiltinOrderedSet[*FunctionDecl]
 macros sourcewritervec.SourceWriterEffectVector[*MacroDecl]
 names scalachamp.Set[string]
 started bool
}
func(o *sourceDeciderStartOwner)known(x *DefaultDeciderT)bool{
 if o==nil||o.self!=x||!o.witness.known(x)||x.sourceDecider.start!=o{return false}
 if o.path==nil{return x.pathConditions==nil&&!o.started}
 if x.pathConditions!=o.path||!sourcePathStackKnown(o.path){return false}
 if !o.started{return true}
 return o.functions.known()&&o.macros.Known()&&o.names.Valid()&&o.names.Factory()==scalachamp.HashSetFactory
}
func sourceDefaultDeciderBindStart(x *DefaultDeciderT,w *sourceDeciderStartWitness)bool{
 if !sourceDefaultDeciderKnown(x)||w==nil||w.self!=w||w.owner!=x||w.functions==nil||x.sourceDecider.start!=nil||x.sourceDecider.prover!=nil{return false}
 // Technical actual key-law binding before original start's empty set.
 authority:=x.sourceDecider.witness.terms
 if w.functions.keys==nil{if !sourceBuiltinInstallKeyLaw(w.functions,authority.functionDecls,sourceFunctionDeclKeyKnown){return false}}
 if !w.known(x){return false}
 x.sourceDecider.start=&sourceDeciderStartOwner{self:x,witness:w};return true
}
func sourceDefaultDeciderStart(x *DefaultDeciderT)bool{
 if !sourceDefaultDeciderKnown(x)||x.sourceDecider.start==nil||x.sourceDecider.prover!=nil{return false}
 o:=x.sourceDecider.start;w:=o.witness
 if o.path!=nil||o.started{return false}
 path,k:=sourceNewLayeredPathConditionStack(w.stack);if !k{return false}
 o.path=path;x.pathConditions=path
 parallel,k:=w.parallelize();if !k||parallel{return false}
 o.functions,k=sourceBuiltinOrderedEmpty(w.functions);if !k{return false}
 o.macros=sourcewritervec.EmptySourceVector[*MacroDecl]()
 if !w.macroNameModule(){return false}
 o.names,k=scalachamp.Empty(w.macroKeys,scalachamp.HashSetFactory);if !k{return false}
 // Original independent Config.prover and Config.proverArgs.
 name,k:=w.prover();if !k{return false}
 args,k:=w.proverArgs();if !k||!args.Known(){return false}
 result,k:=sourceDefaultDeciderCreateProver(x,name,args);if !k||!result.Known(){return false}
 // Original createProver result discarded by start's Unit.
 o.started=true;return o.known(x)
}
func sourceDefaultDeciderStop(x *DefaultDeciderT)bool{
 if !sourceDefaultDeciderKnown(x){return false}
 if x.sourceDecider.prover==nil{return true}
 return sourceZ3StopBound(x.sourceDecider.prover)
}
