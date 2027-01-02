// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original GenericAxiomRewriter superclass eta field and concrete
// AxiomRewriter eager SimpleArithmeticSolver object.
package silicon
import "gobra-direct/viper/silver"
type sourceAxiomRewriterWitness struct{
 self *sourceAxiomRewriterWitness
 triggerSetEta func()(any,bool)
 solverModule func()(any,bool)
 knownEta,knownSolver func(any)bool
}
func(w *sourceAxiomRewriterWitness)known()bool{return w!=nil&&w.self==w&&w.triggerSetEta!=nil&&w.solverModule!=nil&&w.knownEta!=nil&&w.knownSolver!=nil}
type sourceAxiomRewriterOwner struct{self *AxiomRewriter;counter *Counter;generator *TriggerGenerator;solver any;w *sourceAxiomRewriterWitness}
func sourceNewAxiomRewriter(counter *Counter,g *TriggerGenerator,w *sourceAxiomRewriterWitness)(*AxiomRewriter,bool){
 if !sourceCounterKnown(counter)||!sourceTriggerGeneratorKnown(g)||!w.known(){return nil,false}
 x:=&AxiomRewriter{counter:counter,triggerGenerator:g};x.InitSelf(x)
 if !silver.ScopedSourceInitGenericAxiomRewriter(&x.GenericAxiomRewriterBase,x,w.triggerSetEta,w.knownEta){return nil,false}
 solver,k:=w.solverModule();if !k||!w.knownSolver(solver){return nil,false}
 x.sourceRewriter=&sourceAxiomRewriterOwner{x,counter,g,solver,w}
 return x,sourceAxiomRewriterKnown(x)
}
func sourceAxiomRewriterKnown(x *AxiomRewriter)bool{
 if x==nil||x.Self()!=x||x.sourceRewriter==nil{return false};o:=x.sourceRewriter
 return o.self==x&&o.w.known()&&sourceCounterKnown(o.counter)&&o.counter==x.counter&&sourceTriggerGeneratorKnown(o.generator)&&x.triggerGenerator==o.generator&&o.w.knownSolver(o.solver)&&silver.ScopedSourceGenericAxiomRewriterKnown(&x.GenericAxiomRewriterBase,x)
}
func(x *AxiomRewriter)requireOrdinarySourceAxiomRewriter(){if x.sourceRewriter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected AxiomRewriter native method held"})}}
