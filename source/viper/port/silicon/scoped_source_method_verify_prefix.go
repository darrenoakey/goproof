// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// MethodSupporter.scala51–73 selected actual verify prefix; pending
// until source Store/State/locally body and result construction.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceMethodVerifyPrefixWitness struct{
 self *sourceMethodVerifyPrefixWitness
 supporter *DefaultMethodSupporterT
 logger func(*DefaultMethodSupporterT)(*logging.Logger,bool)
 debug func(*logging.Logger,func()(string,bool))bool
 annotations *sourceInitialAnnotationModesWitness
 mapModule func()bool
 openLog func(*DefaultMethodSupporterT,*silver.Method)bool
 cfg *silver.ScopedSourceCfgStatementEffects
}
func(w *sourceMethodVerifyPrefixWitness)known(x *DefaultMethodSupporterT)bool{
 return w!=nil&&w.self==w&&w.supporter==x&&sourceMethodSupporterKnown(x)&&w.logger!=nil&&w.debug!=nil&&w.annotations.known()&&w.mapModule!=nil&&w.openLog!=nil&&w.cfg!=nil
}
type sourceMethodVerifyPrefixOwner struct{
 self *sourceMethodVerifyPrefixOwner
 w *sourceMethodVerifyPrefixWitness
 state *State;method *silver.Method
 pres,posts silver.SourceDomainSeq[silver.Exp]
 body *silver.SilverCfg
}
func sourceMethodVerifyPrefix(x *DefaultMethodSupporterT,s *State,m *silver.Method,w *sourceMethodVerifyPrefixWitness)(*sourceMethodVerifyPrefixOwner,bool){
 if !w.known(x)||!sourceMethodQueuedStateKnown(s)||s.sourceInitialState.queuedMethod.method!=m||!silver.ScopedSourceSiliconInitialStateMemberKnown(m){return nil,false}
 worker,k:=x.verifier.(*WorkerVerifierImpl);if !k||!sourceWorkerVerifierKnown(&worker.WorkerVerifierBase){return nil,false}
 logger,k:=w.logger(x);if !k||logger==nil||!w.debug(logger,func()(string,bool){return "\n\n---------- METHOD "+m.Name()+"----------\n",true}){return nil,false}
 d,k:=worker.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d){return nil,false}
 p,k:=d.Prover().(*Z3ProverStdIOImpl);if !k||p!=d.sourceDecider.prover{return nil,false}
 if _,k:=sourceZ3BoundOperations(p);!k{return nil,false}
 p.Comment(func()string{return "---------- "+m.Name()+" ----------"})
 // Original AnnotationSupporter receiver before method/reporter args.
 ann,k:=w.annotations.module();if !k||ann!=AnnotationSupporter{return nil,false}
 reporter:=worker.Reporter();if reporter==nil{return nil,false}
 _,found,k:=sourceInitialAnnotationValues(m,ann.ProverConfigAnnotation,w.annotations);if !k||found||!w.mapModule(){return nil,false}
 opts:=scala21318treeseqmap.EmptyConfigMap()
 d,k=worker.Decider().(*DefaultDeciderT);if !k||!sourceDefaultDeciderKnown(d)||!sourceDefaultDeciderSetProverOptions(d,opts)||!w.openLog(x,m){return nil,false}
 pres,k:=silver.ScopedSourceSiliconMethodPres(m);if !k{return nil,false}
 posts,k:=silver.ScopedSourceSiliconMethodPosts(m);if !k{return nil,false}
 ast,k:=silver.ScopedSourceSiliconMethodBodyOrAssumeFalse(m);if !k{return nil,false}
 body,k:=silver.ScopedSourceStatementToCfgDefaults(ast,w.cfg);if !k{return nil,false}
 ignored,k:=silver.ScopedSourceCfgIgnoredInvLabels(body);if !k||!ignored.IsEmpty(){return nil,false}
 o:=&sourceMethodVerifyPrefixOwner{w:w,state:s,method:m,pres:pres,posts:posts,body:body};o.self=o
 return o,true
}
