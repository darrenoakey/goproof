// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Decider.scala274–296 selected actual push/pop/mark, same
// retained path stack and concrete stock Z3 run. Physical effects held.
package silicon
import "gobra-direct/viper/deps/sourceoption"
type sourceDeciderScopeWitness struct{
 self *sourceDeciderScopeWitness
 decider *DefaultDeciderT
 mark *sourcePathStackMarkWitness
 verifierConfig func()(*Config,bool)
 pushTimeout func(*Config)(sourceoption.Option[int32],bool)
 pushDefault func(*Z3ProverStdIOImpl)(int32,bool)
 popDefault func(*Z3ProverStdIOImpl)(int32,bool)
}
func(w *sourceDeciderScopeWitness)known(x *DefaultDeciderT)bool{
 if w==nil||w.self!=w||w.decider!=x||!sourceDefaultDeciderKnown(x)||x.sourceDecider.start==nil||!x.sourceDecider.start.started{return false}
 return w.mark.known(x.sourceDecider.start.path)&&w.verifierConfig!=nil&&w.pushTimeout!=nil&&w.pushDefault!=nil&&w.popDefault!=nil
}
func sourceDeciderPushScope(x *DefaultDeciderT,w *sourceDeciderScopeWitness)bool{
 if !w.known(x){return false}
 path,k:=x.pathConditions.(*LayeredPathConditionStack);if !k||path!=x.sourceDecider.start.path||!sourcePathStackPushScope(path,w.mark){return false}
 // Original _prover receiver before explicit named timeout expression
 // then omitted n default getter on same receiver.
 p,k:=x.prover_.(*Z3ProverStdIOImpl);if !k||p!=x.sourceDecider.prover{return false}
 c,k:=w.verifierConfig();if !k||c==nil{return false};timeout,k:=w.pushTimeout(c);if !k||!timeout.Known(){return false}
 n,k:=w.pushDefault(p);if !k||n!=1{return false}
 ops,k:=sourceZ3BoundOperations(p);return k&&sourceZ3Push(p.sourceStdIO.run,n,timeout,ops)
}
func sourceDeciderPopScope(x *DefaultDeciderT,w *sourceDeciderScopeWitness)bool{
 if !w.known(x){return false}
 // Original _prover.pop() before independent pathConditions.popScope.
 p,k:=x.prover_.(*Z3ProverStdIOImpl);if !k||p!=x.sourceDecider.prover{return false}
 n,k:=w.popDefault(p);if !k||n!=1{return false}
 ops,k:=sourceZ3BoundOperations(p);if !k||!sourceZ3Pop(p.sourceStdIO.run,n,ops){return false}
 path,k:=x.pathConditions.(*LayeredPathConditionStack);return k&&path==x.sourceDecider.start.path&&sourcePathStackPopScope(path)
}
func sourceDeciderPathMark(x *DefaultDeciderT,w *sourceDeciderScopeWitness)(int32,bool){
 if !w.known(x){return 0,false}
 path,k:=x.pathConditions.(*LayeredPathConditionStack);if !k||path!=x.sourceDecider.start.path{return 0,false}
 return sourcePathStackMark(path,w.mark)
}
