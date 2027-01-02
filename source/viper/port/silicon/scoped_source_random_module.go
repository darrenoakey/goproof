// Selected Scala2.13.18 util.Random companion module and delegation.
// Apache-2.0 original source; publication held.
package silicon
type sourceScalaRandomModuleOwner struct{self *sourceScalaRandomModuleOwner;random *sourceScalaRandom;effects *sourceJavaRandomEffects}
type sourceScalaRandomModuleWitness struct{
 self *sourceScalaRandomModuleWitness
 effects *sourceJavaRandomEffects
 access func()(firstInitialization,known bool)
}
var sourceScalaRandomModule *sourceScalaRandomModuleOwner
func(w *sourceScalaRandomModuleWitness)known()bool{return w!=nil&&w.self==w&&w.effects.known()&&w.access!=nil}
func sourceScalaRandomModuleValue(w *sourceScalaRandomModuleWitness)(*sourceScalaRandom,bool){
 if !w.known(){return nil,false}
 first,k:=w.access();if !k{return nil,false}
 if first{
  if sourceScalaRandomModule!=nil{return nil,false}
  // Original object Random extends Random: actual no-arg superclass
  // constructor before publishing stable module. Other methods held.
  r,k:=sourceNewScalaRandom(w.effects);if !k{return nil,false}
  owner:=&sourceScalaRandomModuleOwner{random:r,effects:w.effects};owner.self=owner;sourceScalaRandomModule=owner
 }
 o:=sourceScalaRandomModule
 if o==nil||o.self!=o||o.effects!=w.effects||o.random==nil||o.random.self!=o.random||!sourceJavaRandomKnown(o.random.java)||o.random.java.effects!=w.effects{return nil,false}
 return o.random,true
}
