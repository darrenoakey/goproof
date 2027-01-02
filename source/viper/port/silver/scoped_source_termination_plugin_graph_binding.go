// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationPlugin.scala282–290, FunctionCheck306 and
// MethodCheck265 graph lazy boundaries. Technical source custody
// binding, not a substitute for actual JVM class/supplier/identity.
package silver
type sourceTerminationGraphWitness struct{
 owner *TerminationPlugin
 function *sourceFunctionGraphRuntimeWitness
 method *sourceMethodGraphRuntimeWitness
}
func sourceTerminationGraphWitnessKnown(w *sourceTerminationGraphWitness,x *TerminationPlugin)bool{
 return w!=nil&&w.owner==x&&w.function!=nil&&w.function.createSupplier!=nil&&w.function.identityHash!=nil&&w.function.present!=nil&&w.method!=nil&&w.method.createSupplier!=nil&&w.method.identityHash!=nil&&w.method.present==w.function.present
}
func sourceBindTerminationPluginGraphs(x *TerminationPlugin,w *sourceTerminationGraphWitness)bool{
 o,k:=sourceDefaultPluginFields(x);if !k||!sourceTerminationGraphWitnessKnown(w,x){return false}
 if o.terminationGraph!=nil{return o.terminationGraph==w}
 o.terminationGraph=w;return true
}
func sourceBindTerminationGraphTrafo(t *Trafo,x *TerminationPlugin,w *sourceTerminationGraphWitness)bool{
 o,k:=sourceDefaultPluginFields(x);if !k||o.terminationGraph!=w||!sourceTerminationGraphWitnessKnown(w,x){return false}
 // These are deferred source factory closures only. Actual graph
 // construction and SupplierUtil.createSupplier occur at original
 // FunctionCheck/MethodCheck Lazy first demand independently.
 function,k:=sourceFunctionDefaultGraphFactory(w.function);if !k{return false}
 method,k:=sourceMethodDefaultGraphFactory(w.method);if !k{return false}
 return sourceBindTerminationProofWitness(t,&sourceFunctionProofWitness{graph:function})&&sourceBindMethodGraphWitness(t,method)
}
