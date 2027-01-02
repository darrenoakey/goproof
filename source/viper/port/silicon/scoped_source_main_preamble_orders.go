// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original DefaultMainVerifier.scala analysis/sort/wrapper/symbol/axiom
// five independent eager Seq fields, actual retained contributors.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceMainPreambleOrderWitness struct{
 self *sourceMainPreambleOrderWitness;verifier DefaultMainVerifier
 component func(DefaultMainVerifier,string)(any,bool) // actual concrete original contributor receiver
 knownComponent func(any)bool
 seqModule func()bool
 varargs func([]any)bool
}
func(w *sourceMainPreambleOrderWitness)known(v DefaultMainVerifier)bool{return w!=nil&&w.self==w&&v!=nil&&w.verifier==v&&w.component!=nil&&w.knownComponent!=nil&&w.seqModule!=nil&&w.varargs!=nil}
type sourceMainPreambleOrders struct{
 self *sourceMainPreambleOrders;verifier DefaultMainVerifier;witness *sourceMainPreambleOrderWitness
 analysis,sorts,wrappers,symbols,axioms sourcewriterlist.List[any]
 retained [5]sourcewriterlist.List[any]
}
func sourceMainPreambleOrder(v DefaultMainVerifier,w *sourceMainPreambleOrderWitness,symbols bool)(sourcewriterlist.List[any],bool){
 if !w.known(v)||!w.seqModule(){return sourcewriterlist.List[any]{},false}
 // Original all arguments evaluated before the actual Seq/List factory.
 names:=[]string{"sequencesContributor","setsContributor","multisetsContributor","mapsContributor","domainsContributor","fieldValueFunctionsContributor","heapFunctionsContributor","predicateAndWandSnapFunctionsContributor","magicWandSnapFunctionsContributor","functionsSupporter","predicateSupporter"}
 if symbols{names[0]="setsContributor";names[1]="multisetsContributor";names[2]="sequencesContributor"}
 values:=make([]any,len(names));for i,name:=range names{component,k:=w.component(v,name);if !k||component==nil||!w.knownComponent(component){return sourcewriterlist.List[any]{},false};values[i]=component}
 if !w.varargs(values){return sourcewriterlist.List[any]{},false};return sourcewriterlist.Literal(values...),true
}
func sourceMainNewPreambleOrders(v DefaultMainVerifier,w *sourceMainPreambleOrderWitness)(*sourceMainPreambleOrders,bool){
 if !w.known(v){return nil,false}
 // Original five independent field initializers, including repeated
 // virtual getter/module demands. Concrete setter/constructor wiring held.
 analysis,k:=sourceMainPreambleOrder(v,w,false);if !k{return nil,false}
 sorts,k:=sourceMainPreambleOrder(v,w,false);if !k{return nil,false}
 wrappers,k:=sourceMainPreambleOrder(v,w,false);if !k{return nil,false}
 symbols,k:=sourceMainPreambleOrder(v,w,true);if !k{return nil,false}
 axioms,k:=sourceMainPreambleOrder(v,w,false);if !k{return nil,false}
 o:=&sourceMainPreambleOrders{verifier:v,witness:w,analysis:analysis,sorts:sorts,wrappers:wrappers,symbols:symbols,axioms:axioms,retained:[5]sourcewriterlist.List[any]{analysis,sorts,wrappers,symbols,axioms}};o.self=o;return o,true
}
func sourceMainPreambleOrdersKnown(o *sourceMainPreambleOrders,v DefaultMainVerifier)bool{
 if o==nil||o.self!=o||o.verifier!=v||!o.witness.known(v){return false}
 for i,items:=range []sourcewriterlist.List[any]{o.analysis,o.sorts,o.wrappers,o.symbols,o.axioms}{same,k:=sourcewriterlist.Same(items,o.retained[i]);if !k||!same||items.Len()!=11||!sourcewriterlist.Forall(items,o.witness.knownComponent){return false}}
 return true
}
