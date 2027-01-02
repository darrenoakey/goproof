// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual source FunctionRecorderHandler initial fields. The erased canonical
// Map0 and InsertionOrderedSet.empty occurrences must be witnessed, not
// synthesized from an empty native map or a typed slice.
package silicon
import "gobra-direct/viper/silver"
type sourceRecorderHandlerEmptyWitness struct{
 self *sourceRecorderHandlerEmptyWitness
 mapEmpty func()(any,bool)
 setEmpty func()(any,bool)
 same func(any,any)(bool,bool)
}
type sourceRecorderHandlerOwner struct{
 self any;base *FunctionRecorderHandlerBase
 witness *sourceRecorderHandlerEmptyWitness
 mergeStarted bool
 locToSnap,fappToSnap any
 freshFvfsAndDomains,freshPermMaps,freshFieldInvs,freshConstrainedVars,freshConstraints,freshSnapshots,freshPathSymbols,freshMacros,freshSymbolsAcrossAllPhases any
}
func(w *sourceRecorderHandlerEmptyWitness)known()bool{return w!=nil&&w.self==w&&w.mapEmpty!=nil&&w.setEmpty!=nil&&w.same!=nil}
func sourceInitFunctionRecorderHandler(b *FunctionRecorderHandlerBase,self any,w *sourceRecorderHandlerEmptyWitness)bool{
 if b==nil||self==nil||b.sourceRecorderHandler!=nil||!w.known(){return false}
 b.InitSelf(self);o:=&sourceRecorderHandlerOwner{self:self,base:b,witness:w}
 loc,k:=w.mapEmpty();if !k||loc==nil{return false};o.locToSnap=loc
 fapp,k:=w.mapEmpty();if !k||fapp==nil{return false};same,k:=w.same(loc,fapp);if !k||!same{return false};o.fappToSnap=fapp
 // Nine original independently demanded generic empty fields, same
 // actual erased immutable singleton across different type parameters.
 var first any
 for _,field:=range []*any{&o.freshFvfsAndDomains,&o.freshPermMaps,&o.freshFieldInvs,&o.freshConstrainedVars,&o.freshConstraints,&o.freshSnapshots,&o.freshPathSymbols,&o.freshMacros,&o.freshSymbolsAcrossAllPhases}{
  value,k:=w.setEmpty();if !k||value==nil{return false};if first==nil{first=value}else{same,k:=w.same(first,value);if !k||!same{return false}};*field=value
 }
 b.sourceRecorderHandler=o;return true
}
func sourceRecorderHandlerInitiallyKnown(b *FunctionRecorderHandlerBase,self any)bool{
 if b==nil||self==nil||b.sourceRecorderHandler==nil{return false};o:=b.sourceRecorderHandler
 if o.base!=b||o.mergeStarted||!o.witness.known(){return false};w:=o.witness
 same,k:=w.same(o.self,self);if !k||!same{return false};same,k=w.same(b.Self(),self);if !k||!same{return false}
 same,k=w.same(o.locToSnap,o.fappToSnap);if !k||!same{return false}
 for _,v:=range []any{o.freshPermMaps,o.freshFieldInvs,o.freshConstrainedVars,o.freshConstraints,o.freshSnapshots,o.freshPathSymbols,o.freshMacros,o.freshSymbolsAcrossAllPhases}{same,k:=w.same(o.freshFvfsAndDomains,v);if !k||!same{return false}}
 return true
}
func(b *FunctionRecorderHandlerBase)requireOrdinaryRecorderHandler(){if b.sourceRecorderHandler!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionRecorderHandler native entry held"})}}
