// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Identifier companion and selected SimpleIdentifier application.
package silicon
import "gobra-direct/viper/silver"
type sourceIdentifierModuleOwner struct{self *IdentifierObjT;witness *sourceIdentifierModuleWitness;defaultSeparator string}
type sourceIdentifierModuleWitness struct{
 self *sourceIdentifierModuleWitness
 access func(*IdentifierObjT)(firstInitialization,known bool)
 simpleCompanion func()bool // actual generated case-class module access
}
func(w *sourceIdentifierModuleWitness)known()bool{return w!=nil&&w.self==w&&w.access!=nil&&w.simpleCompanion!=nil}
func sourceIdentifierModule(w *sourceIdentifierModuleWitness)(*IdentifierObjT,bool){
 if !w.known(){return nil,false};x:=IdentifierObj
 first,k:=w.access(x);if !k{return nil,false}
 if first{if x.sourceIdentifier!=nil{return nil,false};x.sourceIdentifier=&sourceIdentifierModuleOwner{x,w,"@"}}
 return x,sourceIdentifierModuleKnown(x,w)
}
func sourceIdentifierModuleKnown(x *IdentifierObjT,w *sourceIdentifierModuleWitness)bool{return x!=nil&&x==IdentifierObj&&w.known()&&x.sourceIdentifier!=nil&&x.sourceIdentifier.self==x&&x.sourceIdentifier.witness==w&&x.sourceIdentifier.defaultSeparator=="@"}
func sourceIdentifierApply(x *IdentifierObjT,name string,w *sourceIdentifierModuleWitness)(Identifier,bool){
 if !sourceIdentifierModuleKnown(x,w)||!w.simpleCompanion(){return nil,false}
 return sourceNewSimpleIdentifier(name)
}
func(x *IdentifierObjT)requireOrdinaryIdentifierModule(){if x.sourceIdentifier!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Identifier module native entry held"})}}
