// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala827–832 Domain copy retains original typeVars
// and interpretations, new functions/axioms actual groupMap Lists.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceChopperInverseDomainCopy(d *Domain,functions sourcewriterlist.List[*DomainFunc],axioms sourcewriterlist.List[DomainAxiom])(*Domain,bool){
 if !functions.Known()||!axioms.Known(){return nil,false}
 name:=d.Name();f,o,k:=scopedSourceDomainFields(d);if !k{return nil,false}
 if f.TypVars.list.Known(){return sourceNewListDomainWithInterpretation(name,ScopedSourceDomainListFields{Functions:functions,Axioms:axioms,TypVars:f.TypVars.list},o,d.Pos(),d.Info(),d.ErrT())}
 if !o.IsEmpty(){return nil,false}
 return NewScopedSourceMixedDomain(name,ScopedSourceMixedDomainFields{Functions:SourceDomainSeqList(functions),Axioms:SourceDomainSeqList(axioms),TypVars:f.TypVars},d.Pos(),d.Info(),d.ErrT())
}
