// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SymbolConverter.scala selected DomainType/BackendType.
package silver
func ScopedSourceSiliconDomainSortName(d *DomainType)(string,bool){
 concrete,k:=sourceSelectedTypeConcrete(d);if !k||!concrete{return "",false}
 // Original successful assertion does not evaluate diagnostic text;
 // independent dt.toString via Node FastPrettyPrinter default width.
 doc,k:=sourcePrettyType(d,make(map[Type]bool));if !k{return "",false}
 return sourcePrettyLayout(75,doc),true
}
func ScopedSourceSiliconBackendSortName(d *BackendType)(string,bool){
 if !sourceBackendTypeKnown(d){return "",false}
 m:=d.sourceBackendType.interpretations.source
 // Original contains guard then independent Map.apply on actual same
 // source interpretation map. Missing SMTLIB diagnostic held.
 contains,k:=m.Contains("SMTLIB");if !k||!contains{return "",false}
 return m.ApplyQualified("SMTLIB")
}
