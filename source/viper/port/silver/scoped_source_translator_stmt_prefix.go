// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala200–214/380–391 actual selected unannotated
// statement extraction Tuple2 with canonical immutable Map().
package silver
type sourceStmtAnnotationPair struct{
    statement PStmt
    annotation *scopedSourceDomainMap0Cell
}
func sourceTranslatorStmtPrefix(p PStmt)(PStmt,Info,bool){
    if !sourcePNodeOwned(p){return nil,nil,false}
    if _,annotated:=p.(*PAnnotatedStmt);annotated{return nil,nil,false}
    // Original extractAnnotationFromStmt default fresh tuple,
    // actual erased canonical Map0 (not a native map observation).
    extracted:=&sourceStmtAnnotationPair{p,scopedSourceDomainMap0}
    sourceInfo,k:=sourceNewParsedPNodeInfo(p);if !k{return nil,nil,false}
    if extracted.annotation!=scopedSourceDomainMap0{return nil,nil,false}
    // Original annotations.isEmpty selected actual singleton.
    return extracted.statement,sourceInfo,true
}
