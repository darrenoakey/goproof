// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala723 actual selected immutable Map0 substitution
// product plus original strict List.distinct source callback law.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceParserEmptySubstitutionOwnerOf(s PTypeSubstitution)(*sourceEmptyTypeSubstitutionOwner,bool){
    concrete,ok:=s.(*PTypeSubstitutionImpl);if !ok{return nil,false}
    return sourceEmptyTypeSubstitutionFields(&concrete.PTypeSubstitutionBase)
}
func sourceParserEmptySubstitutionEqual(a,b PTypeSubstitution)(bool,bool){
    aa,known:=sourceParserEmptySubstitutionOwnerOf(a);if !known{return false,false}
    bb,known:=sourceParserEmptySubstitutionOwnerOf(b);if !known{return false,false}
    if aa.self==bb.self{return true,true}
    // Actual Scala generated primitive-first equality then Map0.
    if aa.generalise!=bb.generalise{return false,true}
    return aa.map0==bb.map0,true
}
func sourceParserEmptySubstitutionHash(s PTypeSubstitution)(uint32,bool){
    o,known:=sourceParserEmptySubstitutionOwnerOf(s);if !known{return 0,false}
    var flag uint32=1237
    if o.generalise{flag=1231}
    return scalavalue.ScalaCaseClassValueHash("PTypeSubstitution",scalavalue.ScalaMapValueHash(nil),flag)
}
func sourceParserDistinctEmptySubstitutions(v sourcewriterlist.List[PTypeSubstitution])(sourcewriterlist.List[PTypeSubstitution],bool){
    var no sourcewriterlist.List[PTypeSubstitution]
    if !v.Known(){return no,false}
    ops,known:=scalachamp.NewOps(sourceParserEmptySubstitutionHash,sourceParserEmptySubstitutionEqual,func(a,b PTypeSubstitution)(bool,bool){
        aa,k:=sourceParserEmptySubstitutionOwnerOf(a);if !k{return false,false}
        bb,k:=sourceParserEmptySubstitutionOwnerOf(b);if !k{return false,false}
        return aa.self==bb.self,true
    });if !known{return no,false}
    seen,known:=scalachamp.NewSourceDistinctSet(ops);if !known{return no,false}
    return sourcewriterlist.DistinctQualified(v,seen.Add)
}
