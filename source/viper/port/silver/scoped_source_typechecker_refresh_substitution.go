// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala625–631 actual selected refreshWith.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/scalachamp"
)
func sourceTypeCheckerRefreshWith(ts PTypeSubstitution,rts *PTypeRenaming)(*PTypeSubstitutionImpl,bool){
    o,known:=sourceParserSubProductOf(ts);if !known{return nil,false}
    if !ts.IsFullyReduced(){return nil,false}
    if _,known:=sourceParserRenamingFields(rts);!known||!rts.IsFullyReduced(){return nil,false}
    // Original PTypeSubstitution.map[B] generic non-pair Iterable
    // builder then .toSeq (= actual List), NOT Map.map pair overload.
    // Independent new PTypeSubstitution(seq.toMap) follows full map.
    mapped:=sourcewriterlist.Nil[*sourceParserSubBinding]()
    if o.positive!=nil{
        mapped,known=sourcewriterlist.MapEntriesQualified(o.positive.source,func(e scalachamp.MapEntry[string,PType])(*sourceParserSubBinding,bool){
            input:=&sourceParserSubBinding{e.Key,e.Value}
            key,known:=sourceParserRenamingName(rts,input.key);if !known{return nil,false}
            value,known:=sourceParserSelectedSubstitute(input.value,rts);if !known{return nil,false}
            return &sourceParserSubBinding{key,value},true
        });if !known{return nil,false}
    }
    actual,known:=sourceNewParserSubMap(mapped);if !known{return nil,false}
    return sourceNewParserTypeSubstitution(actual,false)
}
