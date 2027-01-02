// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala705–712 separate positive domain call renaming
// and extra vars source collection producers. Actual mutable stores
// between these independent callbacks are caller responsibility.
package silver
import(
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceTypeCheckerDomainCallRenaming(f *PDomainFunction)(sourcewriterlist.List[*PTypeVarDecl],*PTypeRenaming,bool){
    var no sourcewriterlist.List[*PTypeVarDecl]
    domain,known:=sourceParserAncestorDomain(f);if !known||domain.IsEmpty(){return no,nil,false}
    d:=domain.Get()
    vars,known:=sourcePDomainTypVars(d);if !known{return no,nil,false}
    names,known:=sourcewriterlist.MapQualified(vars,func(v *PTypeVarDecl)(string,bool){
        if !sourcePNodeOwned(v){return "",false}
        id:=v.Idndef();if !sourcePNodeOwned(id){return "",false}
        return id.Name(),true
    });if !known{return no,nil,false}
    keys,known:=sourceDeclarationMapKeys();if !known{return no,nil,false}
    seen,known:=scalachamp.NewSourceDistinctSet(keys);if !known{return no,nil,false}
    distinct,known:=sourcewriterlist.DistinctQualified(names,seen.Add);if !known{return no,nil,false}
    id:=d.Idndef();if !sourcePNodeOwned(id){return no,nil,false}
    name:=sourceoption.Some(id.Name())
    // Selected positive actual renaming; empty original superclass
    // construction is still technical in the retained primitive.
    rename,known:=sourceParserFreshTypeSubstitution(distinct,name);if !known{return no,nil,false}
    return vars,rename,true
}
func sourceTypeCheckerDomainCallExtra(vars sourcewriterlist.List[*PTypeVarDecl])(scalachamp.Set[*PDomainType],bool){
    var no scalachamp.Set[*PDomainType]
    // Independent strict map of each type var, after caller stores
    // the fresh Some(renaming), before independent toSet builder.
    mapped,known:=sourcewriterlist.MapQualified(vars,func(v *PTypeVarDecl)(*PDomainType,bool){
        if !sourcePNodeOwned(v){return nil,false}
        id:=v.Idndef();if !sourcePNodeOwned(id){return nil,false}
        return sourceParserTypeVar(id.Name()),true
    });if !known{return no,false}
    builder,known:=scalachamp.NewBuilder(sourceParserOpTypeSetOps,scalachamp.SetFactory);if !known{return no,false}
    if !sourcewriterlist.Forall(mapped,builder.Add){return no,false}
    return builder.Result(),true
}
