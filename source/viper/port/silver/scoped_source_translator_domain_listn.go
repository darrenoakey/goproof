// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Translator.scala746–763 retained domain parameter List
// zip with fully translated type arguments then direct Map builder.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTranslatorBuildDomainMapN(zipped sourcewriterlist.List[*sourceDomainTypeBinding])(ScopedSourceDomainTypeMapN,bool){
    var no ScopedSourceDomainTypeMapN
    if !zipped.Known(){return no,false}
    builder,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return no,false}
    // Reuse actual existing zipped Tuple2 values, no second pair map.
    if !sourcewriterlist.Forall(zipped,func(v *sourceDomainTypeBinding)bool{
        return v!=nil&&sourceDomainTypeKeyKnown(v.key)&&sourcePureFunctionNodeOwned(v.value)&&builder.Add(v.key,v.value)
    }){return no,false}
    return sourceDomainTypeMapNResult(builder.Result())
}
