// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2021 ETH Zurich.
// Actual TerminationDomainTransformer.scala45–64 source tuple
// map/flatten/distinct/map/distinct and independent contains/map.
// Existing visitor traversal/intermediate native projection held.
package transformers
import(
    "strings"
    "unicode/utf8"
    "gobra-direct/util"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/silver"
)
func sourceTerminationImports(p *silver.Program)(string,bool){
    // Original outer Node.deepCollect source Seq(root).flatMap,
    // no native subtree projection or fabricated result List.
    measureTypes,known:=silver.ScopedSourceTerminationMeasureTypes(p)
    if !known{return "",false}
    containsTerminationChecks:=!measureTypes.IsEmpty()
    flattened,known:=sourcewriterlist.FlatMapSeq(measureTypes,func(t silver.ScopedSourceMeasureTypes)(sourcewriterlist.List[silver.Type],sourcewritervec.SourceWriterEffectVector[silver.Type],bool){return t.Collection()})
    if !known{return "",false}
    seen:=newSourceMeasureSeen(sourceMeasureTypeHash,sourceMeasureTypeEqual)
    distinct,known:=sourcewriterlist.DistinctQualified(flattened,seen.add);if !known{return "",false}
    mapped:=sourcewriterlist.Map(distinct,type2Import)
    names:=newSourceMeasureSeen(util.ScalaUTF16StringHash,func(a,b string)(bool,bool){
        if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false};return a==b,true
    })
    importsForMeasureTypes,known:=sourcewriterlist.DistinctQualified(mapped,names.add);if !known{return "",false}
    imports:=importsForMeasureTypes
    if importsForMeasureTypes.IsEmpty(){
        if containsTerminationChecks{imports=sourcewriterlist.Literal(declarationImport)}else{imports=sourcewriterlist.Nil[string]()}
    }
    // Original .contains(allImport) stored String equals queried
    // and stops at first match. Actual selected strings are stable.
    importsAll:=!sourcewriterlist.Forall(imports,func(n string)bool{return n!=allImport})
    filteredImports:=imports
    if importsAll{filteredImports=sourcewriterlist.Literal(allImport)}
    lines:=sourcewriterlist.Map(filteredImports,func(p string)string{return "import <"+p+">"})
    return strings.Join(lines.Values(),"\n"),true
}
