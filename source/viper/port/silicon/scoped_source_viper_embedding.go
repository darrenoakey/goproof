// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Utils.scala278–282 ViperEmbedding.
package silicon
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/silver")
type sourceViperEmbeddingOwner struct{self *ViperEmbedding;embeddedSort Sort}
func sourceNewViperEmbedding(sort Sort)(*ViperEmbedding,bool){
 if !sourceSortKnown(sort){return nil,false}
 x:=&ViperEmbedding{embeddedSort:sort};x.InitSelf(x);x.sourceEmbedded=&sourceViperEmbeddingOwner{x,sort};return x,true
}
func sourceViperEmbeddingKnown(x *ViperEmbedding)bool{return x!=nil&&x.Self()==x&&x.sourceEmbedded!=nil&&x.sourceEmbedded.self==x&&x.sourceEmbedded.embeddedSort==x.embeddedSort&&sourceSortKnown(x.embeddedSort)}
func sourceViperEmbeddingString(x *ViperEmbedding)(string,bool){
 if !sourceViperEmbeddingKnown(x){return "",false}
 sort,k:=sourceSortString(x.sourceEmbedded.embeddedSort);if !k{return "",false}
 return "ViperEmbedding(sorts."+sort+")",true
}
func sourceViperEmbeddingEqual(a,b *ViperEmbedding)(bool,bool){
 if !sourceViperEmbeddingKnown(a)||!sourceViperEmbeddingKnown(b){return false,false};if a==b{return true,true}
 return sourceSortEqual(a.sourceEmbedded.embeddedSort,b.sourceEmbedded.embeddedSort)
}
func sourceViperEmbeddingHash(x *ViperEmbedding)(uint32,bool){
 if !sourceViperEmbeddingKnown(x){return 0,false}
 h,k:=sourceSortHash(x.sourceEmbedded.embeddedSort);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("ViperEmbedding",h)
}

// Actual source reciprocal marker and concrete case-class primary
// law through original ExtensionType dynamic receiver.
func(x *ViperEmbedding)SourceViperEmbeddingKnown()bool{return sourceViperEmbeddingKnown(x)}
func(x *ViperEmbedding)SourceViperEmbeddingHash()(uint32,bool){return sourceViperEmbeddingHash(x)}
func(x *ViperEmbedding)SourceViperEmbeddingEqual(t silver.Type)(bool,bool){
    y,k:=t.(*ViperEmbedding);if !k{return false,false}
    return sourceViperEmbeddingEqual(x,y)
}
