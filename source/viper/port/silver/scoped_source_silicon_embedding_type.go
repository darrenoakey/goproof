// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Selected actual Silicon ViperEmbedding crosses original Silver
// ExtensionType interface, without inferring a native product.
package silver
type sourceSiliconEmbeddingType interface{
    ExtensionType
    Is_ViperEmbedding()
    SourceViperEmbeddingKnown()bool
    SourceViperEmbeddingHash()(uint32,bool)
    SourceViperEmbeddingEqual(Type)(bool,bool)
}
func sourceSiliconEmbeddingKnown(t Type)bool{
    x,k:=t.(sourceSiliconEmbeddingType);return k&&sourcePureFunctionNodeOwned(t)&&x.SourceViperEmbeddingKnown()
}
