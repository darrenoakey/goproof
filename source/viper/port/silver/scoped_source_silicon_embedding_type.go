// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Selected actual Silicon ViperEmbedding crosses original Silver
// ExtensionType interface, without inferring a native product.
package silver
import "reflect"
type sourceSiliconEmbeddingType interface{
    ExtensionType
    Is_ViperEmbedding()
    SourceViperEmbeddingKnown()bool
    SourceViperEmbeddingHash()(uint32,bool)
    SourceViperEmbeddingEqual(Type)(bool,bool)
}
func sourceSiliconEmbeddingKnown(t Type)bool{
    actual:=reflect.TypeOf(t)
    // Technical exact concrete Go type identity gate before any
    // virtual Self or cross-package source owner callback.
    if actual==nil||actual.Kind()!=reflect.Pointer||actual.Elem().PkgPath()!="gobra-direct/viper/silicon"||actual.Elem().Name()!="ViperEmbedding"{return false}
    x,k:=t.(sourceSiliconEmbeddingType);return k&&sourcePureFunctionNodeOwned(t)&&x.SourceViperEmbeddingKnown()
}
