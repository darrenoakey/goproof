// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Info.getUniqueInfo, selected actual AnnotationInfo ClassTag.
package silver
import "gobra-direct/viper/deps/sourceoption"
func ScopedSourceInitialAnnotationInfo(info Info, classTag func()bool)(sourceoption.Option[*AnnotationInfo],bool){
 if classTag==nil||!classTag(){return sourceoption.None[*AnnotationInfo](),false}
 return sourcePluginUniqueInfo[*AnnotationInfo](info,make(map[*ConsInfo]bool))
}
