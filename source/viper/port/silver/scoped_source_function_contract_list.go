// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Function.pres/posts stable actual constructor fields.
// Selected retained List contracts; actual Vector family held separately.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func ScopedSourceSiliconFunctionContractList(f *Function,posts bool)(sourcewriterlist.List[Exp],bool){
 var no sourcewriterlist.List[Exp];if f==nil{return no,false}
 if f.sourcePIMixedFunction!=nil{o,k:=sourcePIMixedFunctionFields(f);if !k{return no,false};if posts{return o.posts,true};return o.pres,true}
 if ScopedSourceGlobalFunctionMarked(f){o,k:=scopedSourceGlobalFunctionFields(f);if !k{return no,false};if posts{return o.posts,true};return o.pres,true}
 if ScopedSourceLibraryFunctionMarked(f){o,k:=ScopedSourceLibraryFunctionFieldsOf(f);if !k{return no,false};if posts{return o.Posts,true};return o.Pres,true}
 return no,false
}
