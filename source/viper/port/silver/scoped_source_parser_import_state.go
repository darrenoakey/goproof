// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Actual ParseAst1671 initial local=true, resolved=None and
// FastParser905–911 local update; actual RecParser resolved Some.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
type sourcePImportState struct{
 self *PImport
 local bool
 resolved sourceoption.Option[*rt.Path]
 invalid bool
}
func sourcePImportFields(x *PImport)(*sourcePImportState,bool){
 if !sourcePNodeOwned(x)||x.sourceImport==nil{return nil,false}
 o:=x.sourceImport
 return o,!o.invalid&&o.self==x&&o.local==x.local&&o.resolved.Known()&&o.resolved.IsDefined()==x.resolved.IsDefined()&&(o.resolved.IsEmpty()||o.resolved.Get()==x.resolved.Get())
}
func sourceInitPImport(x *PImport)bool{
 if !sourcePNodeOwned(x)||x.sourceImport!=nil||!x.local||x.resolved.IsDefined(){return false}
 x.sourceImport=&sourcePImportState{self:x,local:true,resolved:sourceoption.None[*rt.Path]()}
 _,known:=sourcePImportFields(x);return known
}
func sourceSetPImportResolved(x *PImport,v sourceoption.Option[*rt.Path])bool{
 o,known:=sourcePImportFields(x);if !known||!v.Known()||v.IsDefined()&&v.Get()==nil{return false}
 o.resolved=v;x.resolved=sourcePDelimitedProjection(v);return true
}
