// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original AnnotationSupporter.getExhaleMode/QP/getJoinMode selected
// absent and valid annotations; actual module and numeric apply demands.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/jdk21parseint";"unicode/utf16";"unicode/utf8")
type sourceInitialAnnotationModesWitness struct{
 self *sourceInitialAnnotationModesWitness
 module func()(*AnnotationSupporterT,bool)
 classTag func()bool
 exhale func(int)(ExhaleMode,bool)
 join func(int)(*rt.EnumValue,bool)
 joinReceiver func()(*JoinModeT,bool)
 joinApply func(*JoinModeT,int32)(*rt.EnumValue,bool)
}
func(w *sourceInitialAnnotationModesWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.classTag!=nil&&w.exhale!=nil&&w.join!=nil&&w.joinReceiver!=nil&&w.joinApply!=nil}
func sourceInitialAnnotationValues(m silver.Member,key func()string,w *sourceInitialAnnotationModesWitness)(silver.SourceAnnotationValuesVector,bool,bool){
 if !w.known()||!silver.ScopedSourceSiliconInitialStateMemberKnown(m)||key==nil{return nil,false,false}
 info,k:=silver.ScopedSourceInitialAnnotationInfo(m.Info(),w.classTag);if !k{return nil,false,false}
 if info.IsEmpty(){return nil,false,true}
 a:=info.Get();found,k:=a.ScopedSourceMap1Contains(key());if !k{return nil,false,false};if !found{return nil,false,true}
 return a.ScopedSourceMap1Apply(key()),true,true
}
func sourceInitialAnnotationExhale(o *AnnotationSupporterT,m silver.Member,reporter silver.Reporter,qp bool,w *sourceInitialAnnotationModesWitness)(sourceoption.Option[ExhaleMode],bool){
 no:=sourceoption.None[ExhaleMode]()
 if o!=AnnotationSupporter||!w.known(){return no,false}
 key:=o.ExhaleModeAnnotation;if qp{key=o.ExhaleModeAnnotationQP}
 v,found,k:=sourceInitialAnnotationValues(m,key,w);if !k||!found{return no,k}
 matches:=func(literal string)(bool,bool){if v.Len()!=1{return false,true};s,k:=v.SourceBackendAnnotationValueAt(0);return s==literal,k&&utf8.ValidString(s)}
 // These are independent source Seq literal alternatives, in order.
 for _,p:=range [...]struct{text string;mode int}{{"0",0},{"greedy",0},{"1",1},{"mce",1},{"moreCompleteExhale",1},{"2",2},{"mceOnDemand",2}}{
  yes,k:=matches(p.text);if !k{return no,false};if yes{x,k:=w.exhale(p.mode);if !k||x==nil{return no,false};return sourceoption.Some(x),true}
 }
 // Invalid annotation warning and physical reporter are held.
 return no,false
}
func sourceInitialAnnotationJoin(o *AnnotationSupporterT,m silver.Member,reporter silver.Reporter,w *sourceInitialAnnotationModesWitness)(sourceoption.Option[*rt.EnumValue],bool){
 no:=sourceoption.None[*rt.EnumValue]()
 if o!=AnnotationSupporter||!w.known(){return no,false}
 v,found,k:=sourceInitialAnnotationValues(m,o.JoinModeAnnotation,w);if !k||!found{return no,k}
 stable:=func(i int)(sourceoption.Option[*rt.EnumValue],bool){x,k:=w.join(i);if !k||x==nil{return no,false};return sourceoption.Some(x),true}
 if v.Len()==0{return stable(2)}
 for _,p:=range [...]struct{text string;mode int}{{"all",2},{"off",0},{"impure",1}}{
  if v.Len()!=1{continue};s,k:=v.SourceBackendAnnotationValueAt(0);if !k||!utf8.ValidString(s){return no,false};if s==p.text{return stable(p.mode)}
 }
 if v.Len()!=1{return no,false}
 s,k:=v.SourceBackendAnnotationValueAt(0);if !k||!utf8.ValidString(s){return no,false}
 receiver,k:=w.joinReceiver();if !k||receiver!=JoinMode{return no,false}
 n,k:=jdk21parseint.Parse(utf16.Encode([]rune(s)));if !k{return no,false}
 x,k:=w.joinApply(receiver,n);if !k||x==nil{return no,false};return sourceoption.Some(x),true
}
