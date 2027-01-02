// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Message.scala SimpleMessage/ConfigurationConfirmation.
package silver
import "gobra-direct/viper/rt"
type sourceConfigurationConfirmationOwner struct{
 self *ConfigurationConfirmation;primaryText,baseText,baseName,name string
 textLazy rt.Lazy[string];textKnown bool
}
func ScopedSourceNewConfigurationConfirmation(text string)(*ConfigurationConfirmation,bool){
 if _,k:=SourceCauseStringEqual(text,text);!k{return nil,false}
 x:=&ConfigurationConfirmation{text:text}
 // Original parent primary val text, inherited lazy String and base
 // name then concrete override val configuration_confirmation.
 x.sourceConfirmation=&sourceConfigurationConfirmationOwner{self:x,primaryText:text,baseText:text,baseName:"simple_message",name:"configuration_confirmation"}
 return x,true
}
func sourceConfigurationConfirmationKnown(x *ConfigurationConfirmation)bool{
 if x==nil||x.sourceConfirmation==nil{return false};o:=x.sourceConfirmation
 return o.self==x&&o.primaryText==x.text&&o.baseText==x.text&&o.baseName=="simple_message"&&o.name=="configuration_confirmation"
}
func(x *ConfigurationConfirmation)requireSourceConfirmation(){if !sourceConfigurationConfirmationKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"source ConfigurationConfirmation owner"})}}
func sourceConfigurationConfirmationString(x *ConfigurationConfirmation)(string,bool){
 if !sourceConfigurationConfirmationKnown(x){return "",false};o:=x.sourceConfirmation
 return o.textLazy.GetQualified(func()(string,bool){o.textKnown=true;return o.name+"(text="+o.primaryText+")",true},func(string)bool{return o.textKnown})
}
