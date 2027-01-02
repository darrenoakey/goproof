// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Message.scala329–332 fresh VerificationTerminationMessage.
// Actual companion/class authority precedes eager val initialization.
package silver
type sourceVerificationTerminationOwner struct{self *VerificationTerminationMessage;text,name string}
func ScopedSourceVerificationTerminationKnown(x *VerificationTerminationMessage)bool{
 return x!=nil&&x.sourceTermination!=nil&&x.sourceTermination.self==x&&x.sourceTermination.text=="verification_termination_message"&&x.sourceTermination.name=="verification_termination_message"
}
func ScopedSourceVerificationTerminationMessage(module,class func()bool)(*VerificationTerminationMessage,bool){
 if module==nil||class==nil||!module()||!class(){return nil,false}
 x:=&VerificationTerminationMessage{};o:=&sourceVerificationTerminationOwner{self:x}
 // Original val toString before independent name initializer.
 o.text="verification_termination_message";o.name="verification_termination_message";x.sourceTermination=o
 return x,ScopedSourceVerificationTerminationKnown(x)
}
