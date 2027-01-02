// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon.scala140–185 selected lifecycle and consistency prefix.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceSiliconVerifyPrefixEffects struct{
 self *sourceSiliconVerifyPrefixEffects
 silicon *Silicon
 config *Config
 run *sourceSiliconRunEffects
 resetVerifier func(DefaultMainVerifier)bool
 newDateFormat func(string)(any,bool)
 formatDate func(any,int64)(string,bool)
 file func(*Config)(string,bool)
 ignoreFile func(*Config)(sourceoption.Option[bool],bool)
 recorderSource func(*MultiRunRecordersT,sourceoption.Option[string])bool
}
func(w *sourceSiliconVerifyPrefixEffects)known(x *Silicon)bool{
 return w!=nil&&w.self==w&&x!=nil&&w.silicon==x&&w.config!=nil&&x.config_==w.config&&w.run.known(x)&&w.resetVerifier!=nil&&w.newDateFormat!=nil&&w.formatDate!=nil&&w.file!=nil&&w.ignoreFile!=nil&&w.recorderSource!=nil
}
// Technical result carrier, not an extra source product. Consistency
// failure is the actual original result; nil means continue executor.
func sourceSiliconVerifyPrefix(x *Silicon,p *silver.Program,w *sourceSiliconVerifyPrefixEffects)(sourceoption.Option[string],silver.VerificationResult,bool){
 var noFile sourceoption.Option[string];var noResult silver.VerificationResult
 if !w.known(x){return noFile,noResult,false};if _,k:=silver.ScopedSourceProgramFieldsOf(p);!k{return noFile,noResult,false}
 if x.sourceDirect!=nil{
  if !sourceDirectSiliconVerifyEnter(x,w.resetVerifier){return noFile,noResult,false}
 }else{
  // Prior selected native-owner route remains unchanged. The direct
  // source owner must never match or publish these ordinary globals.
  switch x.lifetimeState{
  case Started:
  case Running:
   x.startTime=0;x.elapsedMillis=0
   if !w.resetVerifier(x.verifier){return noFile,noResult,false}
  default:return noFile,noResult,false
  }
  x.lifetimeState=Running
 }
 // Original logger receiver, then interpolated name and fresh date format
 // construction before currentTimeMillis and actual date formatting.
 logger,k:=w.run.logger(x);if !k||logger==nil{return noFile,noResult,false}
 name:=x.name;formatter,k:=w.newDateFormat("yyyy-MM-dd HH:mm:ss z");if !k||formatter==nil{return noFile,noResult,false}
 millis,k:=w.run.currentMillis();if !k{return noFile,noResult,false};date,k:=w.formatDate(formatter,millis);if !k||!w.run.debug(logger,name+" started "+date){return noFile,noResult,false}
 // Actual original separate config/file demand; independent lazy
 // ignoreFile default false, repeat config/file only on Some path.
 file,k:=w.file(x.config_);if !k{return noFile,noResult,false}
 var input sourceoption.Option[string]
 var dummy string
 if x.sourceDirect!=nil{
  var known bool
  dummy,known=sourceDirectSiliconVerifyDummyFilename(x);if !known{return noFile,noResult,false}
 }else{dummy=SiliconObj.DummyInputFilename()}
 if file!=dummy{
  ignore,k:=w.ignoreFile(x.config_);if !k||!ignore.Known(){return noFile,noResult,false}
  ignored:=false;if ignore.IsDefined(){ignored=ignore.Get()}
  if !ignored{again,k:=w.file(x.config_);if !k{return noFile,noResult,false};input=sourceoption.Some(again)}else{input=sourceoption.None[string]()}
 }else{input=sourceoption.None[string]()}
 if !w.recorderSource(MultiRunRecorders,input){return noFile,noResult,false}
 errors,k:=silver.ScopedSourceSiliconConsistencyErrors(p);if !k{return noFile,noResult,false}
 if !errors.IsEmpty(){failure,k:=silver.ScopedSourceSiliconConsistencyFailure(errors);if !k{return noFile,noResult,false};return input,failure,true}
 return input,nil,true
}
// One-argument original overload creates canonical empty Seq before
// calling the two-argument source path; actual executor remains held.
func sourceSiliconVerifyDefaultCfgs()sourcewriterlist.List[*silver.SilverCfg]{return sourcewriterlist.Nil[*silver.SilverCfg]()}
