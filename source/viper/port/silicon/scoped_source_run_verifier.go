// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon.scala241–283 actual selected runVerifier.
package silicon
import("strconv";"gobra-direct/viper/deps/logging";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceSiliconRunEffects struct{
 self *sourceSiliconRunEffects
 silicon *Silicon
 verifier DefaultMainVerifier
 currentMillis func()(int64,bool)
 mainVerify func(DefaultMainVerifier,*silver.Program,sourcewriterlist.List[*silver.SilverCfg],sourceoption.Option[string])(sourcewriterlist.List[VerificationResult],bool)
 selectedMain *sourceMainVerifySelectedWitness
 logger func(*Silicon)(*logging.Logger,bool)
 debug func(*logging.Logger,string)bool
 secondsFormat func(float32)(string,bool)
 minuteSecondsFormat func(int64)(string,bool)
 hourMinuteSecondsFormat func(int64,int64)(string,bool)
}
func(w *sourceSiliconRunEffects)known(x *Silicon)bool{return w!=nil&&w.self==w&&w.silicon==x&&x!=nil&&w.verifier!=nil&&x.verifier==w.verifier&&w.currentMillis!=nil&&((w.mainVerify!=nil&&w.selectedMain==nil)||(w.mainVerify==nil&&w.selectedMain!=nil&&w.selectedMain.self==w.selectedMain&&w.verifier==w.selectedMain.main))&&w.logger!=nil&&w.debug!=nil&&w.secondsFormat!=nil&&w.minuteSecondsFormat!=nil&&w.hourMinuteSecondsFormat!=nil}
func sourceSiliconRunVerifier(x *Silicon,p *silver.Program,cfgs sourcewriterlist.List[*silver.SilverCfg],inputFile sourceoption.Option[string],w *sourceSiliconRunEffects)(sourcewriterlist.List[*Failure],bool){
 var no sourcewriterlist.List[*Failure];if !w.known(x)||!cfgs.Known()||!inputFile.Known(){return no,false};if _,k:=silver.ScopedSourceProgramFieldsOf(p);!k{return no,false}
 start,k:=w.currentMillis();if !k{return no,false};x.startTime=start
 // Original independent verifier getter after start, actual selected
 // retained verifier callback (currently unbound source backend).
 verifier:=x.verifier;var results sourcewriterlist.List[VerificationResult];if w.selectedMain!=nil{actual,ok:=verifier.(*DefaultMainVerifierImpl);if !ok||actual!=w.selectedMain.main{return no,false};results,k=sourceMainVerifySelected(actual,p,cfgs,inputFile,w.selectedMain)}else{results,k=w.mainVerify(verifier,p,cfgs,inputFile)};if !k{return no,false}
 end,k:=w.currentMillis();if !k{return no,false};x.elapsedMillis=end-x.startTime
 failures,k:=sourceSiliconCollectSortedFailures(results);if !k{return no,false}
 // Original failures.foreach(logFailure(_, s=>logger.debug(s))).
 // Full readable message before deferred logger receiver inside closure.
 if !sourcewriterlist.Forall(failures,func(f *Failure)bool{
    text,k:=silver.ScopedSourceSiliconVerifierErrorReadable2(f.Message(),true,true);if !k{return false};message:="\n"+text
    logger,k:=w.logger(x);return k&&logger!=nil&&w.debug(logger,message)
 }){return no,false}
 // Original final logger receiver before independent formatMillis and
 // failures.length, then fixed %s String formatting message.
 logger,k:=w.logger(x);if !k||logger==nil{return no,false}
 duration,k:=silver.ScopedSourceFormatMillisReadably(x.elapsedMillis,w.secondsFormat,w.minuteSecondsFormat,w.hourMinuteSecondsFormat);if !k{return no,false}
 length:=failures.Len();if int(int32(length))!=length{return no,false}
 msg:="Verification finished in "+duration+" with "+strconv.FormatInt(int64(length),10)+" error(s)"
 if !w.debug(logger,msg){return no,false};return failures,true
}
