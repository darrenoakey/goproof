// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// DefaultMainVerifier.scala662–668 selected source List results.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
func sourceSiliconSetErrorScope(results sourcewriterlist.List[VerificationResult],scope silver.Member)(sourcewriterlist.List[VerificationResult],bool){
 var no sourcewriterlist.List[VerificationResult];if !results.Known(){return no,false}
 if !sourcewriterlist.Forall(results,func(r VerificationResult)bool{
  if _,k:=sourceSiliconResultFields(r);!k{return false}
  if f,k:=r.(*Failure);k{return silver.ScopedSourceSiliconSetErrorScope(f.Message(),scope)}
  return true
 }){return no,false}
 return results,true
}
