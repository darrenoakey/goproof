// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual original AssertFailed partial at selected Worker caller;
// outer error module already demanded by original callsite.
package silicon
import "gobra-direct/viper/silver"
type sourceExecutorAssertPartialWitness struct{
 self *sourceExecutorAssertPartialWitness
 root *sourceExecutorAssertWitness
 partialModule,anonymousClass,applyModule,cachedDefault,class func()bool
}
func(w *sourceExecutorAssertPartialWitness)known(root *sourceExecutorAssertWitness)bool{return w!=nil&&w.self==w&&w.root==root&&root.partial==w&&w.partialModule!=nil&&w.anonymousClass!=nil&&w.applyModule!=nil&&w.cachedDefault!=nil&&w.class!=nil}
func sourceExecutorAssertPartial(stmt *silver.Assert,root *sourceExecutorAssertWitness)(silver.PartialVerificationError,bool){
 if root.partial!=nil{
  w:=root.partial;if root.failed!=nil||!w.known(root){return nil,false}
  return silver.ScopedSourceNewAssertFailedPartial(stmt,w.partialModule,w.anonymousClass,w.applyModule,w.cachedDefault,w.class)
 }
 if root.failed==nil{return nil,false};return root.failed(stmt)
}
