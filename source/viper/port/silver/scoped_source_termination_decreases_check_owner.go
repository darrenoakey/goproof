// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original DecreasesCheck.scala24–28 eager domain function options.
package silver
import "gobra-direct/viper/deps/sourceoption"
type sourceDecreasesCheckOwner struct{
 self DecreasesCheck;base *DecreasesCheckBase
 decreasingFunc,boundedFunc sourceoption.Option[*DomainFunc]
}
func sourceTerminationDomainFunctionOption(p *Program,name string)(sourceoption.Option[*DomainFunc],bool){
 no:=sourceoption.None[*DomainFunc]()
 if _,k:=ScopedSourceProgramFieldsOf(p);!k{return no,false}
 p.DomainFunctionsByName()
 return sourceProgramNameGet(&p.sourceProgram.domainFunctionsNames,name),true
}
func sourceInitDecreasesCheck(b *DecreasesCheckBase,self DecreasesCheck)bool{
 if b==nil||self==nil||b.sourceDecreasesCheck!=nil||b.decreasesCheckSelf!=nil{return false}
 t,ok:=self.(*Trafo);if !ok||&t.DecreasesCheckBase!=b{return false}
 if _,k:=sourceProgramManagerFields(&t.ProgramManagerBase);!k{return false}
 b.decreasesCheckSelf=self
 // Original independent program lookup twice, in constructor order.
 decreasing,k:=sourceTerminationDomainFunctionOption(self.Program(),"decreasing");if !k{return false}
 b.decreasingFunc=sourceFrontendNativeOption(decreasing)
 bounded,k:=sourceTerminationDomainFunctionOption(self.Program(),"bounded");if !k{return false}
 b.boundedFunc=sourceFrontendNativeOption(bounded)
 b.sourceDecreasesCheck=&sourceDecreasesCheckOwner{self,b,decreasing,bounded}
 return true
}
func sourceDecreasesCheckFields(b *DecreasesCheckBase)(*sourceDecreasesCheckOwner,bool){
 if b==nil||b.sourceDecreasesCheck==nil{return nil,false}
 o:=b.sourceDecreasesCheck;t,ok:=o.self.(*Trafo)
 if !ok||&t.DecreasesCheckBase!=b||o.base!=b||o.self!=b.decreasesCheckSelf||!sourceFrontendOptionMatches(o.decreasingFunc,b.decreasingFunc)||!sourceFrontendOptionMatches(o.boundedFunc,b.boundedFunc){return nil,false}
 _,k:=sourceProgramManagerFields(&t.ProgramManagerBase);return o,k
}
