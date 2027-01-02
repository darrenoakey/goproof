// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func ScopedSourceSiliconDomainAppList(x *DomainFuncApp)(string,sourcewriterlist.List[Exp],bool){
    if x==nil||!sourceParsedProductAdmitted(x){return "",sourcewriterlist.List[Exp]{},false}
    // Original first-list extractor name before args; wildcard map not demanded.
    name:=x.Funcname()
    if scopedSourceDomainAppList1Marked(x){return name,x.sourceDomainAppList1.args,true}
    if scopedSourceDomainAppMapNMarked(x){args,k:=ScopedSourceSiliconDomainSeqList(x.sourceDomainAppMapN.args);return name,args,k}
    if sourceTerminationListMapAppMarked(x){return name,x.sourceTerminationListMapApp.args,true}
    return "",sourcewriterlist.List[Exp]{},false
}
