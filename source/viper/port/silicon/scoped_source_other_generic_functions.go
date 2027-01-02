// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original HeapDepFun, DomainFun and SMTFun primary and GenericFunction tuple.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt")
type sourceOtherFunOwner struct{self Function;base *CondFlyweight;members *sourceFunArgs;stringKnown bool;hashKnown bool;hashAuthority *sourceDomainFunKeyWitness}
func sourceOtherFunKnown(f Function)bool{
 var o *sourceOtherFunOwner;var base *CondFlyweight;var id Identifier;var result Sort;var native []Sort
 switch x:=f.(type){
 case *HeapDepFun:if x==nil{return false};o,base,id,result,native=x.sourceOtherFun,&x.CondFlyweight,x.id,x.resultSort,x.argSorts
 case *DomainFun:if x==nil{return false};o,base,id,result,native=x.sourceOtherFun,&x.CondFlyweight,x.id,x.resultSort,x.argSorts
 case *SMTFun:if x==nil{return false};o,base,id,result,native=x.sourceOtherFun,&x.CondFlyweight,x.id,x.resultSort,x.argSorts
 default:return false
 }
 if o==nil||o.self!=f||o.base!=base||base.self!=f||base.equalityDefiningMembers!=o.members||!sourceFunArgsKnown(o.members)||o.members.id!=id||o.members.result!=result||o.members.len()!=len(native){return false}
 if o.members.args.Known(){for rest,i:=o.members.args,0;!rest.IsEmpty();rest,i=rest.DropOne(),i+1{if rest.Head()!=native[i]{return false}}}else{for i:=0;i<o.members.vector.Len();i++{if o.members.vector.At(i)!=native[i]{return false}}}
 return true
}
func sourceOtherFunString(f Function,lazy *rt.Lazy[string],o *sourceOtherFunOwner)(string,bool){
 if !sourceOtherFunKnown(f){return "",false};return sourceGenericFunctionString(o.members,lazy,&o.stringKnown)
}
func sourceActualCreateHeapDepFun(args *sourceFunArgs)(*HeapDepFun,bool){
 if !sourceFunArgsKnown(args){return nil,false}
 x:=&HeapDepFun{id:args.id,argSorts:args.values(),resultSort:args.result}
 members:=&sourceFunArgs{id:args.id,args:args.args,vector:args.vector,result:args.result};x.initCF(x,members);x.sourceOtherFun=&sourceOtherFunOwner{self:x,base:&x.CondFlyweight,members:members};return x,true
}
func sourceHeapDepFunApply(module *HeapDepFunObjT,args *sourceFunArgs,w *sourceSelectedFactoryWitness)(*HeapDepFun,bool){
 if !sourceSelectedFactoryKnown(module,w)||args==nil{return nil,false}
 // Original fresh factory tuple occurs before false/true flyweight guard.
 tuple:=&sourceFunArgs{id:args.id,args:args.args,vector:args.vector,result:args.result}
 fly,k:=w.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateHeapDepFun(tuple)
}
func(x *HeapDepFun)requireSourceOtherFun(){if !sourceOtherFunKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapDepFun owner unavailable"})}}
func(x *HeapDepFun)requireOrdinaryOtherFun(){if x.sourceOtherFun!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source HeapDepFun native entry held"})}}
func sourceActualCreateDomainFun(args *sourceFunArgs)(*DomainFun,bool){
 if !sourceFunArgsKnown(args){return nil,false}
 x:=&DomainFun{id:args.id,argSorts:args.values(),resultSort:args.result}
 members:=&sourceFunArgs{id:args.id,args:args.args,vector:args.vector,result:args.result};x.initCF(x,members);x.sourceOtherFun=&sourceOtherFunOwner{self:x,base:&x.CondFlyweight,members:members};return x,true
}
func sourceDomainFunApply(module *DomainFunObjT,args *sourceFunArgs,w *sourceSelectedFactoryWitness)(*DomainFun,bool){
 if !sourceSelectedFactoryKnown(module,w)||args==nil{return nil,false}
 // Original fresh factory tuple occurs before false/true flyweight guard.
 tuple:=&sourceFunArgs{id:args.id,args:args.args,vector:args.vector,result:args.result}
 fly,k:=w.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateDomainFun(tuple)
}
func(x *DomainFun)requireSourceOtherFun(){if !sourceOtherFunKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DomainFun owner unavailable"})}}
func(x *DomainFun)requireOrdinaryOtherFun(){if x.sourceOtherFun!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DomainFun native entry held"})}}
func sourceActualCreateSMTFun(args *sourceFunArgs)(*SMTFun,bool){
 if !sourceFunArgsKnown(args){return nil,false}
 x:=&SMTFun{id:args.id,argSorts:args.values(),resultSort:args.result}
 members:=&sourceFunArgs{id:args.id,args:args.args,vector:args.vector,result:args.result};x.initCF(x,members);x.sourceOtherFun=&sourceOtherFunOwner{self:x,base:&x.CondFlyweight,members:members};return x,true
}
func sourceSMTFunApply(module *SMTFunObjT,args *sourceFunArgs,w *sourceSelectedFactoryWitness)(*SMTFun,bool){
 if !sourceSelectedFactoryKnown(module,w)||args==nil{return nil,false}
 // Original fresh factory tuple occurs before false/true flyweight guard.
 tuple:=&sourceFunArgs{id:args.id,args:args.args,vector:args.vector,result:args.result}
 fly,k:=w.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateSMTFun(tuple)
}
func(x *SMTFun)requireSourceOtherFun(){if !sourceOtherFunKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMTFun owner unavailable"})}}
func(x *SMTFun)requireOrdinaryOtherFun(){if x.sourceOtherFun!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SMTFun native entry held"})}}
// Technical same retained family view for original Function getter
// consumers, including Var's separately eager singleton Unit argument.
func sourceFunctionArgumentOwner(f Function)(*sourceFunArgs,bool){
 switch x:=f.(type){
 case *Fun:if !sourceFunKnown(x){return nil,false};return x.sourceFun.members,true
 case *HeapDepFun:if !sourceOtherFunKnown(x){return nil,false};return x.sourceOtherFun.members,true
 case *DomainFun:if !sourceOtherFunKnown(x){return nil,false};return x.sourceOtherFun.members,true
 case *SMTFun:if !sourceOtherFunKnown(x){return nil,false};return x.sourceOtherFun.members,true
 case *Var:if !sourceVarKnown(x){return nil,false};return &sourceFunArgs{id:x.id,args:x.sourceVar.argSorts,result:x.sourceVar.resultSort},true
 }
 return nil,false
}
