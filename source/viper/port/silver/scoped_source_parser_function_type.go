// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala605–609/1625–1628 actual callable typ formalArgs
// List.map before independent resultType and fresh PFunctionType.
package silver
import(
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceParsedFunctionTypeOwner struct{
    self *PFunctionType
    args sourcewriterlist.List[PType]
    result PType
    subNodes sourcewriterlist.List[PType]
}
func sourceParsedFunctionTypeFields(x *PFunctionType)(*sourceParsedFunctionTypeOwner,bool){
    if !sourcePNodeOwned(x)||x.sourceFunctionType==nil{return nil,false}
    o:=x.sourceFunctionType
    if o.self!=x||!sourceProgramListMatches(o.args,x.argTypes)||!sourcePDelimitedRef(o.result,x.resultType)||!sourceProgramListMatches(o.subNodes,x.subNodes_){return nil,false}
    return o,true
}
func newSourceParsedFunctionType(args sourcewriterlist.List[PType],result PType)(*PFunctionType,bool){
    if !args.Known()||!sourcePNodeOwned(result)||!sourcewriterlist.Forall(args,sourcePNodeOwnedType){return nil,false}
    x:=&PFunctionType{argTypes:args.Values(),resultType:result}
    x.InitPNode(x,rt.T2[Position,Position](NoPosition,NoPosition))
    // Original independent eager argTypes ++ Seq(resultType).
    // Seq singleton is fresh List; Nil left retains that actual List.
    sub:=sourcewriterlist.Concat(args,sourcewriterlist.Literal(result))
    x.subNodes_=sub.Values()
    x.sourceFunctionType=&sourceParsedFunctionTypeOwner{x,args,result,sub}
    _,k:=sourceParsedFunctionTypeFields(x);return x,k
}
func sourcePNodeOwnedType(t PType)bool{return sourcePNodeOwned(t)}
func sourceParsedCallableType(self PAnyFunction)(*PFunctionType,bool){
    var args sourcewriterlist.List[PAnyFormalArgDecl]
    var k bool
    switch f:=self.(type){
    case *PFunction:
        o,k1:=sourcePFunctionFields(f);if !k1{return nil,false}
        actual,k1:=sourceParsedFormalArgs(o.args);if !k1{return nil,false}
        args,k=sourcewriterlist.CovariantView[*PFormalArgDecl,PAnyFormalArgDecl](actual)
    case *PPredicate:
        o,k1:=sourcePPredicateFields(f);if !k1{return nil,false}
        actual,k1:=sourceParsedFormalArgs(o.args);if !k1{return nil,false}
        args,k=sourcewriterlist.CovariantView[*PFormalArgDecl,PAnyFormalArgDecl](actual)
    case *PDomainFunction:
        args,k=sourcePDomainFunctionArgs(f)
    default:return nil,false
    }
    if !k{return nil,false}
    // Original strict complete formalArgs.map(_.typ) before
    // independent resultType getter and actual fresh constructor.
    types:=sourcewriterlist.Map(args,func(a PAnyFormalArgDecl)PType{return a.Typ()})
    return newSourceParsedFunctionType(types,self.ResultType())
}
func sourceParsedCallableMarked(self PAnyFunction)bool{
    switch f:=self.(type){
    case *PFunction:return f!=nil&&f.sourceFunction!=nil
    case *PPredicate:return f!=nil&&f.sourcePredicate!=nil
    case *PDomainFunction:return f!=nil&&f.sourceDomainFunction!=nil
    default:return false
    }
}
func sourceParsedFunctionTypeChildFields(x *PFunctionType,emit func(PNode)bool)bool{
    o,k:=sourceParsedFunctionTypeFields(x);if !k{return false}
    return sourcewriterlist.Forall(o.args,func(t PType)bool{return emit(t)})&&emit(o.result)
}
