// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala801,807,812 selected source no-body copies.
package silver
import "gobra-direct/viper/deps/sourceoption"
func sourceChopperMethodStub(m *Method)(*Method,bool){
 body:=sourceoption.None[*Seqn]()
 if !sourceMethodGraphKeyKnown(m){return nil,false}
 name:=m.Name()
 f,k:=sourceProgramMethodCallFields(m);if !k{return nil,false}
 c,k:=sourceTerminationMethodContractsOf(m);if !k{return nil,false}
 if f.args.list.Known()&&f.returns.list.Known()&&c.pres.list.Known()&&c.posts.list.Known(){
    fields:=ScopedSourceLibraryMethodFields{Args:f.args.list,Returns:f.returns.list,Pres:c.pres.list,Posts:c.posts.list,Body:body}
    if ScopedSourceLibraryMethodMarked(m){return NewScopedSourceLibraryMethod(name,fields,m.sourceLibraryMethod.canonicalVector,m.Pos(),m.Info(),m.ErrT())}
    return newSourceParsedMethod(name,fields,false,m.Pos(),m.Info(),m.ErrT())
 }
 if f.args.vector.Known()&&f.returns.vector.Known()&&c.pres.vector.Known()&&c.posts.vector.Known(){
    return ScopedSourceNewDefaultMethod(name,ScopedSourceDefaultMethodFields{Args:f.args.vector,Returns:f.returns.vector,Pres:c.pres.vector,Posts:c.posts.vector,Body:body},m.Pos(),m.Info(),m.ErrT())
 };return nil,false
}
func sourceChopperFunctionStub(f *Function)(*Function,bool){
 body:=sourceoption.None[Exp]()
 if !sourceFunctionGraphKeyKnown(f){return nil,false}
 name:=f.Name();args,k:=sourceProgramFunctionFormalArgs(f);if !k{return nil,false};typ:=f.Typ()
 c,k:=sourceFunctionContractFieldsOf(f);if !k{return nil,false}
 // Global Function selected original pres List must be kept by
 // copy; general source List constructor retains it, not new list.
 if args.list.Known()&&c.pres.list.Known()&&c.posts.list.Known(){return NewScopedSourceLibraryFunction(name,typ,ScopedSourceLibraryFunctionFields{Args:args.list,Pres:c.pres.list,Posts:c.posts.list,Body:body},f.Pos(),f.Info(),f.ErrT())}
 if args.vector.Known()&&c.pres.vector.Known()&&c.posts.vector.Known(){return ScopedSourceNewPureFunction(name,typ,ScopedSourcePureFunctionFields{Args:args.vector,Pres:c.pres.vector,Posts:c.posts.vector,Body:body},f.Pos(),f.Info(),f.ErrT())}
 return nil,false
}
func sourceChopperPredicateStub(p *Predicate)(*Predicate,bool){
 body:=sourceoption.None[Exp]()
 if p==nil{return nil,false};name:=p.Name()
 args,_,k:=sourceProgramPredicateCallFields(p);if !k{return nil,false}
 if args.list.Known(){return newSourceParsedPredicate(name,args.list,body,false,p.Pos(),p.Info(),p.ErrT())}
 if args.vector.Known(){return ScopedSourceNewPredicate(name,ScopedSourcePredicateFields{Args:args.vector,Body:body},p.Pos(),p.Info(),p.ErrT())}
 return nil,false
}
