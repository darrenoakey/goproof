// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual selected parser-created Silver member/List statement products
// compare first-list fields, metadata excluded. Mixed/unknown held.
package silver
import(
 "reflect"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourceoption"
)
type sourceParsedNodePair struct{a,b Node}
func sourceParsedNodeEqual(a,b Node)(bool,bool){return sourceParsedProductEqual(a,b,make(map[sourceParsedNodePair]bool))}
func sourceParsedProductAdmitted(n Node)bool{
 if !sourcePureFunctionNodeOwned(n){return false}
 switch x:=n.(type){
 case *Program:_,known:=ScopedSourceProgramFieldsOf(x);return known
 case *Domain:_,known:=ScopedSourceDomainListFieldsOf(x);return known
 case *DomainFunc:return scopedSourceDomainFuncKnown(x)&&x.sourceDomainFunc.parsed
 case *Function:_,known:=ScopedSourceLibraryFunctionFieldsOf(x);return known
 case *Predicate:o,known:=sourceParsedPredicateFields(x);return known&&!o.partial
 case *Method:o,known:=sourceParsedMethodFields(x);return known&&!o.partial
 case *Seqn:if x.sourceTerminationSeqn!=nil{_,k:=sourceTerminationSeqnFields(x);return k};_,known:=sourceParsedSeqnFieldsOf(x);return known
 case *Label:_,known:=sourceParsedLabelFields(x);return known
 case *While:_,known:=sourceParsedWhileFields(x);return known
 case *Quasihavoc,*Quasihavocall:_,known:=sourceParsedHavocFields(n.(Stmt));return known
 case *LocalVarAssign:_,ok:=x.Lhs().(*LocalVar);return ok
 case *FieldAssign:_,ok:=x.Lhs().(*FieldAccess);return ok
 case *Assert,*Assume,*Inhale,*Exhale,*If,*Goto,*Fold,*Unfold,*NamedDomainAxiom,*AnonymousDomainAxiom,*UnnamedLocalVarDecl:return true
 case *Package:
    _,known:=sourceParsedSeqnFieldsOf(x.ProofScript());return known&&sourcePureFunctionNodeOwned(x.Wand())
 case *Apply:return sourcePureFunctionNodeOwned(x.Exp())
 case *DomainFuncApp:
    if sourceTerminationListMapAppMarked(x){return sourceTerminationListMapAppKnown(x)}
    if scopedSourceDomainAppMapNMarked(x){return scopedSourceDomainAppMapNKnown(x)}
    if scopedSourceDomainAppList1Marked(x){return scopedSourceDomainAppList1Known(x)}
    if scopedSourceDomainAppVec1Marked(x){return scopedSourceDomainAppVec1Known(x)}
    _,_,known:=ScopedSourceDomainAppFields(x);return known
 case *Forall,*Exists:
    marked,known:=ScopedSourceQuantifiedProductStatus(n.(QuantifiedExp));return marked&&known
 }
 return sourcePermissionNodeProductAdmitted(n)
}
func sourceParsedListEqual[A Node](a,b sourcewriterlist.List[A],equal func(Node,Node)(bool,bool))(bool,bool){
 return sourcewriterlist.Equal(a,b,func(x,y A)(bool,bool){return equal(x,y)})
}
func sourceParsedProductEqual(a,b Node,active map[sourceParsedNodePair]bool)(bool,bool){
 if !sourceParsedProductAdmitted(a)||!sourceParsedProductAdmitted(b){return false,false}
 if reflect.TypeOf(a)!=reflect.TypeOf(b){return false,true}
 if a==b{return true,true}
 pair:=sourceParsedNodePair{a,b};if active[pair]{return false,false};active[pair]=true;defer delete(active,pair)
 equal:=func(x,y Node)(bool,bool){return sourceParsedProductEqual(x,y,active)}
 expEqual:=func(x,y Exp)(bool,bool){return equal(x,y)}
 switch x:=a.(type){
 case *Program:
    y:=b.(*Program);u,_:=ScopedSourceProgramFieldsOf(x);v,_:=ScopedSourceProgramFieldsOf(y)
    same,known:=sourceParsedListEqual(u.Domains,v.Domains,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Fields,v.Fields,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Functions,v.Functions,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Predicates,v.Predicates,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Methods,v.Methods,equal);if !known||!same{return same,known}
    return sourceParsedListEqual(u.Extensions,v.Extensions,equal)
 case *Domain:
    y:=b.(*Domain);u,_:=ScopedSourceDomainListFieldsOf(x);v,_:=ScopedSourceDomainListFieldsOf(y)
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Functions,v.Functions,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Axioms,v.Axioms,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.TypVars,v.TypVars,equal);if !known||!same{return same,known}
    return sourceInterpretationOptionEqual(x.sourceDomainLists.interpretations,y.sourceDomainLists.interpretations)
 case *DomainFunc:
    y:=b.(*DomainFunc);u,v:=x.sourceDomainFunc,y.sourceDomainFunc
    // Actual case-class primitive Boolean comparison before refs.
    if x.unique!=y.unique{return false,true}
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.parsedArgs,v.parsedArgs,equal);if !known||!same{return same,known}
    same,known=equal(x.typ,y.typ);if !known||!same{return same,known}
    if sourceoption.Same(u.interpretation,v.interpretation){return true,true}
    if u.interpretation.IsEmpty()||v.interpretation.IsEmpty(){return false,true}
    return SourceCauseStringEqual(u.interpretation.Get(),v.interpretation.Get())
 case *Function:
    y:=b.(*Function);u,_:=ScopedSourceLibraryFunctionFieldsOf(x);v,_:=ScopedSourceLibraryFunctionFieldsOf(y)
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Args,v.Args,equal);if !known||!same{return same,known}
    same,known=equal(x.typ,y.typ);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Pres,v.Pres,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.Posts,v.Posts,equal);if !known||!same{return same,known}
    return sourceAccessOptionEqual(u.Body,v.Body,expEqual)
 case *Predicate:
    y:=b.(*Predicate);u,_:=sourceParsedPredicateFields(x);v,_:=sourceParsedPredicateFields(y)
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.args,v.args,equal);if !known||!same{return same,known}
    return sourceAccessOptionEqual(u.body,v.body,expEqual)
 case *Method:
    y:=b.(*Method);u,_:=sourceParsedMethodFields(x);v,_:=sourceParsedMethodFields(y)
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.fields.Args,v.fields.Args,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.fields.Returns,v.fields.Returns,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.fields.Pres,v.fields.Pres,equal);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.fields.Posts,v.fields.Posts,equal);if !known||!same{return same,known}
    return sourceMethodBodyEqual(u.fields.Body,v.fields.Body,equal)
 case *Seqn:
    y:=b.(*Seqn);if x.sourceTerminationSeqn!=nil||y.sourceTerminationSeqn!=nil{return sourceTerminationSeqnEqual(x,y,equal)};u,_:=sourceParsedSeqnFieldsOf(x);v,_:=sourceParsedSeqnFieldsOf(y)
    same,known:=sourceParsedListEqual(u.statements,v.statements,equal);if !known||!same{return same,known}
    return sourcewriterlist.Equal(u.declarations,v.declarations,func(a,b Declaration)(bool,bool){ad,ok:=a.(*LocalVarDecl);bd,bok:=b.(*LocalVarDecl);if !ok||!bok{return false,false};return equal(ad,bd)})
 case *Label:
    y:=b.(*Label);u,_:=sourceParsedLabelFields(x);v,_:=sourceParsedLabelFields(y)
    same,known:=SourceCauseStringEqual(x.name,y.name);if !known||!same{return same,known};return sourceParsedListEqual(u,v,equal)
 case *Quasihavoc,*Quasihavocall:
    u,_:=sourceParsedHavocFields(a.(Stmt));v,_:=sourceParsedHavocFields(b.(Stmt))
    if u.vars.Known(){
        same,known:=sourceParsedListEqual(u.vars,v.vars,equal);if !known||!same{return same,known}
    }
    same,known:=sourceAccessOptionEqual(u.lhs,v.lhs,expEqual);if !known||!same{return same,known}
    return equal(u.exp,v.exp)
 case *While:
    y:=b.(*While);u,_:=sourceParsedWhileFields(x);v,_:=sourceParsedWhileFields(y)
    same,known:=equal(u.cond,v.cond);if !known||!same{return same,known}
    same,known=sourceParsedListEqual(u.invs,v.invs,equal);if !known||!same{return same,known}
    return equal(u.body,v.body)
 case *NamedDomainAxiom:
    y:=b.(*NamedDomainAxiom);same,known:=SourceCauseStringEqual(x.Name(),y.Name());if !known||!same{return same,known};return equal(x.Exp(),y.Exp())
 case *AnonymousDomainAxiom:return equal(x.Exp(),b.(*AnonymousDomainAxiom).Exp())
 case *UnnamedLocalVarDecl:return equal(x.Typ(),b.(*UnnamedLocalVarDecl).Typ())
 case *Assert:return equal(x.Exp(),b.(*Assert).Exp())
 case *Assume:return equal(x.Exp(),b.(*Assume).Exp())
 case *Inhale:return equal(x.Exp(),b.(*Inhale).Exp())
 case *Exhale:return equal(x.Exp(),b.(*Exhale).Exp())
 case *Fold:return equal(x.Acc(),b.(*Fold).Acc())
 case *Unfold:return equal(x.Acc(),b.(*Unfold).Acc())
 case *Package:
    y:=b.(*Package);same,known:=equal(x.Wand(),y.Wand());if !known||!same{return same,known};return equal(x.ProofScript(),y.ProofScript())
 case *Apply:return equal(x.Exp(),b.(*Apply).Exp())
 case *Goto:return SourceCauseStringEqual(x.Target(),b.(*Goto).Target())
 case *If:
    y:=b.(*If);same,known:=equal(x.Cond(),y.Cond());if !known||!same{return same,known}
    same,known=equal(x.Thn(),y.Thn());if !known||!same{return same,known};return equal(x.Els(),y.Els())
 case *LocalVarAssign:
    y:=b.(*LocalVarAssign);same,known:=equal(x.Lhs(),y.Lhs());if !known||!same{return same,known};return equal(x.Rhs(),y.Rhs())
 case *FieldAssign:
    y:=b.(*FieldAssign);same,known:=equal(x.Lhs(),y.Lhs());if !known||!same{return same,known};return equal(x.Rhs(),y.Rhs())
 case *DomainFuncApp:
    y:=b.(*DomainFuncApp);if sourceTerminationListMapAppMarked(x)||sourceTerminationListMapAppMarked(y){return sourceTerminationListMapAppEqual(x,y,expEqual)}
    return ScopedSourceDomainAppEqual(x,y,expEqual)
 case *BackendFuncApp:return sourceBackendAppEqual(x,b.(*BackendFuncApp),expEqual)
 case *FuncApp:return ScopedSourceFuncAppEqual(x,b.(*FuncApp),expEqual)
 case *ExplicitSeq,*ExplicitSet,*ExplicitMultiset,*ExplicitMap:return sourceExplicitCollectionEqual(a.(Exp),b.(Exp),expEqual)
 case *Forall,*Exists:return ScopedSourceQuantifiedProductEqual(a.(QuantifiedExp),b.(QuantifiedExp),equal)
 }
 return sourcePermissionNodeProductEqual(a,b)
}
