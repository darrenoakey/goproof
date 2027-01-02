// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Translator.scala422–428/535–548 actual selected reference,
// getAncestor[PFunction] and field translation.
package silver
import "gobra-direct/viper/deps/sourceoption"
func(x *Translator)sourceTranslateIdnUse(e *PIdnUseExp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    if !sourcePNodeOwned(e){return nil,false}
    id:=e.Idnref()
    decl,k:=sourceIdnUseDecl(id);if !k||decl.IsEmpty(){return nil,false}
    if _,ok:=decl.Get().(PTypedVarDecl);!ok{return nil,false}
    name:=id.Name()
    typ,k:=x.sourceTranslateType(e.Typ());if !k{return nil,false}
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{return NewLocalVar(name,typ,p,i,t)}),true
}
func sourceParserAncestorFunction(n PNode)(sourceoption.Option[*PFunction],bool){
    no:=sourceoption.None[*PFunction]()
    owner,k:=sourcePNodeLinks(n);if !k{return no,false}
    current:=owner.parent
    active:=make(map[PNode]bool)
    for !current.IsEmpty(){
        if _,ok:=current.Get().(*PFunction);ok{break}
        actual:=current.Get()
        if active[actual]{return no,false};active[actual]=true
        links,k:=sourcePNodeLinks(actual);if !k{return no,false};current=links.parent
    }
    if current.IsEmpty(){return no,true}
    f,ok:=current.Get().(*PFunction);if !ok{return no,false}
    return sourceoption.Some(f),true
}
func(x *Translator)sourceTranslateResult(e *PResultLit,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    if _,k:=sourceLiteralSubstitutions(e);!k{return nil,false}
    fn,k:=sourceParserAncestorFunction(e);if !k||fn.IsEmpty(){return nil,false}
    f:=fn.Get()
    raw,ok:=f.Typ().(*PFunctionType);if !ok{return nil,false}
    if _,k:=sourceParsedFunctionTypeFields(raw);!k{return nil,false}
    typ,k:=x.sourceTranslateType(raw.ResultType());if !k{return nil,false}
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{return NewResult(typ,p,i,t)}),true
}
func(x *Translator)sourceTranslateFieldAccess(e *PFieldAccess,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    if _,k:=sourceParserOpFields(e);!k{return nil,false}
    rcv,id:=e.Rcv(),e.FieldIdnref()
    value:=goExp(rcv)
    if _,k:=sourceIdnUseFields(id);!k{return nil,false}
    field,ok:=x.memberApply(id.Name()).(*Field);if !ok||!sourcePureFunctionNodeOwned(field){return nil,false}
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{return NewFieldAccess(value,field,p,i,t)}),true
}
