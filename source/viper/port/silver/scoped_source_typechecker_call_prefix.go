// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala660–718 selected actual PCall resolution,
// independent specification/argument checks, explicit type Option.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceParserAncestorAxiom(n PNode)(sourceoption.Option[*PAxiom],bool){
    no:=sourceoption.None[*PAxiom]()
    owner,known:=sourcePNodeLinks(n);if !known{return no,false}
    current:=owner.parent
    active:=make(map[PNode]bool)
    for !current.IsEmpty(){
        if _,ok:=current.Get().(*PAxiom);ok{break}
        actual:=current.Get()
        if active[actual]{return no,false};active[actual]=true
        links,known:=sourcePNodeLinks(actual);if !known{return no,false}
        current=links.parent
    }
    if current.IsEmpty(){return no,true}
    a,ok:=current.Get().(*PAxiom);if !ok{return no,false}
    return sourceoption.Some(a),true
}
func sourceTypeCheckerCallPrefix(x *TypeChecker,pfa *PCall,nested bool,extra sourceoption.Option[PType])(bool,sourceoption.Option[PType],bool){
    bad:=sourceoption.None[PType]()
    if _,known:=sourceTypeCheckerFields(x);!known{return nested,bad,false}
    own,known:=sourcePCallFields(pfa);if !known||!extra.Known(){return nested,bad,false}
    funcRef:=own.id
    explicit:=own.annotation
    if explicit.IsDefined(){
        t:=explicit.Get().typ
        if !sourceTypeCheckerCheckType(x,t){return nested,bad,false}
        valid,k:=sourceParserSubLeafValid(t);if !k{return nested,bad,false}
        if !valid{nested=true}
    }
    isFunction:=func(d PDeclarationInner)bool{_,ok:=d.(PAnyFunction);return ok}
    issue:=func(n PNode,label string)bool{return sourceTypeCheckerIssueSimpleError(x,pfa,n,func()(string,bool){return label,true})}
    first,known:=sourceIdnUseDecls(funcRef);if !known{return nested,bad,false}
    if !first.IsEmpty(){
        if _,k:=sourceIdnUseFilter(funcRef,isFunction);!k{return nested,bad,false}
        filtered,k:=sourceIdnUseDecls(funcRef);if !k{return nested,bad,false}
        if filtered.IsEmpty(){
            if !issue(funcRef,"expected function or predicate"){return nested,bad,false}
        }else{
            repeated,k:=sourceIdnUseDecls(funcRef);if !k{return nested,bad,false}
            if repeated.Len()>1&&!issue(funcRef,"ambiguous function or predicate"){return nested,bad,false}
        }
    }
    // Original separate if / else-if chain; each getter independent.
    second,known:=sourceIdnUseDecls(funcRef);if !known{return nested,bad,false}
    if second.IsEmpty(){return nested,extra,issue(funcRef,"undeclared call `"+funcRef.Name()+"`, expected function or predicate")}
    removed,known:=sourceIdnUseFilter(funcRef,isFunction);if !known{return nested,bad,false}
    if removed{return nested,extra,issue(funcRef,"invalid method call `"+funcRef.Name()+"` in expression position, expected function or predicate")}
    selected,known:=sourceIdnUseDecl(funcRef);if !known{return nested,bad,false}
    if selected.IsEmpty(){return nested,extra,issue(funcRef,"ambiguous call `"+funcRef.Name()+"`")}
    repeated,known:=sourceIdnUseDecl(funcRef);if !known||repeated.IsEmpty(){return nested,bad,false}
    fd,ok:=repeated.Get().(PAnyFunction);if !ok{return nested,bad,false}
    formals,known:=sourceParserCallFormalArgs(fd);if !known{return nested,bad,false}
    n:=formals.Len()
    args,known:=sourcePCallArgs(pfa);if !known{return nested,bad,false}
    if !sourceTypeCheckerEnsure(x,n==args.Len(),pfa,"wrong number of arguments"){return nested,bad,false}
    if nested{return nested,extra,true}
    // Actual explicitType.map fresh result Option after count check.
    extra=sourceoption.None[PType]()
    if explicit.IsDefined(){extra=sourceoption.Some(explicit.Get().typ)}
    switch f:=fd.(type){
    case *PFunction:
        if !sourceTypeCheckerCheckMember(x,fd,func()bool{
            if !sourceTypeCheckerCheckType(x,fd.Typ()){return false}
            args,known:=sourceParserCallFormalArgs(fd);if !known{return false}
            return sourcewriterlist.Forall(args,func(a PAnyFormalArgDecl)bool{return sourceTypeCheckerCheckType(x,a.Typ())})
        }){return nested,bad,false}
        ancestor,k:=sourceParserAncestorAxiom(pfa);if !k{return nested,bad,false}
        if ancestor.IsDefined(){
            pres,k:=sourcePSpecsToSeq(f.Pres());if !k{return nested,bad,false}
            known:=true
            has:=!sourcewriterlist.Forall(pres,func(p *PSpecification)bool{
                if !sourcePNodeOwned(p){known=false;return false}
                token:=p.K()
                if !sourcePNodeOwned(token){known=false;return false}
                return token.Rs()!=Requires
            })
            if !known{return nested,bad,false}
            if has&&!issue(funcRef,"Cannot use function "+funcRef.Name()+", which has preconditions, inside axiom"){return nested,bad,false}
        }
    case *PPredicate:
        if explicit.IsDefined()&&!issue(pfa,"predicate call cannot have an explicit type"){return nested,bad,false}
    case *PDomainFunction:
        vars,rename,known:=sourceTypeCheckerDomainCallRenaming(f);if !known{return nested,bad,false}
        // Actual first independent mutable Some assignment before
        // subsequent separate type variables map and toSet.
        if !sourceParserCallSetRenaming(pfa,sourceoption.Some(rename)){return nested,bad,false}
        local,known:=sourceTypeCheckerDomainCallExtra(vars);if !known{return nested,bad,false}
        if !sourceParserCallSetExtra(pfa,local){return nested,bad,false}
    default:return nested,bad,false
    }
    return nested,extra,true
}
