// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala106–109/124–131/159–163/177–207 actual selected
// signature checks and domain duplicate argument name collection.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
func sourceTypeCheckerMethodDeclaration(x *TypeChecker,m *PMethod)bool{
    return sourceTypeCheckerCheckMember(x,m,func()bool{
        o,k:=sourcePMethodFields(m);if !k{return false}
        args,k:=sourceParsedFormalArgs(o.args);if !k{return false}
        left,k:=sourcewriterlist.CovariantView[*PFormalArgDecl,PUnnamedTypedDeclaration](args);if !k{return false}
        // Independent formalReturns Option.map then List ++.
        returns,k:=sourcePMethodReturns(m);if !k{return false}
        right,k:=sourcewriterlist.CovariantView[*PFormalReturnDecl,PUnnamedTypedDeclaration](returns);if !k{return false}
        all:=sourcewriterlist.Concat(left,right)
        return sourcewriterlist.Forall(all,func(a PUnnamedTypedDeclaration)bool{return sourceTypeCheckerCheckType(x,a.Typ())})
    })
}
func sourceTypeCheckerFunctionDeclaration(x *TypeChecker,f *PFunction)bool{
    return sourceTypeCheckerCheckMember(x,f,func()bool{
        rt.Assert(x.curFunction==nil,nil)
        x.curFunction=f
        o,k:=sourcePFunctionFields(f);if !k{return false}
        args,k:=sourceParsedFormalArgs(o.args);if !k{return false}
        if !sourcewriterlist.Forall(args,func(a *PFormalArgDecl)bool{return sourceTypeCheckerCheckType(x,a.Typ())}){return false}
        // Original independent f.typ fresh source PFunctionType
        // after the complete first argument check pass.
        if !sourceTypeCheckerCheckType(x,f.Typ()){return false}
        x.curFunction=nil
        return true
    })
}
func sourceTypeCheckerPredicateDeclaration(x *TypeChecker,p *PPredicate)bool{
    return sourceTypeCheckerCheckMember(x,p,func()bool{
        o,k:=sourcePPredicateFields(p);if !k{return false}
        args,k:=sourceParsedFormalArgs(o.args);if !k{return false}
        return sourcewriterlist.Forall(args,func(a *PFormalArgDecl)bool{return sourceTypeCheckerCheckType(x,a.Typ())})
    })
}
func sourceTypeCheckerFieldsCheck(x *TypeChecker,f *PFields)bool{
    return sourceTypeCheckerCheckMember(x,f,func()bool{
        fields,k:=sourcePFieldsFields(f);if !k{return false}
        return sourcewriterlist.Forall(fields,func(fd *PFieldDecl)bool{
            // Original fd.decl=Some(f) before each individual check.
            return sourceSetFieldParent(fd,f)&&sourceTypeCheckerCheckType(x,fd.Typ())
        })
    })
}
func sourceTypeCheckerGroupDuplicate(x *TypeChecker,d sourcewriterlist.List[*PIdnDef])bool{
    o,k:=sourceTypeCheckerFields(x);if !k||!d.Known()||d.IsEmpty(){return false}
    // Original messages ++= left before d.head and d.last.name
    // eager diagnostic label, no additional LastOption allocation.
    left:=o.messages
    node:=sourcewriterlist.Head(d)
    last,k:=sourcewriterlist.LastNonEmpty(d);if !k{return false}
    if !sourcePNodeOwned(node)||!sourcePNodeOwned(last){return false}
    label:="duplicate argument name `"+last.Name()+"`"
    actualPos,known:=sourcePNodeErrorPosition(node);if !known{return false}
    pos,ok:=actualPos.(*SourcePosition);if !ok||pos==nil{return false}
    msg:=NewFastMessage(label,pos,true)
    v,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*FastMessage](),[]*FastMessage{msg});if !k{return false}
    o.messages=sourcewriterlist.AppendVector(left,v);x.messages=o.messages.Values()
    return true
}
func sourceTypeCheckerDomainFunction(x *TypeChecker,f *PDomainFunction)bool{
    if !sourceTypeCheckerCheckType(x,f.Typ()){return false}
    args,k:=sourcePDomainFunctionArgs(f);if !k{return false}
    if !sourcewriterlist.Forall(args,func(a PAnyFormalArgDecl)bool{return sourceTypeCheckerCheckType(x,a.Typ())}){return false}
    // Original independent f.args.inner.toSeq then strict flatMap
    // of actual named/unnamed source Option.
    o,k:=sourcePDomainFunctionFields(f);if !k{return false}
    actual,k:=sourcePDelimitedToSeq(o.args.Inner());if !k{return false}
    ids,k:=sourcewriterlist.FlatMapOption(actual,func(a *PDomainFunctionArg)sourceoption.Option[*PIdnDef]{
        fields,k:=sourcePDomainArgFields(a)
        if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker domain argument name"})}
        return fields.name
    });if !k{return false}
    keys,k:=sourceDeclarationMapKeys();if !k{return false}
    grouped,k:=sourcewriterlist.GroupBy(ids,keys,func(id *PIdnDef)(string,bool){
        if !sourcePNodeOwned(id){return "",false}
        return id.Name(),true
    });if !k{return false}
    // Actual complete Map.collect of selected groups before
    // independent foreach diagnostic callback.
    duplicates,k:=sourcewriterlist.CollectGroups(grouped,func(g sourcewriterlist.List[*PIdnDef])(bool,bool){return g.Len()>1,true});if !k{return false}
    return sourcewriterlist.Forall(duplicates,func(d sourcewriterlist.List[*PIdnDef])bool{return sourceTypeCheckerGroupDuplicate(x,d)})
}
func sourceTypeCheckerDomainFunctions(x *TypeChecker,d *PDomain)bool{
    return sourceTypeCheckerCheckMember(x,d,func()bool{
        funcs,k:=sourcePDomainFuncs(d);if !k{return false}
        return sourcewriterlist.Forall(funcs,func(f *PDomainFunction)bool{return sourceTypeCheckerDomainFunction(x,f)})
    })
}
