// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala280–343 actual selected assignment target and RHS
// source query/filter/zip/Option/diagnostic order.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
// Actual currently translated expression dispatcher selected literal,
// identifier and annotation only. Wider original operator lane held.
func sourceTypeCheckerCheckExpr(x *TypeChecker,e PExp,t PType)bool{
    return sourceTypeCheckerCheckSimpleExpr(x,e,t)
}
func sourceTypeCheckerAssignTarget(x *TypeChecker,target PAssignTarget)bool{
    switch t:=target.(type){
    case *PIdnUseExp:
        if !sourcePNodeOwned(t){return false}
        id:=t.Idnref()
        if _,k:=sourceIdnUseFields(id);!k{return false}
        id.SetAssignUse(true)
        decls,k:=sourceIdnUseDecls(id);if !k{return false}
        if decls.IsEmpty(){
            return sourceTypeCheckerRecord(x,t,func()(string,bool){return "undeclared identifier `"+id.Name()+"`, expected parameter or local variable",true})
        }
        // Original independent filter result discarded before decl.
        if _,k=sourceIdnUseFilter(id,func(d PDeclarationInner)bool{_,ok:=d.(PAssignableVarDecl);return ok});!k{return false}
        first,k:=sourcePIdnUseExpDecl(t);if !k{return false}
        if !first.IsEmpty(){
            next,k:=sourcePIdnUseExpDecl(t);if !k{return false}
            return sourceTypeCheckerCheckExpr(x,t,next.Get().Typ())
        }
        decls,k=sourceIdnUseDecls(id);if !k{return false}
        if decls.IsEmpty(){return sourceTypeCheckerRecord(x,t,func()(string,bool){return "expected an assignable identifier `"+id.Name()+"` as lhs",true})}
        return sourceTypeCheckerRecord(x,t,func()(string,bool){return "ambiguous identifier `"+id.Name()+"`, expected single parameter or local variable",true})
    case *PFieldAccess:
        if !sourcePNodeOwned(t){return false}
        field:=t.FieldIdnref()
        if _,k:=sourceIdnUseFields(field);!k{return false}
        field.SetAssignUse(true)
        first,k:=sourceIdnUseDecl(field);if !k{return false}
        if !first.IsEmpty(){
            next,k:=sourceIdnUseDecl(field);if !k{return false}
            decl,k:=sourceoption.NarrowView[PDeclarationInner,*PFieldDecl](next);if !k{return false}
            return sourceTypeCheckerCheckExpr(x,t,decl.Get().Typ())
        }
        all,k:=sourceIdnUseDecls(field);if !k{return false}
        if all.Len()>1{return sourceTypeCheckerRecord(x,field,func()(string,bool){return "ambiguous field `"+field.Name()+"`",true})}
        return sourceTypeCheckerRecord(x,field,func()(string,bool){return "undeclared field `"+field.Name()+"`",true})
    case *PCall:
        // Actual Unexpected node diagnostic formatting held.
        return false
    default:return false
    }
}
type sourceCheckAssignPair struct{formal PUnnamedTypedDeclaration;actual PExp}
func sourceTypeCheckMethodArgs(d PDeclarationInner)(sourcewriterlist.List[*PFormalArgDecl],bool){
    var no sourcewriterlist.List[*PFormalArgDecl]
    m,ok:=d.(*PMethod);if !ok{return no,false}
    o,k:=sourcePMethodFields(m);if !k{return no,false}
    return sourceParsedFormalArgs(o.args)
}
func sourceTypeCheckerAssignMethod(x *TypeChecker,stmt *PAssign,targets *PDelimited[PAssignTarget,*PReserved],c *PCall,funcRef *PIdnRef)bool{
    empty,k:=sourceIdnUseFilter(funcRef,func(d PDeclarationInner)bool{_,ok:=d.(*PMethod);return ok});if !k{return false}
    if empty{return sourceTypeCheckerRecord(x,funcRef,func()(string,bool){return "undeclared call `"+funcRef.Name()+"`, expected function or method",true})}
    empty,k=sourceIdnUseFilter(funcRef,func(d PDeclarationInner)bool{
        args,k:=sourceTypeCheckMethodArgs(d);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source method formalArgs"})}
        actual,k:=sourcePCallArgs(c);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source call args"})}
        return args.Len()==actual.Len()
    });if !k{return false}
    if empty{return sourceTypeCheckerRecord(x,c,func()(string,bool){return "wrong number of arguments",true})}
    empty,k=sourceIdnUseFilter(funcRef,func(d PDeclarationInner)bool{
        m,ok:=d.(*PMethod);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual selected method return filter"})}
        returns,k:=sourcePMethodReturns(m);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source method formalReturns"})}
        n,k:=sourcePDelimitedLength(targets);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source assignment target length"})}
        return returns.Len()==n
    });if !k{return false}
    if empty{return sourceTypeCheckerRecord(x,stmt,func()(string,bool){return "wrong number of targets",true})}
    first,k:=sourceIdnUseDecl(funcRef);if !k{return false}
    if first.IsEmpty(){return sourceTypeCheckerRecord(x,stmt,func()(string,bool){return "ambiguous method call",true})}
    selected,k:=sourceIdnUseDecl(funcRef);if !k{return false}
    m,ok:=selected.Get().(*PMethod);if !ok{return false}
    formals,k:=sourceTypeCheckMethodArgs(m);if !k{return false}
    formalTargets,k:=sourcePMethodReturns(m);if !k{return false}
    if !sourcewriterlist.Forall(formals,func(f *PFormalArgDecl)bool{return sourceTypeCheckerCheckType(x,f.Typ())}){return false}
    // Original complete shorter first zip before independent
    // target.toSeq and second shorter zip, fresh tuple refs then ++.
    args,k:=sourcePCallArgs(c);if !k{return false}
    left:=sourcewriterlist.ZipWith(formals,args,func(f *PFormalArgDecl,a PExp)*sourceCheckAssignPair{return &sourceCheckAssignPair{f,a}})
    targetList,k:=sourcePDelimitedToSeq(targets);if !k{return false}
    right:=sourcewriterlist.ZipWith(formalTargets,targetList,func(f *PFormalReturnDecl,a PAssignTarget)*sourceCheckAssignPair{
        actual,ok:=a.(PExp);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source assign target Expr"})}
        return &sourceCheckAssignPair{f,actual}
    })
    return sourcewriterlist.Forall(sourcewriterlist.Concat(left,right),func(p *sourceCheckAssignPair)bool{
        return sourceTypeCheckerCheckExpr(x,p.actual,p.formal.Typ())
    })
}
func sourceTypeCheckerAssign(x *TypeChecker,stmt *PAssign)bool{
    if _,k:=sourceTypeCheckerFields(x);!k{return false}
    o,k:=sourcePAssignmentFields(stmt);if !k{return false}
    targets,k:=sourcePDelimitedToSeq(o.targets);if !k{return false}
    if !sourcewriterlist.Forall(targets,func(t PAssignTarget)bool{return sourceTypeCheckerAssignTarget(x,t)}){return false}
    // Original first RHS PCall match and guard length != 1 ||
    // independent actual func.decls.forall(!PAnyFunction).
    if c,ok:=o.rhs.(*PCall);ok{
        fields,k:=sourcePCallFields(c);if !k{return false}
        n,k:=sourcePDelimitedLength(o.targets);if !k{return false}
        method:=n!=1
        if !method{
            decls,k:=sourceIdnUseDecls(fields.id);if !k{return false}
            method=sourcewriterlist.Forall(decls,func(d PDeclarationInner)bool{_,isFn:=d.(PAnyFunction);return !isFn})
        }
        if method{return sourceTypeCheckerAssignMethod(x,stmt,o.targets,c,fields.id)}
    }
    // Original independent PNewExp case and length guard.
    if ne,ok:=o.rhs.(*PNewExp);ok{
        fields,k:=sourcePNewExpFields(ne);if !k{return false}
        n,k:=sourcePDelimitedLength(o.targets);if !k{return false}
        if n==1{
            target,k:=sourcePDelimitedHead(o.targets);if !k{return false}
            actual,ok:=target.(PExp);if !ok||!sourceTypeCheckerCheckExpr(x,actual,TypeHelper.Ref()){return false}
            choice:=fields.actual.Inner()
            if choice.star!=nil{return true}
            refs,k:=sourcePDelimitedToSeq(choice.fields);if !k{return false}
            return sourcewriterlist.Forall(refs,func(f *PIdnRef)bool{
                decls,k:=sourceIdnUseDecls(f);if !k{return false}
                if decls.IsEmpty(){return sourceTypeCheckerRecord(x,f,func()(string,bool){return "undeclared field `"+f.Name()+"`",true})}
                again,k:=sourceIdnUseDecls(f);if !k{return false}
                if again.Len()>1{return sourceTypeCheckerRecord(x,f,func()(string,bool){return "ambiguous field `"+f.Name()+"`",true})}
                return true
            })
        }
    }
    // Independent unary general RHS guard and original target.head.typ.
    n,k:=sourcePDelimitedLength(o.targets);if !k{return false}
    if n==1{
        head,k:=sourcePDelimitedHead(o.targets);if !k{return false}
        actual,ok:=head.(PExp);if !ok{return false}
        return sourceTypeCheckerCheckExpr(x,o.rhs,actual.Typ())
    }
    if o.op.IsEmpty(){return sourceTypeCheckerRecord(x,stmt,func()(string,bool){return "invalid expression in statement position, only method calls with no returns are allowed in a statement position",true})}
    n,k=sourcePDelimitedLength(o.targets);if !k{return false}
    if n==0{return sourceTypeCheckerRecord(x,stmt,func()(string,bool){return "expected a target when assigning an expression",true})}
    return sourceTypeCheckerRecord(x,stmt,func()(string,bool){return "expected a method call when assigning to multiple targets",true})
}
