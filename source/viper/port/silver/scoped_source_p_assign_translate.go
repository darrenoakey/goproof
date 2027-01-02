// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala217–236 actual selected PAssign source cases.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
    "gobra-direct/viper/rt"
)
type sourceStmtAttach func(func(Position,Info,ErrorTrafo)Stmt,Position,Info,ErrorTrafo)Stmt
func sourcePAssignSingle(pd *PDelimited[PAssignTarget,*PReserved])(PAssignTarget,bool){
    seq,k:=sourcePDelimitedToSeq(pd);if !k{return nil,false}
    // Original PDelimited.unapplySeq => fresh Some(pd.toSeq).
    extract:=sourceoption.Some(seq)
    values:=extract.Get()
    // Original selected sequence-pattern lengthCompare(1), then
    // actual element 0 (List.head), not arbitrary native index.
    if values.IsEmpty()||!sourcewriterlist.DropOne(values).IsEmpty(){return nil,false}
    return sourcewriterlist.Head(values),true
}
func(x *Translator)sourceTranslateAssignment(q *PAssign,position func()Position,info Info,attach sourceStmtAttach)Stmt{
    fail:=func(stage string)Stmt{panic(SourceAnnotationInfoUnavailable{Stage:stage})}
    o,k:=sourcePAssignmentFields(q);if !k{return fail("actual source PAssign fields")}
    // Actual first PCall extractor/guard before independent length.
    if c,isCall:=o.rhs.(*PCall);isCall{
        call,k:=sourcePCallFields(c);if !k{return fail("actual source PAssign method call fields")}
        methodId,argsGroup:=call.id,call.args
        if _,isMethod:=x.memberApply(methodId.Name()).(*Method);isMethod{
            targets,k:=sourcePDelimitedToSeq(o.targets);if !k{return fail("actual source PAssign method targets")}
            result,k:=x.sourceMethodCallAssign(q,targets,func(ts sourcewriterlist.List[*LocalVar])(Stmt,bool){
                // Original independent findMethod before args map.
                method:=x.findMethod(methodId)
                args,k:=sourcePDelimitedToSeq(argsGroup.Inner());if !k{return nil,false}
                translated:=sourcewriterlist.Map(args,x.Exp)
                return attach(func(p Position,i Info,e ErrorTrafo)Stmt{
                    // MethodCall companion method.name inside the
                    // curried metadata application, repeated if used.
                    out,k:=newSourceMethodCallList(method.Name(),translated,ts,p,i,e)
                    if !k{return fail("actual source parsed MethodCall constructor")}
                    return out
                },position(),info,NoTrafos),true
            })
            if !k{return fail("actual source PAssign methodCallAssign")}
            return result
        }
    }
    // Original repeated PAssign pattern and independent length guard.
    repeated,k:=sourcePAssignmentFields(q);if !k{return fail("actual source repeated PAssign fields")}
    length,k:=sourcePDelimitedLength(repeated.targets);if !k{return fail("actual source PAssign length")}
    if length!=1{panic(rt.NewRuntimeException("Found non-unary target of assignment"))}
    if ne,isNew:=repeated.rhs.(*PNewExp);isNew{
        actual,k:=sourcePNewExpFields(ne);if !k{return fail("actual source PAssign new expression")}
        choice:=actual.actual.Inner()
        var fields sourcewriterlist.List[*Field]
        if choice.star!=nil{
            // Original program.fields.flatMap, each inner map
            // completes before next fields-group callback.
            program,k:=sourcePProgramFields(x.program);if !k{return fail("actual source new all-fields owner")}
            fields,k=sourcewriterlist.FlatMapSeq(program.fields,func(g *PFields)(sourcewriterlist.List[*Field],sourcewritervec.SourceWriterEffectVector[*Field],bool){
                var no sourcewritervec.SourceWriterEffectVector[*Field]
                declared,k:=sourcePFieldsFields(g);if !k{return sourcewriterlist.List[*Field]{},no,false}
                return sourcewriterlist.Map(declared,x.translate7),no,true
            });if !k{return fail("actual source new all-fields map")}
        }else{
            refs,k:=sourcePDelimitedToSeq(choice.fields);if !k{return fail("actual source new selected fields")}
            fields=sourcewriterlist.Map(refs,func(r *PIdnRef)*Field{return x.findField(r)})
        }
        // Actual fields complete before independent targets.head and
        // fresh singleton Seq(target) per original methodCallAssign.
        target,k:=sourcePDelimitedHead(repeated.targets);if !k{return fail("actual source new target")}
        result,k:=x.sourceMethodCallAssign(q,sourcewriterlist.Literal(target),func(lv sourcewriterlist.List[*LocalVar])(Stmt,bool){
            if lv.IsEmpty(){panic(rt.NewNoSuchElementException("head of empty list"))}
            lhs:=sourcewriterlist.Head(lv)
            return attach(func(p Position,i Info,e ErrorTrafo)Stmt{
                out,k:=newSourceNewStmtList(lhs,fields,p,i,e);if !k{return fail("actual source parsed NewStmt constructor")}
                return out
            },position(),info,NoTrafos),true
        })
        if !k{return fail("actual source PAssign new methodCallAssign")}
        return result
    }
    // Actual first PDelimited.unapplySeq variable pattern; distinct
    // second invocation only when first concrete class does not match.
    head,k:=sourcePAssignSingle(repeated.targets);if !k{return fail("actual source PAssign variable pattern")}
    if id,ok:=head.(*PIdnUseExp);ok{
        name:=id.Name() // original name before independent decl.get
        decl,k:=sourcePIdnUseExpDecl(id);if !k{return fail("actual source assignment declaration")}
        variable:=rt.As[PAssignableVarDecl](decl.Get())
        typ:=x.Ttyp(variable.Typ())
        localPos:=position()
        sourceInfo,k:=sourceNewParsedPNodeInfo(id);if !k{return fail("actual source assignment LocalVar info")}
        lhs:=NewLocalVar(name,typ,localPos,sourceInfo,NoTrafos)
        rhs:=x.Exp(repeated.rhs)
        return attach(func(p Position,i Info,e ErrorTrafo)Stmt{return NewLocalVarAssign(lhs,rhs,p,i,e)},position(),info,NoTrafos)
    }
    head,k=sourcePAssignSingle(repeated.targets);if !k{return fail("actual source PAssign field pattern")}
    if field,ok:=head.(*PFieldAccess);ok{
        receiver:=x.Exp(field.Rcv())
        actualField:=x.findField(field.FieldIdnref())
        fieldPos:=TranslatorObj.LiftWhere(field)
        sourceInfo,k:=sourceNewParsedPNodeInfo(field);if !k{return fail("actual source assignment FieldAccess info")}
        lhs:=NewFieldAccess(receiver,actualField,fieldPos,sourceInfo,NoTrafos)
        rhs:=x.Exp(repeated.rhs)
        return attach(func(p Position,i Info,e ErrorTrafo)Stmt{return NewFieldAssign(lhs,rhs,p,i,e)},position(),info,NoTrafos)
    }
    return fail("actual source PAssign unmatched target")
}
