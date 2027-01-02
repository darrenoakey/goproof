// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Method lazy ScalaRunTime._hashCode of its first-list fields;
// selected retained Silver Statement.scala66–196 products only.
package silver

import(
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/deps/sourcewriterlist"
)

// The Seq hash is independent of its retained immutable List/Vector
// implementation. Only actual constructor-owned sequences are passed
// here; the callback hashes every element in source iteration order.
func scopedSourceMethodSeqHash[A Node](n int,at func(int)A,hash func(Node)(uint32,bool))(uint32,bool){
    hs:=make([]uint32,n)
    for i:=range hs{
        var known bool
        hs[i],known=hash(at(i));if !known{return 0,false}
    }
    return scalavalue.ScalaStrictSeqValueHash(hs),true
}
func scopedSourceMethodStmtHash(n Node,active map[Node]bool)(uint32,bool){
    if !sourcePureFunctionNodeOwned(n)||active[n]{return 0,false}
    active[n]=true
    defer delete(active,n)
    hash:=func(child Node)(uint32,bool){return scopedSourceMethodStmtHash(child,active)}
    product:=func(tag string,getters ...func()Node)(uint32,bool){
        hs:=make([]uint32,len(getters))
        for i,get:=range getters{
            var known bool
            hs[i],known=hash(get());if !known{return 0,false}
        }
        return scalavalue.ScalaCaseClassValueHash(tag,hs...)
    }
    switch x:=n.(type){
    case *Assert:return product("Assert",func()Node{return x.Exp()})
    case *Assume:return product("Assume",func()Node{return x.Exp()})
    case *Inhale:return product("Inhale",func()Node{return x.Exp()})
    case *Exhale:return product("Exhale",func()Node{return x.Exp()})
    case *Package:
        if !sourceParsedProductAdmitted(x){return 0,false}
        return product("Package",func()Node{return x.Wand()},func()Node{return x.ProofScript()})
    case *Apply:
        if !sourceParsedProductAdmitted(x){return 0,false}
        return product("Apply",func()Node{return x.Exp()})
    case *LocalVarAssign:
        lhs,ok:=x.Lhs().(*LocalVar);if !ok{return 0,false}
        return product("LocalVarAssign",func()Node{return lhs},func()Node{return x.Rhs()})
    case *FieldAssign:
        lhs,ok:=x.Lhs().(*FieldAccess);if !ok{return 0,false}
        return product("FieldAssign",func()Node{return lhs},func()Node{return x.Rhs()})
    case *Goto:
        h,known:=scalavalue.ScalaUTF16StringHash(x.Target());if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("Goto",h)
    case *Label:
        if sourceParsedLabelMarked(x){
            invs,known:=sourceParsedLabelFields(x);if !known{return 0,false}
            name,known:=scalavalue.ScalaUTF16StringHash(x.Name());if !known{return 0,false}
            values,known:=sourcewriterlist.Hash(invs,func(e Exp)(uint32,bool){return hash(e)});if !known{return 0,false}
            return scalavalue.ScalaCaseClassValueHash("Label",name,values)
        }
        if !ScopedSourceControlLabelBound(x)&&!ScopedSourceMethodReturnLabelBound(x){return 0,false}
        h,known:=scalavalue.ScalaUTF16StringHash(x.Name());if !known{return 0,false}
        // Both actual Nil and Vector0 label sites are empty Seq values.
        return scalavalue.ScalaCaseClassValueHash("Label",h,scalavalue.ScalaStrictSeqValueHash(nil))
    case *MethodCall:
        args,targets,known:=ScopedSourceMethodCallVectors(x);if !known{return 0,false}
        name,known:=scalavalue.ScalaUTF16StringHash(x.methodName);if !known{return 0,false}
        ah,known:=scopedSourceMethodSeqHash(args.Len(),args.At,hash);if !known{return 0,false}
        th,known:=scopedSourceMethodSeqHash(targets.Len(),targets.At,hash);if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("MethodCall",name,ah,th)
    case *If:
        if !ScopedSourceControlIfAdmitted(x){return 0,false}
        return product("If",func()Node{return x.Cond()},func()Node{return x.Thn()},func()Node{return x.Els()})
    case *Quasihavoc,*Quasihavocall:
        o,known:=sourceParsedHavocFields(n.(Stmt));if !known{return 0,false}
        var vars uint32
        if o.vars.Known(){vars,known=sourcewriterlist.Hash(o.vars,func(v *LocalVarDecl)(uint32,bool){return hash(v)});if !known{return 0,false}}
        lhs,known:=sourceAccessOptionHash(o.lhs,func(e Exp)(uint32,bool){return hash(e)});if !known{return 0,false}
        exp,known:=hash(o.exp);if !known{return 0,false}
        if o.vars.Known(){return scalavalue.ScalaCaseClassValueHash("Quasihavocall",vars,lhs,exp)}
        return scalavalue.ScalaCaseClassValueHash("Quasihavoc",lhs,exp)
    case *While:
        if sourceParsedWhileMarked(x){
            o,known:=sourceParsedWhileFields(x);if !known{return 0,false}
            cond,known:=hash(o.cond);if !known{return 0,false}
            invs,known:=sourcewriterlist.Hash(o.invs,func(v Exp)(uint32,bool){return hash(v)});if !known{return 0,false}
            body,known:=hash(o.body);if !known{return 0,false}
            return scalavalue.ScalaCaseClassValueHash("While",cond,invs,body)
        }
        if !ScopedSourceControlWhileAdmitted(x){return 0,false}
        cond,known:=hash(x.Cond());if !known{return 0,false}
        v:=x.sourceOutlineWhile.invariants.values
        invs,known:=scopedSourceMethodSeqHash(len(v),func(i int)Exp{return v[i]},hash);if !known{return 0,false}
        body,known:=hash(x.Body());if !known{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("While",cond,invs,body)
    case *Seqn:
        var sh,dh uint32
        var known bool
        switch{
        case sourceParsedSeqnMarked(x):
            f,ok:=sourceParsedSeqnFieldsOf(x);if !ok{return 0,false}
            sh,known=sourcewriterlist.Hash(f.statements,func(s Stmt)(uint32,bool){return hash(s)});if !known{return 0,false}
            dh,known=sourcewriterlist.Hash(f.declarations,func(d Declaration)(uint32,bool){v,ok:=d.(*LocalVarDecl);if !ok{return 0,false};return hash(v)});if !known{return 0,false}
        case ScopedSourceOutlineGeneratedLowerMarked(x):
            stmts,decls,ok:=ScopedSourceOutlineGeneratedLowerFields(x);if !ok{return 0,false}
            sh,known=scopedSourceMethodSeqHash(stmts.Len(),stmts.At,hash);if !known{return 0,false}
            dh,known=scopedSourceMethodSeqHash(decls.Len(),decls.At,hash);if !known{return 0,false}
        case x.sourceDefaultMethodSeqn!=nil:
            // Actual selected init/body/assume-false declaration Vector0.
            o:=x.sourceDefaultMethodSeqn
            switch o.site{
            case scopedSourceDefaultMethodInit:known=ScopedSourceDefaultMethodInitAdmitted(x)
            case scopedSourceDefaultMethodBody:known=ScopedSourceDefaultMethodBodyAdmitted(x)
            case scopedSourceDefaultMethodAssumeFalse:known=scopedSourceMethodAssumeFalseBodyAdmitted(x)
            }
            if !known{return 0,false}
            sh,known=scopedSourceMethodSeqHash(o.statements.Len(),o.statements.At,hash);if !known{return 0,false}
            dh,known=scopedSourceMethodSeqHash(o.declarations.Len(),o.declarations.At,hash);if !known{return 0,false}
        case x.sourceMethodBackAssignments!=nil:
            v,ok:=ScopedSourceMethodBackAssignments(x);if !ok{return 0,false}
            sh,known=scopedSourceMethodSeqHash(v.Len(),v.At,hash);if !known{return 0,false}
            dh=scalavalue.ScalaStrictSeqValueHash(nil) // exact canonical Nil
        case x.sourceOutlineVectors!=nil:
            if !scopedSourceOutlineSeqnBound(x){return 0,false}
            o:=x.sourceOutlineVectors
            sh,known=scopedSourceMethodSeqHash(len(o.statements.values),func(i int)Stmt{return o.statements.values[i]},hash);if !known{return 0,false}
            dh,known=scopedSourceMethodSeqHash(len(o.declarations.values),func(i int)Declaration{return o.declarations.values[i]},hash);if !known{return 0,false}
        default:return 0,false
        }
        return scalavalue.ScalaCaseClassValueHash("Seqn",sh,dh)
    case Exp,*LocalVarDecl,*Field:
        // Existing selected direct source Exp/field/declaration closed
        // hash domain; no statement can occur within these products.
        return ScopedSourceFunctionChildHash(n)
    default:return 0,false
    }
}
func scopedSourceDefaultMethodHash(x *Method,f ScopedSourceDefaultMethodFields)(uint32,bool){
    name,known:=scalavalue.ScalaUTF16StringHash(x.name);if !known{return 0,false}
    args,known:=sourcePureFunctionVectorHash(f.Args);if !known{return 0,false}
    returns,known:=sourcePureFunctionVectorHash(f.Returns);if !known{return 0,false}
    pres,known:=sourcePureFunctionVectorHash(f.Pres);if !known{return 0,false}
    posts,known:=sourcePureFunctionVectorHash(f.Posts);if !known{return 0,false}
    var body uint32
    if f.Body.IsEmpty(){body,known=scalavalue.ScalaCaseClassValueHash("None")}else{
        h,ok:=scopedSourceMethodStmtHash(f.Body.Get(),make(map[Node]bool));if !ok{return 0,false}
        body,known=scalavalue.ScalaCaseClassValueHash("Some",h)
    }
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Method",name,args,returns,pres,posts,body)
}
