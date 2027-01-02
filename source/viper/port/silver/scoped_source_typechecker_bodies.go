// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala114–199 actual selected member bodies.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
func sourceTypeCheckerMethodBody(x *TypeChecker,m *PMethod)bool{
    return sourceTypeCheckerCheckMember(x,m,func()bool{
        o,known:=sourcePMethodFields(m);if !known{return false}
        pres,known:=sourcePSpecsToSeq(o.pres);if !known{return false}
        if !sourcewriterlist.Forall(pres,func(p *PSpecification)bool{
            if !sourceTypeCheckerCheckExpr(x,p.E(),TypeHelper.Impure()){return false}
            return sourceTypeCheckerNoPerm(x,p.E(),false)
        }){return false}
        posts,known:=sourcePSpecsToSeq(o.posts);if !known{return false}
        if !sourcewriterlist.Forall(posts,func(p *PSpecification)bool{
            if !sourceTypeCheckerCheckExpr(x,p.E(),TypeHelper.Impure()){return false}
            return sourceTypeCheckerNoPerm(x,p.E(),false)
        }){return false}
        return o.body.IsEmpty()||sourceTypeCheckerCheckStmt(x,o.body.Get())
    })
}
func sourceTypeCheckerFunctionBody(x *TypeChecker,f *PFunction)bool{
    return sourceTypeCheckerCheckMember(x,f,func()bool{
        rt.Assert(x.curFunction==nil,nil)
        x.curFunction=f
        o,known:=sourcePFunctionFields(f);if !known{return false}
        pres,known:=sourcePSpecsToSeq(o.pres);if !known{return false}
        if !sourcewriterlist.Forall(pres,func(p *PSpecification)bool{
            if !sourceTypeCheckerCheckExpr(x,p.E(),TypeHelper.Impure()){return false}
            if !sourceTypeCheckerNoPerm(x,p.E(),false){return false}
            return sourceTypeCheckerNoMagicWands(x,p.E())
        }){return false}
        if !sourceTypeCheckerSetPermBan(x,sourceoption.Some("function postconditions")){return false}
        x.resultAllowed=true
        posts,known:=sourcePSpecsToSeq(o.posts);if !known{return false}
        if !sourcewriterlist.Forall(posts,func(p *PSpecification)bool{
            if !sourceTypeCheckerCheckExpr(x,p.E(),TypeHelper.Bool()){return false}
            return sourceTypeCheckerNoPerm(x,p.E(),true)
        }){return false}
        if !sourceTypeCheckerSetPermBan(x,sourceoption.None[string]()){return false}
        // Actual Option.map of inner expression complete before
        // independent foreach/fresh function result type demand.
        mapped:=sourceoption.None[PExp]()
        if !o.body.IsEmpty(){mapped=sourceoption.Some(o.body.Get().E().Inner())}
        if !mapped.IsEmpty(){
            actual:=mapped.Get()
            typ,ok:=f.Typ().(*PFunctionType);if !ok{return false}
            if _,known:=sourceParsedFunctionTypeFields(typ);!known{return false}
            if !sourceTypeCheckerCheckExpr(x,actual,typ.ResultType()){return false}
        }
        x.resultAllowed=false
        x.curFunction=nil
        return true
    })
}
func sourceTypeCheckerPredicateBody(x *TypeChecker,p *PPredicate)bool{
    return sourceTypeCheckerCheckMember(x,p,func()bool{
        o,known:=sourcePPredicateFields(p);if !known{return false}
        if o.body.IsEmpty(){return true}
        body:=o.body.Get()
        if !sourceTypeCheckerCheckExpr(x,body.E().Inner(),TypeHelper.Impure()){return false}
        return sourceTypeCheckerNoMagicWands(x,body.E().Inner())
    })
}
func sourceTypeCheckerAxiom(x *TypeChecker,a *PAxiom)bool{
    return sourceTypeCheckerCheckMember(x,a,func()bool{
        if _,known:=sourcePAxiomFields(a);!known{return false}
        return sourceTypeCheckerCheckExpr(x,a.Exp().E().Inner(),TypeHelper.Bool())
    })
}
func sourceTypeCheckerDomainAxioms(x *TypeChecker,d *PDomain)bool{
    return sourceTypeCheckerCheckMember(x,d,func()bool{
        axioms,known:=sourcePDomainAxioms(d);if !known{return false}
        return sourcewriterlist.Forall(axioms,func(a *PAxiom)bool{return sourceTypeCheckerAxiom(x,a)})
    })
}
