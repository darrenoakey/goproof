// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1586/1670–1762 actual selected member primary
// children: retained annotation List, other first-list child slots.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceResolverEmitAnnotations(x PAnnotated,emit func(PNode)bool)bool{
    annotations,k:=sourceParsedMemberAnnotations(x);if !k{return false}
    return sourcewriterlist.Forall(annotations,func(a *PAnnotation)bool{return emit(a)})
}
func sourceResolverMemberChildren(n PNode,emit func(PNode)bool)(recognized,known bool){
    switch x:=n.(type){
    case *PAxiom:return true,sourcePAxiomChildFields(x,emit)
    case *PImport:
        return true,sourceResolverEmitAnnotations(x,emit)&&emit(x.imprt)&&emit(x.file)
    case *PFields:
        // Direct fields owner, not PFieldsFields.toSeq (original
        // Product child is actual PDelimited and optional semicolon).
        o:=x.sourceFields
        if o==nil||o.self!=x||!sourcePDelimitedRef(x.fields,o.fields)||!sourcePDelimitedOptionMatches(x.s,o.semi){return true,false}
        if !sourceResolverEmitAnnotations(x,emit)||!emit(x.field)||!emit(o.fields){return true,false}
        return true,o.semi.IsEmpty()||emit(o.semi.Get())
    case *PFunction:
        o,k:=sourcePFunctionFields(x);if !k{return true,false}
        if !sourceResolverEmitAnnotations(x,emit)||!emit(x.keyword)||!emit(x.idndef)||!emit(o.args.group)||!emit(x.c)||!emit(x.resultType)||!emit(o.pres)||!emit(o.posts){return true,false}
        return true,o.body.IsEmpty()||emit(o.body.Get())
    case *PPredicate:
        o,k:=sourcePPredicateFields(x);if !k{return true,false}
        if !sourceResolverEmitAnnotations(x,emit)||!emit(x.keyword)||!emit(x.idndef)||!emit(o.args.group){return true,false}
        return true,o.body.IsEmpty()||emit(o.body.Get())
    case *PMethod:
        o,k:=sourcePMethodFields(x);if !k{return true,false}
        if !sourceResolverEmitAnnotations(x,emit)||!emit(x.keyword)||!emit(x.idndef)||!emit(o.args.group){return true,false}
        if !o.returns.IsEmpty()&&!emit(o.returns.Get()){return true,false}
        if !emit(o.pres)||!emit(o.posts){return true,false}
        return true,o.body.IsEmpty()||emit(o.body.Get())
    case *PDomain:
        o,k:=sourcePDomainFields(x);if !k{return true,false}
        if !sourceResolverEmitAnnotations(x,emit)||!emit(x.domain)||!emit(x.idndef){return true,false}
        if !o.typVars.IsEmpty()&&!emit(o.typVars.Get()){return true,false}
        if !o.interpretations.IsEmpty()&&!emit(o.interpretations.Get()){return true,false}
        return true,emit(o.members)
    case *PDomainFunction:
        o,k:=sourcePDomainFunctionFields(x);if !k{return true,false}
        if !sourceResolverEmitAnnotations(x,emit){return true,false}
        if !o.unique.IsEmpty()&&!emit(o.unique.Get()){return true,false}
        if !emit(x.keyword)||!emit(x.idndef)||!emit(o.args)||!emit(x.c)||!emit(x.resultType){return true,false}
        return true,o.interpretation.IsEmpty()||emit(o.interpretation.Get())
    case *PDomainFunctionArg:
        o,k:=sourcePDomainArgFields(x);if !k{return true,false}
        if !o.name.IsEmpty()&&!emit(o.name.Get()){return true,false}
        if !o.colon.IsEmpty()&&!emit(o.colon.Get()){return true,false}
        return true,emit(o.typ)
    case *PDomainFunctionInterpretation:
        return true,emit(x.k)&&emit(x.i)
    case *PDomainInterpretation:
        return true,emit(x.name)&&emit(x.c)&&emit(x.lit)
    case *PDomainInterpretations:
        o,k:=sourcePDomainInterpretationsFields(x);return true,k&&emit(o.keyword)&&emit(o.group)
    case *PMethodReturns:
        return true,emit(x.k)&&emit(x.formalReturns)
    case *PSpecs:
        o,k:=sourcePSpecsFields(x);return true,k&&emit(o.specs)
    case *PSpecification:
        return true,emit(x.k)&&emit(x.e)
    case *PBracedExp:
        return true,emit(x.e)
    case *PAnnotation:
        return true,emit(x.at)&&emit(x.key)&&emit(x.values)
    case *PStringLiteral:
        return true,emit(x.grouped)
    default:return false,false
    }
}
