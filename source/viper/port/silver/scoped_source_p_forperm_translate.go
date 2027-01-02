// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala606–615 actual selected PForPerm source fields,
// complete declaration map, resource translation and chosen body.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func(x *Translator)sourceTranslatePForPerm(q *PForPerm,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)Exp{
    o,known:=sourcePQuantifierFields(q);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed PForPerm fields"})}
    vars,known:=sourcePDelimitedToSeq(o.vars);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PForPerm vars"})}
    varList:=sourcewriterlist.Map(vars,x.LiftLogicalDecl)
    // Original full varList before goExp(fp.accessRes).
    r:=goExp(q.AccessRes())
    var resource ResourceAccess
    switch v:=r.(type){
    case *PredicateAccessPredicate:
        // Actual first-list inner captured before independent body.
        if _,known:=ScopedSourceAccessPermissionOption(v);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PForPerm predicate resource"})}
        resource=v.Loc()
    case *FieldAccess:resource=v
    case *PredicateAccess:resource=v
    case *MagicWand:resource=v
    default:
        // Original sys.error interpolates arbitrary other expression;
        // broader source formatter/error class held, not a fake result.
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source PForPerm resource diagnostic"})
    }
    body:=goExp(o.body)
    return meta(func(pos Position,info Info,trafo ErrorTrafo)Exp{
        out,known:=newSourceForPerm(varList,resource,body,pos,info,trafo)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ForPerm constructor"})}
        return out
    })
}
