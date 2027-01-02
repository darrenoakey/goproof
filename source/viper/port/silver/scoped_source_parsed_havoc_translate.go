// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Actual Translator274–280 and 351–365 source Option and pair.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceTranslatedHavocPair struct{lhs sourceoption.Option[Exp];resource ResourceAccess}
func(x *Translator)sourceTranslateHavocParts(o *sourceParserHavocOwner)(*sourceTranslatedHavocPair,bool){
 lhs:=sourceoption.None[Exp]()
 if o.lhs.IsDefined(){lhs=sourceoption.Some(x.Exp(o.lhs.Get().lhs))}
 switch e:=x.Exp(o.rhs).(type){
 case *FieldAccess:return &sourceTranslatedHavocPair{lhs,e},true
 case *PredicateAccessPredicate:
    // Original case-class extractor retains the primary permExp
    // Option, not constructor-derived FullPerm.
    loc:=e.Loc()
    perm,known:=ScopedSourceAccessPermissionOption(e);if !known{return nil,false}
    if perm.IsDefined(){if _,full:=perm.Get().(*FullPerm);!full{return nil,false}}
    return &sourceTranslatedHavocPair{lhs,loc},true
 case *MagicWand:return &sourceTranslatedHavocPair{lhs,e},true
 default:return nil,false
 }
}
func(x *Translator)sourceTranslateHavoc(s PStmt,position func()Position,info Info,attachMeta func(func(Position,Info,ErrorTrafo)Stmt,Position,Info,ErrorTrafo)Stmt)Stmt{
 o,known:=sourceParserHavocFields(s);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havoc owner"})}
 var vars sourcewriterlist.List[*LocalVarDecl]
 if _,all:=s.(*PQuasihavocall);all{
    actual,known:=sourcePDelimitedToSeq(o.vars);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havocall vars"})}
    vars=sourcewriterlist.Map(actual,x.LiftLogicalDecl)
 }
 pair,known:=x.sourceTranslateHavocParts(o);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havoc resource"})}
 return attachMeta(func(p Position,i Info,e ErrorTrafo)Stmt{
    if vars.Known(){
        result,known:=newSourceParsedHavocall(vars,pair.lhs,pair.resource,p,i,e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havocall constructor"})};return result
    }
    result,known:=newSourceParsedHavoc(pair.lhs,pair.resource,p,i,e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havoc constructor"})};return result
 },position(),info,NoTrafos)
}
