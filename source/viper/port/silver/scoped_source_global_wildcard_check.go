// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original TerminationASTExtension.scala89 actual global wildcard
// condition.toSeq.flatMap(Consistency.checkPure) on retained None.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceGlobalWildcardCheck(x *DecreasesWildcard)[]*ConsistencyError{
 if !sourceGlobalWildcardKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source global wildcard check owner"})}
 o:=x.sourceGlobalWildcard
 v,k:=x.check.GetQualified(func()([]*ConsistencyError,bool){
    input:=sourcewriterlist.Nil[Exp]() // actual retained condition None -> Seq Nil
    result,k:=sourcewriterlist.FlatMapSeq(input,func(e Exp)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
       v,k:=sourceCheckPureList(e);return v,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},k
    });if !k{return nil,false}
    o.check=result;return result.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.check,v)})
 if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source global wildcard Check"})};return v
}
