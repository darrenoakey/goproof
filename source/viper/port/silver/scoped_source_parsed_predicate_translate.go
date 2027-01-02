// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala140–145/174–175 actual parsed Predicate signature
// null body and subsequent original Option.map twice copy.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func(x *Translator)sourceTranslatePredicateSignature(p PMember,pp *PPredicate,name string)*Predicate{
 o,known:=sourcePPredicateFields(pp);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Predicate signature fields"})}
 args,known:=sourceParsedFormalArgs(o.args);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Predicate signature args"})}
 mapped:=sourcewriterlist.Map(args,x.LiftArgDecl)
 pos:=TranslatorObj.LiftWhere(pp);info:=TranslatorObj.ToInfo(p.Annotations(),pp)
 result,known:=newSourceParsedPredicate(name,mapped,sourceoption.Option[Exp]{},true,pos,info,NoTrafos)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Predicate signature constructor"})};return result
}
func(x *Translator)sourceTranslatePredicate(pp *PPredicate)*Predicate{
 o,known:=sourcePPredicateFields(pp);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Predicate full fields"})}
 p:=x.findPredicate(pp.Idndef());signature,known:=sourceParsedPredicateFields(p);if !known||!signature.partial{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Predicate signature lookup"})}
 inner:=sourceoption.None[PExp]();if o.body.IsDefined(){inner=sourceoption.Some(o.body.Get().E().Inner())}
 body:=sourceoption.None[Exp]();if inner.IsDefined(){body=sourceoption.Some(x.Exp2(inner.Get(),rt.Some(Rewrite.AsDepType())))}
 result,known:=newSourceParsedPredicate(p.Name(),signature.args,body,false,p.Pos(),p.Info(),p.ErrT())
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Predicate full constructor"})}
 x.memberUpdate(p.Name(),result);return result
}
