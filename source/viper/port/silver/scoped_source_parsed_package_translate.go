// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Translator249–251 retained proofScript Option.map.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
func(x *Translator)sourceTranslatePackageWand(st *PPackageWand,position func()Position,info Info,attachMeta func(func(Position,Info,ErrorTrafo)Stmt,Position,Info,ErrorTrafo)Stmt)Stmt{
 o,known:=sourcePPackageWandFields(st);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Package owner"})}
 wand:=rt.As[*MagicWand](x.Exp2(o.expression,rt.Some(Rewrite.AsDepType())))
 mapped:=sourceoption.None[*Seqn]()
 if o.proof.IsDefined(){
    block:=rt.As[*Seqn](x.Stmt(o.proof.Get()))
    if _,known:=sourceParsedSeqnFieldsOf(block);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Package proof block"})}
    mapped=sourceoption.Some(block)
 }
 var proof *Seqn
 if mapped.IsDefined(){proof=mapped.Get()}else{proof=actualSourceParsedEmptyStmt()}
 return attachMeta(func(p Position,i Info,e ErrorTrafo)Stmt{return NewPackage(wand,proof,p,i,e)},position(),info,NoTrafos)
}
