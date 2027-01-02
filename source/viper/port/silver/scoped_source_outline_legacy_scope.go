// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Statement.scala155–160 actual older Outline scopedDecls Lazy.
package silver
import "gobra-direct/viper/deps/sourcewritervec"
func sourceOutlineLegacyScopedDecls(x *Seqn)(*scopedSourceOutlineSeqnVectors,[]Declaration,bool){
 o,k:=sourceTransitiveOutlineLegacyFields(x);if !k{return nil,nil,false}
 native,known:=x.scopedDecls.GetQualified(func()([]Declaration,bool){
    // Actual old ss Vector.flatMap. Selected non-extension returns
    // canonical Nil, no arbitrary ExtensionStmt result is invented.
    var values []Declaration
    for _,s:=range o.statements.values{
       l,v,k:=sourceParsedSeqnExtensionDeclarations(s);if !k||!l.Known()||v.Known(){return nil,false}
       l.Each(func(d Declaration){values=append(values,d)})
    }
    extension,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[Declaration](),values);if !k||extension.Len()!=0{return nil,false}
    // Original declarations ++ empty Vector retains the exact old
    // declaration Vector. No conversion to a second lower owner.
    x.sourceOutlineLegacyScope=o
    return append([]Declaration(nil),o.declarations.values...),true
 },func(v []Declaration)bool{
    if x.sourceOutlineLegacyScope!=o||len(v)!=len(o.declarations.values){return false}
    for i,d:=range v{if d!=o.declarations.values[i]{return false}}
    return true
 })
 return o,native,known
}
