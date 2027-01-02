// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// ParseAst.scala765–768 original PTypeSubstitution.* Map foldLeft.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceParserSubstitutionTimes(s,other PTypeSubstitution)(*sourceParserSubstitutionEither,bool){
 if _,k:=sourceParserSubProductOf(s);!k{return nil,false}
 o,k:=sourceParserSubProductOf(other);if !k{return nil,false}
 // Original other.m receiver then fresh Right(this) before fold.
 result:=sourceParserSubstitutionRight(s)
 if o.positive==nil{return result,true}
 known:=o.positive.source.Each(func(e scalachamp.MapEntry[string,PType])bool{
    // Each actual iterator entry is a fresh input binding pair,
    // including when the accumulator is already Left.
    pair:=&sourceParserSubBinding{e.Key,e.Value}
    if result.left!=nil{return true}
    key:=sourceParserTypeVar(pair.key)
    next,k:=sourceParserSubstitutionAddSelected(result.right,key,pair.value)
    if !k{return false}
    result=next;return true
 })
 if !known{return nil,false}
 return result,true
}
