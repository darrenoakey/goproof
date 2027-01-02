// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Identifiers.scala concrete case class key laws, selected
// SimpleIdentifier and fresh SuffixedIdentifier with simple prefix.
package silicon
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/silver")
func sourceFreshIdentifierKnown(id Identifier)bool{
 switch x:=id.(type){case *SimpleIdentifier:return sourceSimpleIdentifierKnown(x);case *SuffixedIdentifier:if !sourceSuffixedIdentifierKnown(x){return false};p,k:=x.sourceSuffixed.prefix.(*SimpleIdentifier);return k&&sourceSimpleIdentifierKnown(p)}
 return false
}
func sourceFreshIdentifierHash(id Identifier)(uint32,bool){
 if !sourceFreshIdentifierKnown(id){return 0,false}
 if x,k:=id.(*SuffixedIdentifier);k{
  o:=x.sourceSuffixed
  prefix,k:=sourceSimpleIdentifierHash(o.prefix);if !k{return 0,false}
  sep,k:=scalavalue.ScalaUTF16StringHash(o.separator);if !k{return 0,false}
  suffix,k:=scalavalue.ScalaUTF16StringHash(o.suffix);if !k{return 0,false}
  return scalavalue.ScalaCaseClassValueHash("SuffixedIdentifier",prefix,sep,suffix)
 }
 return sourceSimpleIdentifierHash(id)
}
func sourceFreshIdentifierEqual(a,b Identifier)(bool,bool){
 if !sourceFreshIdentifierKnown(a)||!sourceFreshIdentifierKnown(b){return false,false}
 if a==b{return true,true}
 x,k:=a.(*SuffixedIdentifier);y,l:=b.(*SuffixedIdentifier)
 if k!=l{return false,true}
 if !k{return sourceSimpleIdentifierEqual(a,b)}
 same,known:=sourceSimpleIdentifierEqual(x.sourceSuffixed.prefix,y.sourceSuffixed.prefix);if !known||!same{return same,known}
 same,known=silver.SourceCauseStringEqual(x.sourceSuffixed.separator,y.sourceSuffixed.separator);if !known||!same{return same,known}
 return silver.SourceCauseStringEqual(x.sourceSuffixed.suffix,y.sourceSuffixed.suffix)
}
