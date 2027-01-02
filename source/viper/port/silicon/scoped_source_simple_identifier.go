// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Identifiers.scala Identifier.apply/SimpleIdentifier primary.
package silicon
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/silver")
type sourceSimpleIdentifierOwner struct{self *SimpleIdentifier;name,toString string}
func sourceNewSimpleIdentifier(name string)(Identifier,bool){
 if _,k:=silver.SourceCauseStringEqual(name,name);!k{return nil,false}
 // Original fresh SimpleIdentifier(name) plus eager val toString=name,
 // logical String value retained, physical Java identity held.
 x:=&SimpleIdentifier{name:name};x.sourceSimple=&sourceSimpleIdentifierOwner{x,name,name};return x,true
}
func sourceSimpleIdentifierKnown(x *SimpleIdentifier)bool{
 if x==nil||x.sourceSimple==nil{return false};o:=x.sourceSimple
 return o.self==x&&o.name==x.name&&o.toString==x.name
}
func sourceSimpleIdentifierHash(x Identifier)(uint32,bool){
 a,k:=x.(*SimpleIdentifier);if !k||!sourceSimpleIdentifierKnown(a){return 0,false}
 name,k:=scalavalue.ScalaUTF16StringHash(a.sourceSimple.name);if !k{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("SimpleIdentifier",name)
}
func sourceSimpleIdentifierEqual(a,b Identifier)(bool,bool){
 x,k:=a.(*SimpleIdentifier);if !k||!sourceSimpleIdentifierKnown(x){return false,false};y,k:=b.(*SimpleIdentifier);if !k||!sourceSimpleIdentifierKnown(y){return false,false}
 if x==y{return true,true}
 return silver.SourceCauseStringEqual(x.sourceSimple.name,y.sourceSimple.name)
}
