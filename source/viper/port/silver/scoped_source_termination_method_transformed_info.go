// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original MethodCheck.scala244–249 and Ast.scala337–351.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceMethodTransformedInfo struct{self *Transformed;comment sourcewriterlist.List[string];cached bool}
func sourceNewMethodTransformed()*Transformed{
 x:=NewTransformed()
 // Actual zero-primary-field case class with fresh identity; the
 // two class body vals retain original canonical List.Nil and false.
 x.sourceTransformed=&sourceMethodTransformedInfo{x,sourcewriterlist.Nil[string](),false}
 return x
}
func sourceMethodTransformedKnown(x *Transformed)bool{
 if x==nil||x.sourceTransformed==nil{return false}
 o:=x.sourceTransformed
 return o.self==x&&o.comment.Known()&&o.comment.IsEmpty()&&!o.cached&&!x.IsCached()&&len(x.Comment())==0
}
