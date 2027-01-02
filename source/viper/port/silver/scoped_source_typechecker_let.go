// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Resolver.scala818–824 and ParseAst1160–1164 actual selected Let
// checkInternal and forceSubstitution independent callbacks.
package silver
func sourceTypeCheckerCheckLet(x *TypeChecker,p *PLet)bool{
 if _,known:=sourceTypeCheckerFields(x);!known{return false}
 o,known:=sourcePLetFields(p);if !known{return false}
 old:=x.curMember;x.curMember=p
 if !sourceTypeCheckerCheckSimpleInternal(x,o.group.Inner()){return false}
 if !sourceTypeCheckerCheckSimpleInternal(x,o.nested.Body()){return false}
 p.SetTyp(o.nested.Body().Typ())
 x.curMember=old;return true
}
func sourcePLetForce(p *PLet,ts PTypeSubstitution)bool{
 if _,known:=sourcePLetFields(p);!known{return false}
 if !sourceSimpleExpressionForce(p.Exp().Inner(),ts){return false}
 if !sourceSimpleExpressionForce(p.NestedScope().Body(),ts){return false}
 p.SetTyp(p.NestedScope().Body().Typ())
 return true
}
