// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Consistency.scala99–126 actual Ancestor Strategy Innermost.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceNoPermissionsStrategy struct{found bool;active map[Node]bool}
type sourceNoPermissionsContext struct{
 ancestors sourcewriterlist.List[Node]
 strategy *sourceNoPermissionsStrategy
 parent sourceoption.Option[Node]
}
type sourceNoPermissionsTuple struct{node Node;context *sourceNoPermissionsContext}
func(c *sourceNoPermissionsContext)addAncestor(n Node)*sourceNoPermissionsContext{
 return &sourceNoPermissionsContext{ancestors:sourcewriterlist.Concat(c.ancestors,sourcewriterlist.Literal(n)),strategy:c.strategy}
}
func(c *sourceNoPermissionsContext)replaceNode(n Node)*sourceNoPermissionsContext{
 return &sourceNoPermissionsContext{ancestors:sourcewriterlist.Concat(sourcewriterlist.DropRightOne(c.ancestors),sourcewriterlist.Literal(n)),strategy:c.strategy}
}
func(c *sourceNoPermissionsContext)parentOption()sourceoption.Option[Node]{
 if !c.parent.Known(){c.parent=sourcewriterlist.LastOption(sourcewriterlist.DropRightOne(c.ancestors))}
 return c.parent
}
func(s *sourceNoPermissionsStrategy)matches(n Node,c *sourceNoPermissionsContext)bool{
 switch n.(type){
 case *FieldAccessPredicate:return true
 case *PredicateAccessPredicate:
    p:=c.parentOption();if p.IsEmpty(){return true};_,unfold:=p.Get().(*Unfolding);return !unfold
 case *MagicWand:
    p:=c.parentOption();if p.IsEmpty(){return true};_,apply:=p.Get().(*Applying);return !apply
 }
 return false
}
func(s *sourceNoPermissionsStrategy)rule(n Node,c *sourceNoPermissionsContext)(*sourceNoPermissionsTuple,bool){
 // Rule.execute checks original PF.isDefinedAt on fresh tuple, then
 // applies the repeated guarded input tuple and context.replaceNode.
 probe:=&sourceNoPermissionsTuple{n,c}
 if s.matches(probe.node,probe.context){
    input:=&sourceNoPermissionsTuple{n,c}
    if !s.matches(input.node,input.context){return nil,false}
    s.found=true
    result:=&sourceNoPermissionsTuple{input.node,input.context}
    return &sourceNoPermissionsTuple{result.node,result.context.replaceNode(result.node)},true
 }
 return &sourceNoPermissionsTuple{n,c},true
}
func(s *sourceNoPermissionsStrategy)visit(n Node,c *sourceNoPermissionsContext)(Node,bool){
 if c==nil||c.strategy!=s||!sourcePureFunctionNodeOwned(n)||s.active[n]{return nil,false}
 s.active[n]=true;defer delete(s.active,n)
 // Original Innermost changed-reference branch not taken: all
 // selected rules return the same node, noRecursion buffer empty.
 r,k:=s.rule(n,c.addAncestor(n));if !k||r.node!=n{return nil,false}
 // Original default recursionFunc lift None, all child rewrites and
 // repeated withChildren comparison use that retained context.
 return sourcePermissionSameChildren(n,func(child Node)(Node,bool){return s.visit(child,r.context)})
}
func sourceContractNoPermissions(n Exp)(bool,bool){
 s:=&sourceNoPermissionsStrategy{active:make(map[Node]bool)}
 // Actual PartialContextA default Seq() canonical Nil then bound context.
 c:=&sourceNoPermissionsContext{ancestors:sourcewriterlist.Nil[Node](),strategy:s}
 out,k:=s.visit(n,c);if !k||out!=n{return false,false}
 // Original execute root unchanged so no initProperties; the
 // termination plugin exception is applied only after full traversal.
 if _,extension:=n.(ExtensionExp);extension{return true,true}
 return !s.found,true
}
