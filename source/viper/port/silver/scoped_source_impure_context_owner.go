// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Strategy.scala699–708,768,791–813 actual selected List ContextC.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceAssumeContextStrategy struct{
 context *sourceAssumeResourceContext
 owner *ImpureAssumeRewriterT
 state *sourceImpureAssumeState
 program *Program
 simplify func(Exp)(Exp,bool)
 active map[Node]bool
}
type sourceAssumeContext struct{
 ancestors sourcewriterlist.List[Node]
 condition Exp
 strategy *sourceAssumeContextStrategy
 parent sourceoption.Option[Node] // original lazy parentOption
}
func sourceNewAssumeContext(ancestors sourcewriterlist.List[Node],condition Exp,strategy *sourceAssumeContextStrategy)*sourceAssumeContext{
 return &sourceAssumeContext{ancestors:ancestors,condition:condition,strategy:strategy}
}
func(c *sourceAssumeContext)addAncestor(n Node)*sourceAssumeContext{
 // Actual ancestorList ++ Seq(n) independent fresh singleton.
 return sourceNewAssumeContext(sourcewriterlist.Concat(c.ancestors,sourcewriterlist.Literal(n)),c.condition,c.strategy)
}
func(c *sourceAssumeContext)replaceNode(n Node)*sourceAssumeContext{
 without:=sourcewriterlist.DropRightOne(c.ancestors)
 return sourceNewAssumeContext(sourcewriterlist.Concat(without,sourcewriterlist.Literal(n)),c.condition,c.strategy)
}
func(c *sourceAssumeContext)updateContext(condition Exp)*sourceAssumeContext{
 return sourceNewAssumeContext(c.ancestors,condition,c.strategy)
}
func(c *sourceAssumeContext)parentOption()(sourceoption.Option[Node],bool){
 var no sourceoption.Option[Node]
 if c==nil||!c.ancestors.Known(){return no,false}
 if !c.parent.Known(){
    // Original lazy ancestorList.dropRight(1).lastOption.
    c.parent=sourcewriterlist.LastOption(sourcewriterlist.DropRightOne(c.ancestors))
 }
 return c.parent,true
}
