// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Pinned Silver Nodes.scala62–63 and Statement.scala155–160.
// Exact selected MethodCall and backassignment Seqn source subnodes.
package silver

import "gobra-direct/viper/deps/sourcewritervec"

// MethodCall(_,args,targets) => args ++ targets. Actual retained
// covariant Node views, no new map or source owner. Fitting concat
// preserves empty-side identity; wider unsupported source backing held.
func ScopedSourceMethodCallSubnodes(x *MethodCall)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    args,targets,known:=ScopedSourceMethodCallVectors(x)
    if !known{return no,false}
    a,known:=sourcewritervec.CovariantView[Exp,Node](args);if !known{return no,false}
    b,known:=sourcewritervec.CovariantView[*LocalVar,Node](targets);if !known{return no,false}
    return sourcewritervec.Concat(a,b)
}
// Seqn(ss,scopedDecls) => ss ++ scopedDecls.collect(LocalVarDecl).
// The actual explicit decl source is Nil; collect returns Nil with no
// callbacks and Vec.appendedAll retains the same ss occurrence.
func ScopedSourceMethodBackAssignmentSubnodes(x *Seqn)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    v,known:=ScopedSourceMethodBackAssignments(x)
    if !known{return sourcewritervec.SourceWriterEffectVector[Node]{},false}
    return sourcewritervec.CovariantView[Stmt,Node](v)
}
// Selected source traversal dispatcher. Marked-invalid remains a
// technical refusal; genuinely unmarked keeps prior native projection
// only where the caller already admitted that ordinary path.
func ScopedSourceMethodSiteSubnodes(n Node)([]Node,bool,bool){
    switch x:=n.(type){
    case *MethodCall:
        if !ScopedSourceMethodCallVectorsMarked(x){return nil,false,false}
        v,known:=ScopedSourceMethodCallSubnodes(x)
        if !known{return nil,true,false}
        return v.Values(),true,true
    case *Seqn:
        if ScopedSourceOutlineGeneratedLowerMarked(x){
            v,known:=ScopedSourceOutlineGeneratedLowerSubnodes(x);if !known{return nil,true,false}
            return v.Values(),true,true
        }
        if !ScopedSourceMethodBackAssignmentsMarked(x){return nil,false,false}
        v,known:=ScopedSourceMethodBackAssignmentSubnodes(x)
        if !known{return nil,true,false}
        return v.Values(),true,true
    default:return nil,false,false
    }
}
// Selected actual Seqn.scopedDecls lazy attribute: explicit Nil ++
// ss.flatMap(non-extension FieldAssign => Seq.empty) produces Nil.
// Demand the existing actual cache, never a substituted call or fake
// prior result. Owner and exact non-extension occurrence checked first.
func ScopedSourceMethodBackAssignmentDerivedDecls(x *Seqn)([]Declaration,bool){
    if _,known:=ScopedSourceMethodBackAssignments(x);!known{return nil,false}
    actual:=x.ScopedDecls()
    if len(actual)!=0{return nil,false}
    return actual,true
}
