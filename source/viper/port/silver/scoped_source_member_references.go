// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Nodes.scala memberReferencingNodes and referencedMembers.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
func sourceReferenceMemberKnown(m Member)bool{
    switch x:=m.(type){case *Method:return sourceMethodGraphKeyKnown(x);case *Function:return sourceFunctionGraphKeyKnown(x);case *Predicate:return sourceChopperPredicateKnown(x);default:return false}
}
func sourceReferenceMemberHash(m Member)(uint32,bool){
    switch x:=m.(type){case *Method:return sourceMethodGraphHash(x);case *Function:return sourceFunctionGraphHash(x);case *Predicate:return sourceChopperPredicateHash(x);default:return 0,false}
}
func sourceReferenceMemberSame(a,b Member)(bool,bool){return a==b,sourceReferenceMemberKnown(a)&&sourceReferenceMemberKnown(b)}
func sourceReferenceMemberEqual(a,b Member)(bool,bool){
    if !sourceReferenceMemberKnown(a)||!sourceReferenceMemberKnown(b){return false,false}
    switch x:=a.(type){
    case *Method:y,k:=b.(*Method);if !k{return false,true};return sourceMethodGraphEqual(x,y)
    case *Function:y,k:=b.(*Function);if !k{return false,true};return sourceFunctionGraphEqual(x,y)
    case *Predicate:y,k:=b.(*Predicate);if !k{return false,true};return sourceChopperPredicateEqual(x,y)
    default:return false,false
    }
}
func sourceReferenceMemberOps()(*scalachamp.Ops[Member],bool){return scalachamp.NewOps(sourceReferenceMemberHash,sourceReferenceMemberEqual,sourceReferenceMemberSame)}
func sourceMemberReferencingNodes(root Node)(sourcewriterlist.List[Node],bool){
    return sourcewriterlist.BuildAppendOnlyListBuffer(func(add func(Node)bool)bool{
        return sourceProgramPreorder(root,func(n Node)bool{
            switch n.(type){case *MethodCall,*FuncApp,*Unfolding,*Unfold,*Fold:default:return true}
            switch n.(type){case *MethodCall,*FuncApp,*Unfolding,*Unfold,*Fold:return add(n)}
            return true
        },make(map[Node]bool))
    })
}
func sourceReferencePredicateName(acc *PredicateAccessPredicate)(string,bool){
    if !sourcePureFunctionNodeOwned(acc){return "",false}
    a,k:=acc.Loc().(*PredicateAccess);if !k{return "",false}
    return ScopedSourceSiliconSnapshotPredicateName(a)
}
func sourceReferencedMembers(root Node,p *Program)(sourcewriterlist.List[Member],bool){
    var no sourcewriterlist.List[Member]
    if _,k:=ScopedSourceProgramFieldsOf(p);!k{return no,false}
    nodes,k:=sourceMemberReferencingNodes(root);if !k{return no,false}
    values,k:=sourcewriterlist.MapQualified(nodes,func(n Node)(Member,bool){
        switch x:=n.(type){
        case *MethodCall:
            name:=x.MethodName();p.MethodsByName();v:=sourceProgramNameGet(&p.sourceProgram.methodsNames,name);if v.IsEmpty(){return nil,false};member:=v.Get();return member,sourceMethodGraphKeyKnown(member)
        case *FuncApp:
            name:=x.Funcname();p.FunctionsByName();v:=sourceProgramNameGet(&p.sourceProgram.functionsNames,name);if v.IsEmpty(){return nil,false};member:=v.Get();return member,sourceFunctionGraphKeyKnown(member)
        case *Unfolding: return sourceReferencePredicateMember(p,x.Acc())
        case *Unfold: return sourceReferencePredicateMember(p,x.Acc())
        case *Fold: return sourceReferencePredicateMember(p,x.Acc())
        default:return nil,false
        }
    });if !k{return no,false}
    // Original full map before independent strict distinct builder,
    // mutable.HashSet.empty and actual List iterator.
    return sourcewriterlist.DistinctIteratorQualified(values,func()(func(Member)(bool,bool),bool){
        ops,k:=sourceReferenceMemberOps();if !k{return nil,false}
        seen,k:=scalachamp.NewSourceDistinctSet(ops);if !k{return nil,false};return seen.Add,true
    })
}
func sourceReferencePredicateMember(p *Program,acc *PredicateAccessPredicate)(Member,bool){
    name,k:=sourceReferencePredicateName(acc);if !k{return nil,false}
    v,k:=ScopedSourceSiliconSnapshotFindPredicate(p,name);return v,k&&sourceChopperPredicateKnown(v)
}
