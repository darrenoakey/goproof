// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original QuantifiedPermissions.scala124–163 collectInDependencies.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scalachamp")
type sourceQuantifiedDependencyQueue struct{self *sourceQuantifiedDependencyQueue;ring *sourceParserDeque[Member]}
func sourceNewQuantifiedDependencyQueue()(*sourceQuantifiedDependencyQueue,bool){
    // Queue.apply empty varargs -> Queue.from -> empty(new Queue,
    // ArrayDeque.DefaultInitialSize) then addAll canonical Nil.
    q:=&sourceQuantifiedDependencyQueue{ring:sourceNewParserDeque[Member]()};q.self=q
    return q,q.addAll(sourcewriterlist.Nil[Member]())
}
func(q *sourceQuantifiedDependencyQueue)known()bool{return q!=nil&&q.self==q&&q.ring.known()}
func(q *sourceQuantifiedDependencyQueue)addOne(v Member)bool{return q.known()&&sourceReferenceMemberKnown(v)&&q.ring.append(v)}
func(q *sourceQuantifiedDependencyQueue)addAll(v sourcewriterlist.List[Member])bool{
    if !q.known()||!v.Known(){return false}
    // Actual List.knownSize zero for Nil, -1 otherwise; both use
    // ArrayDeque.addAll's generic iterator.foreach(+=) branch.
    it,k:=sourcewriterlist.NewSourceListIterator(v);if !k{return false}
    for{more,k:=it.HasNext();if !k{return false};if !more{return true};m,k:=it.Next();if !k||!q.addOne(m){return false}}
}
func(q *sourceQuantifiedDependencyQueue)dequeue()(Member,bool){
    if !q.known()||q.ring.start==q.ring.end{return nil,false}
    // Original removeHead(false) obtains element, clears old slot,
    // advances ring start, no shrink.
    r:=q.ring;m:=r.array[r.start];r.array[r.start]=nil;r.start=(r.start+1)&(len(r.array)-1)
    return m,sourceReferenceMemberKnown(m)
}
func sourceQuantifiedRelevantNodes(current,root Member)(SourceDomainSeq[Node],bool){
    var no SourceDomainSeq[Node]
    switch m:=current.(type){
    case *Method:
        same,k:=sourceReferenceMemberEqual(m,root);if !k{return no,false}
        if !same{f,k:=sourceTerminationMethodContractsOf(m);if !k{return no,false};v,k:=sourceDomainConcat(f.pres,f.posts);if !k{return no,false};return sourceDomainCovariant[Exp,Node](v)}
    case *Function:
        // Selected actual Function extractor primary fields are
        // retained, including pres/posts before independent guard.
        f,k:=sourceFunctionContractFieldsOf(m);if !k{return no,false}
        same,k:=sourceReferenceMemberEqual(m,root);if !k{return no,false}
        if !same{v,k:=sourceDomainConcat(f.pres,f.posts);if !k{return no,false};return sourceDomainCovariant[Exp,Node](v)}
    }
    return SourceDomainSeqList(sourcewriterlist.Cons[Node](current,sourcewriterlist.Nil[Node]())),true
}
func sourceQuantifiedDependencyForeach(root Member,collect func(Node)bool,program *Program)bool{
    if !sourceReferenceMemberKnown(root)||collect==nil{return false}
    if _,k:=ScopedSourceProgramFieldsOf(program);!k{return false}
    ops,k:=sourceReferenceMemberOps();if !k{return false}
    // Original mutable.Set.apply empty -> HashSet.from with knownSize0.
    visited,k:=scalachamp.NewSourceListMutableSet(0,func()(Member,bool,bool){return nil,false,true},ops);if !k{return false}
    toVisit,k:=sourceNewQuantifiedDependencyQueue();if !k||!toVisit.addOne(root){return false}
    first,k:=sourceReferencedMembers(root,program);if !k||!toVisit.addAll(first){return false}
    for toVisit.ring.start!=toVisit.ring.end{
        current,k:=toVisit.dequeue();if !k{return false}
        relevant,k:=sourceQuantifiedRelevantNodes(current,root);if !k||!relevant.known(){return false}
        // Actual visited.addOne: no duplicate skip on the dequeued
        // current member, only the later contains guard on new edges.
        if _,k:=visited.Add(current);!k{return false}
        each:=func(n Node)bool{
            if !collect(n){return false}
            refs,k:=sourceReferencedMembers(n,program);if !k{return false}
            return sourcewriterlist.Forall(refs,func(m Member)bool{
                included,k:=visited.Contains(m);return k&&(included||toVisit.addOne(m))
            })
        }
        if relevant.list.Known(){if !sourcewriterlist.Forall(relevant.list,each){return false}}else{for i:=0;i<relevant.vector.Len();i++{if !each(relevant.vector.At(i)){return false}}}
    }
    return true
}
