// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala799–818 selected inverse named-member regions.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
func sourceChopperSetCollect[B any](src scalachamp.Set[Vertex],ops *scalachamp.Ops[B],f func(Vertex)(B,bool,bool))(scalachamp.Set[B],bool){
 var no scalachamp.Set[B];if !src.Valid()||f==nil{return no,false}
 // EmptySet (unlike Set1–4 and HashSet) inherits generic View.Collect.
 // View.Collect knownSize=-1, then actual Set.from builder, followed
 // by Iterator.collect's initial Seek→Empty transition; no PF calls.
 if src.Factory()==scalachamp.SetFactory&&src.Len()==0{
    view:=&struct{source scalachamp.Set[Vertex];rule func(Vertex)(B,bool,bool)}{src,f}
    out,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return no,false}
    underlying,k:=scalachamp.NewSourceSetIterator(view.source);if !k{return no,false}
    iterator:=&struct{source *scalachamp.SourceSetIterator[Vertex];status int}{underlying,0}
    more,k:=iterator.source.HasNext();if !k||more{return no,false};iterator.status=-1
    return out.Result(),true
 }
 out,k:=scalachamp.NewBuilder(ops,src.Factory());if !k{return no,false}
 // StrictOptimizedIterableOps.collect original single applyOrElse
 // per entry, marker no-match vs actual admitted mapped value.
 it,k:=scalachamp.NewSourceSetIterator(src);if !k{return no,false}
 for{more,k:=it.HasNext();if !k{return no,false};if !more{break};a,k:=it.Next();if !k||!sourceChopperVertexKnown(a){return no,false};v,matched,k:=f(a);if !k||matched&&!out.Add(v){return no,false}};return out.Result(),true
}
func sourceChopperSetExists[A any](src scalachamp.Set[A],f func(A)(bool,bool))(bool,bool){
 if !src.Valid()||f==nil{return false,false}
 if src.Factory()==scalachamp.SetFactory{
    found,known:=false,true;src.Each(func(a A)bool{found,known=f(a);return known&&!found});return found,known
 }
 // HashSet inherited Iterator.exists, not filterImpl traversal.
 it,k:=scalachamp.NewSourceSetIterator(src);if !k{return false,false}
 for{more,k:=it.HasNext();if !k{return false,false};if !more{return false,true};a,k:=it.Next();if !k{return false,false};yes,k:=f(a);if !k||yes{return yes,k}}
}
func sourceChopperNamedListExists[A sourceNamedProgramMember](list sourcewriterlist.List[A],name func()string)(bool,bool){
 if !list.Known(){return false,false};for rest:=list;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){same,k:=SourceCauseStringEqual(sourcewriterlist.Head(rest).Name(),name());if !k||same{return same,k}};return false,true
}
func sourceChopperInverseMethods(t *sourceChopperInverseTables,vertices scalachamp.Set[Vertex])(sourcewriterlist.List[*Method],bool){
 var no sourcewriterlist.List[*Method]
 ops,k:=scalachamp.NewOps(sourceMethodGraphHash,sourceMethodGraphEqual,sourceMethodGraphSame);if !k{return no,false}
 ms,k:=sourceChopperSetCollect(vertices,ops,func(v Vertex)(*Method,bool,bool){x,k:=v.(*Vertices_Method);if !k{return nil,false,true};m,k:=t.methods.ApplyQualified(x.MethodName());return m,true,k&&sourceMethodGraphKeyKnown(m)});if !k{return no,false}
 stubs,k:=sourceChopperSetCollect(vertices,ops,func(v Vertex)(*Method,bool,bool){x,k:=v.(*MethodSpec);if !k{return nil,false,true};m,k:=t.methods.ApplyQualified(x.MethodName());if !k{return nil,true,false};s,k:=sourceChopperMethodStub(m);return s,true,k});if !k{return no,false}
 filtered,k:=stubs.Filter(func(stub *Method)(bool,bool){return sourceChopperSetExists(ms,func(m *Method)(bool,bool){return SourceCauseStringEqual(m.Name(),stub.Name())})},true);if !k{return no,false}
 merged,_,k:=scalachamp.Concat(ms,filtered);if !k{return no,false};return sourceChopperSetToList(merged)
}
func sourceChopperInverseFunctions(t *sourceChopperInverseTables,vertices scalachamp.Set[Vertex])(sourcewriterlist.List[*Function],bool){
 var no sourcewriterlist.List[*Function]
 ops,k:=scalachamp.NewOps(sourceFunctionGraphHash,sourceFunctionGraphEqual,sourceFunctionGraphSame);if !k{return no,false}
 set,k:=sourceChopperSetCollect(vertices,ops,func(v Vertex)(*Function,bool,bool){x,k:=v.(*Vertices_Function);if !k{return nil,false,true};f,k:=t.functions.ApplyQualified(x.FunctionName());return f,true,k&&sourceFunctionGraphKeyKnown(f)});if !k{return no,false}
 fs,k:=sourceChopperSetToList(set);if !k{return no,false}
 stubs,k:=sourceChopperSetCollect(vertices,ops,func(v Vertex)(*Function,bool,bool){x,k:=v.(*FunctionSpec);if !k{return nil,false,true};f,k:=t.functions.ApplyQualified(x.FunctionName());if !k{return nil,true,false};s,k:=sourceChopperFunctionStub(f);return s,true,k});if !k{return no,false}
 list,k:=sourceChopperSetToList(stubs);if !k{return no,false}
 filtered,k:=sourcewriterlist.FilterQualified(list,func(stub *Function)(bool,bool){yes,k:=sourceChopperNamedListExists(fs,stub.Name);return !yes,k});if !k{return no,false};return sourcewriterlist.Concat(fs,filtered),true
}
func sourceChopperPredicateKnown(p *Predicate)bool{if ScopedSourcePredicateMarked(p){_,k:=ScopedSourcePredicateFieldsOf(p);return k};o,k:=sourceParsedPredicateFields(p);return k&&!o.partial}
func sourceChopperPredicateHash(p *Predicate)(uint32,bool){if !sourceChopperPredicateKnown(p){return 0,false};return uint32(p.HashCode()),true}
func sourceChopperPredicateSame(a,b *Predicate)(bool,bool){return a==b,sourceChopperPredicateKnown(a)&&sourceChopperPredicateKnown(b)}
func sourceChopperPredicateEqual(a,b *Predicate)(bool,bool){if !sourceChopperPredicateKnown(a)||!sourceChopperPredicateKnown(b){return false,false};return sourceProgramScopeNodeEqual(a,b,make(map[sourceParsedNodePair]bool))}
func sourceChopperInversePredicates(t *sourceChopperInverseTables,vertices scalachamp.Set[Vertex])(sourcewriterlist.List[*Predicate],bool){
 var no sourcewriterlist.List[*Predicate]
 ops,k:=scalachamp.NewOps(sourceChopperPredicateHash,sourceChopperPredicateEqual,sourceChopperPredicateSame);if !k{return no,false}
 stubs,k:=sourceChopperSetCollect(vertices,ops,func(v Vertex)(*Predicate,bool,bool){x,k:=v.(*PredicateSig);if !k{return nil,false,true};p,k:=t.predicates.ApplyQualified(x.PredicateName());if !k{return nil,true,false};s,k:=sourceChopperPredicateStub(p);return s,true,k});if !k{return no,false}
 psigs,k:=sourceChopperSetToList(stubs);if !k{return no,false}
 set,k:=sourceChopperSetCollect(vertices,ops,func(v Vertex)(*Predicate,bool,bool){x,k:=v.(*PredicateBody);if !k{return nil,false,true};p,k:=t.predicates.ApplyQualified(x.PredicateName());return p,true,k&&sourceChopperPredicateKnown(p)});if !k{return no,false}
 bodies,k:=sourceChopperSetToList(set);if !k{return no,false}
 filtered,k:=sourcewriterlist.FilterQualified(psigs,func(sig *Predicate)(bool,bool){yes,k:=sourceChopperNamedListExists(bodies,sig.Name);return !yes,k});if !k{return no,false};return sourcewriterlist.Concat(bodies,filtered),true
}
func sourceChopperInverseFields(t *sourceChopperInverseTables,vertices scalachamp.Set[Vertex])(sourcewriterlist.List[*Field],bool){
 var no sourcewriterlist.List[*Field]
 ops,k:=scalachamp.NewOps(func(f *Field)(uint32,bool){if !sourcePureFunctionNodeOwned(f){return 0,false};return SourceFieldProductHash(f,SourceTypeHash)},func(a,b *Field)(bool,bool){if !sourcePureFunctionNodeOwned(a)||!sourcePureFunctionNodeOwned(b){return false,false};return SourceFieldProductEqual(a,b,SourceTypeEqual)},func(a,b *Field)(bool,bool){return a==b,sourcePureFunctionNodeOwned(a)&&sourcePureFunctionNodeOwned(b)});if !k{return no,false}
 selected,k:=sourceChopperSetCollect(vertices,ops,func(v Vertex)(*Field,bool,bool){x,k:=v.(*Vertices_Field);if !k{return nil,false,true};f,k:=t.fields.ApplyQualified(x.FieldName());return f,true,k&&sourcePureFunctionNodeOwned(f)});if !k{return no,false};return sourceChopperSetToList(selected)
}
