// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.scala392–414 collectDomainTypes.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceDomainCollectCompleteApp(x *DomainFuncApp,d *Domain,defaultType func()(Type,bool))(ScopedSourceDomainTypeMapN,bool){
    var no ScopedSourceDomainTypeMapN
    fields,_,k:=scopedSourceDomainFields(d);if !k{return no,false}
    // Original independent dfa.typVarMap per type variable; default
    // Program.defaultType is by-name only on absence.
    pairs,k:=sourceLibrarySeqMap(fields.TypVars,func(tv *TypeVar)(*ScopedSourceTypeBinding,bool){
        m,k:=sourceDomainGroundAppMapOf(x);if !k{return nil,false}
        lower,k:=m.values();if !k{return nil,false}
        value,k:=lower.GetOrElse(tv,func()(Type,bool){v,k:=defaultType();return v,k&&v==Int});if !k{return nil,false}
        pair:=NewScopedSourceTypeBinding(tv,value);return pair,pair.known()
    });if !k{return no,false}
    if pairs.list.Known()&&pairs.list.IsEmpty()||pairs.vector.Known()&&pairs.vector.Len()==0{
        empty,k:=scalachamp.EmptyMap(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return no,false};return sourceDomainTypeMapNResult(empty)
    }
    builder,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return no,false}
    it,k:=sourceOpenDomainSeqIterator(pairs);if !k{return no,false}
    for{more,k:=it.hasNext();if !k{return no,false};if !more{break};p,k:=it.next();if !k||!p.known()||!builder.Add(p.key,p.value){return no,false}}
    return sourceDomainTypeMapNResult(builder.Result())
}
func sourceDomainCollectTypes(n Node,p *Program,ops *scalachamp.Ops[Type],defaultType func()(Type,bool),active map[Node]bool)(scalachamp.Set[Type],bool){
    var no scalachamp.Set[Type]
    if n==nil||ops==nil||defaultType==nil||active[n]||!sourcePureFunctionNodeOwned(n){return no,false}
    if _,k:=ScopedSourceProgramFieldsOf(p);!k{return no,false}
    active[n]=true;defer delete(active,n)
    hits,k:=sourceDomainShallowCollect(n,func(node Node)(sourceoption.Option[scalachamp.Set[Type]],bool){
        none:=sourceoption.None[scalachamp.Set[Type]]()
        switch x:=node.(type){
        case Type:
            set,k:=sourceDomainDownClosure(x,false,ops,make(map[Type]bool));if !k{return none,false};return sourceoption.Some(set),true
        case *DomainFuncApp:
            args,_,k:=sourceProgramDomainActualArgs(x);if !k{return none,false}
            captured,k:=sourceDomainGroundAppMapOf(x);if !k{return none,false}
            d,k:=sourceDomainGroundFindDomain(p,x.DomainName());if !k{return none,false}
            completed,k:=sourceDomainCollectCompleteApp(x,d,defaultType);if !k{return none,false}
            dt,k:=sourceDomainGroundCompanionType(d,sourceDomainGroundAppMap{many:completed});if !k{return none,false}
            typ:=x.Typ()
            if !sourceDomainGroundTypeKnown(typ){return none,false}
            // Actual Set(typ,dt) before independent argument flatMap.
            builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k||!builder.Add(typ)||!builder.Add(dt){return none,false}
            set:=builder.Result()
            argsTypes,k:=sourceDomainSeqFlatMapSet(args,func(arg Exp)(scalachamp.Set[Type],bool){return sourceDomainCollectTypes(arg,p,ops,defaultType,active)});if !k{return none,false}
            set,k=sourceDomainSetAppendSeq(set,argsTypes);if !k{return none,false}
            values,k:=captured.values();if !k{return none,false}
            valueTypes,k:=sourceDomainMapValuesFlatMap(values,func(t Type)(scalachamp.Set[Type],bool){return sourceDomainCollectTypes(t,p,ops,defaultType,active)});if !k{return none,false}
            set,k=sourceDomainSetAppendSeq(set,SourceDomainSeqList(valueTypes));if !k{return none,false}
            return sourceoption.Some(set),true
        default:return none,true
        }
    });if !k{return no,false}
    // Original flatten completely before independent toSet factory.
    flat,k:=sourcewriterlist.FlatMapSetIteratorQualified(hits,func(s scalachamp.Set[Type])(scalachamp.Set[Type],bool){return s,s.Valid()});if !k{return no,false}
    if flat.IsEmpty(){return scalachamp.Empty(ops,scalachamp.SetFactory)}
    builder,k:=scalachamp.NewBuilder(ops,scalachamp.SetFactory);if !k{return no,false}
    it,k:=sourcewriterlist.NewSourceListIterator(flat);if !k{return no,false}
    for{more,k:=it.HasNext();if !k{return no,false};if !more{break};v,k:=it.Next();if !k||!builder.Add(v){return no,false}}
    return builder.Result(),true
}
