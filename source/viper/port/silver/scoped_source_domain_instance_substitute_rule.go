// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2026 ETH Zurich.
// Original DomainInstances.scala312–328 substitute selected PF.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
func sourceDomainInstanceSubstituteProbe(n Node) (bool,bool){
    if !sourcePureFunctionNodeOwned(n){return false,false}
    switch x:=n.(type){
    case *DomainFuncApp:
        _,_,k:=sourceProgramDomainActualArgs(x);if !k{return false,false}
        _,k=sourceDomainGroundAppMapOf(x);return k,k
    case *LocalVar:
        _=x.Name();return true,true
    case Type:return true,sourceDomainGroundTypeKnown(x)
    default:return false,true
    }
}
func sourceDomainInstanceBindingList(m scalachamp.Map[*TypeVar,Type])(sourcewriterlist.List[*scalachamp.SourceMapPair[*TypeVar,Type]],bool){
    var no sourcewriterlist.List[*scalachamp.SourceMapPair[*TypeVar,Type]]
    if !m.Valid(){return no,false}
    // Actual Map.toSeq -> immutable Seq.from/List.from; knownSize
    // zero before iterator, positive retained tuple iterator.
    if m.Len()==0{return sourcewriterlist.Nil[*scalachamp.SourceMapPair[*TypeVar,Type]](),true}
    it,k:=scalachamp.NewSourceMapPairIterator(m);if !k{return no,false}
    return sourcewriterlist.FromIteratorQualified(func()(*scalachamp.SourceMapPair[*TypeVar,Type],bool,bool){more,k:=it.HasNext();if !k||!more{return nil,false,k};p,k:=it.Next();return p,k,k})
}
func sourceDomainInstanceSubstituteApply(n Node,s sourceTypeSubstitution,p *Program,recur func(Node)(Node,bool))(Node,bool){
    if !sourcePureFunctionNodeOwned(n)||!s.known()||recur==nil{return nil,false}
    if _,k:=ScopedSourceProgramFieldsOf(p);!k{return nil,false}
    switch x:=n.(type){
    case *DomainFuncApp:
        // Actual extractor captures args/typVarMap before body; wildcard first
        // does not demand funcname getter.
        args,_,k:=sourceProgramDomainActualArgs(x);if !k{return nil,false}
        captured,k:=sourceDomainGroundAppMapOf(x);if !k{return nil,false}
        lower,k:=captured.values();if !k{return nil,false}
        bindings,k:=sourceDomainInstanceBindingList(lower);if !k{return nil,false}
        // Complete List.map fresh pairs before independent toMap.
        mapped,k:=sourcewriterlist.MapQualified(bindings,func(pair *scalachamp.SourceMapPair[*TypeVar,Type])(*ScopedSourceTypeBinding,bool){
            if pair==nil||!sourceDomainTypeKeyKnown(pair.Key){return nil,false}
            value,k:=recur(pair.Value);if !k{return nil,false};typ,k:=value.(Type);if !k||!sourceDomainGroundTypeKnown(typ){return nil,false}
            b:=NewScopedSourceTypeBinding(pair.Key,typ);return b,b.known()
        });if !k{return nil,false}
        var completed scalachamp.Map[*TypeVar,Type]
        if mapped.IsEmpty(){completed,k=scalachamp.EmptyMap(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return nil,false}}else{
            b,k:=scalachamp.NewMapBuilder(sourceDomainTypeMapNOps,scalachamp.SmallMapFactory);if !k{return nil,false}
            it,k:=sourcewriterlist.NewSourceListIterator(mapped);if !k{return nil,false}
            for{more,k:=it.HasNext();if !k{return nil,false};if !more{break};pair,k:=it.Next();if !k||!pair.known()||!b.Add(pair.key,pair.value){return nil,false}}
            completed=b.Result()
        }
        types,k:=sourceDomainTypeMapNResult(completed);if !k{return nil,false}
        argss,k:=sourceLibrarySeqMap(args,func(e Exp)(Exp,bool){v,k:=recur(e);if !k{return nil,false};actual,k:=v.(Exp);return actual,k&&sourcePureFunctionNodeOwned(actual)});if !k{return nil,false}
        // Original dfa.func returns fresh closure, then apply to p,
        // independent pos/info and omitted errT default NoTrafos.
        get:=sourceDomainGroundFunctionRef(x);f,k:=get(p);if !k{return nil,false}
        result,k:=ScopedSourceDomainAppMapNApply(f,argss,types,x.Pos(),x.Info(),NoTrafos);return result,k
    case *LocalVar:
        name:=x.Name() // wildcard second primary field is not demanded
        value,k:=recur(x.Typ());if !k{return nil,false};typ,k:=value.(Type);if !k||!sourceDomainGroundTypeKnown(typ){return nil,false}
        result:=NewLocalVar(name,typ,x.Pos(),x.Info(),NoTrafos)
        return result,sourcePureFunctionNodeOwned(result)
    case Type:
        result,k:=sourceScopedTypeSubstitute(x,s);return result,k
    default:return nil,false
    }
}
