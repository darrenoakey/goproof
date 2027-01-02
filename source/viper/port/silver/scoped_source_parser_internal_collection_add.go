// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala705–706/803–824 actual generic same-name selected
// collection fold with internal default S, recursive m.add(...,this).
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceParserInternalCollectionAdd(s *PTypeSubstitutionInternal,gt1,gt2 PGenericType)(*sourceParserInternalEither,bool){
    left,known:=sourceParserGenericArgs(gt1);if !known{return nil,false}
    right,known:=sourceParserGenericArgs(gt2);if !known{return nil,false}
    zipped:=sourcewriterlist.ZipWith(left,right,func(a,b PType)*sourceParserTypePair{return &sourceParserTypePair{a,b}})
    current:=sourceParserInternalRight(s)
    if !sourcewriterlist.Forall(zipped,func(p *sourceParserTypePair)bool{
        if current==nil||current.self!=current||(current.left==nil)==(current.right==nil){return false}
        if current.left!=nil{
            current=sourceParserInternalLeft(&sourceParserTypePair{current.left.first,current.left.second})
            return true
        }
        // Actual recursive add on current internal right accumulator.
        result,known:=sourceParserInternalAdd(current.right,p.first,p.second);if !known||result==nil||result.self!=result{return false}
        if (result.left==nil)==(result.right==nil){return false}
        if result.left==nil{current=result;return true}
        failure:=result.left
        index:=0
        all:=sourcewriterlist.Map(zipped,func(v *sourceParserTypePair)*sourceParserGenericArgIndex{
            p:=&sourceParserGenericArgIndex{v,index};index++;return p
        })
        found,known:=sourcewriterlist.FindQualified(all,func(v *sourceParserGenericArgIndex)(bool,bool){
            return sourceParserGenericArgPairEqual(v.pair,failure)
        });if !known{return false}
        if found.IsEmpty(){current=result;return true}
        newArgs,known:=sourcewriterlist.Updated(zipped,found.Get().index,failure);if !known{return false}
        args:=sourcewriterlist.Unzip(newArgs,func(v *sourceParserTypePair)(PType,PType){return v.first,v.second})
        a,known:=sourceParserGenericWithArgs(gt1,args.First());if !known{return false}
        b,known:=sourceParserGenericWithArgs(gt1,args.Second());if !known{return false}
        current=sourceParserInternalLeft(&sourceParserTypePair{a,b})
        return true
    }){return nil,false}
    return current,true
}
