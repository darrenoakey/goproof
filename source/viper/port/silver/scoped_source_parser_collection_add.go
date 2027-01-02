// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala803–824 actual generic same-name selected collection
// zippedArgs fold, exact failure index lookup/reconstruction.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceParserGenericArgIndex struct{pair *sourceParserTypePair;index int}
func sourceParserGenericArgPairEqual(a,b *sourceParserTypePair)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    same,known:=sourceParserSelectedTypeEqual(a.first,b.first);if !known||!same{return same,known}
    return sourceParserSelectedTypeEqual(a.second,b.second)
}
func sourceParserCollectionAdd(s PTypeSubstitution,gt1,gt2 PGenericType)(*sourceParserSubstitutionEither,bool){
    left,known:=sourceParserGenericArgs(gt1);if !known{return nil,false}
    right,known:=sourceParserGenericArgs(gt2);if !known{return nil,false}
    // Actual receiver gt1.typeArguments then gt2.typeArguments;
    // complete shorter zip fresh tuples before independent fold.
    zipped:=sourcewriterlist.ZipWith(left,right,func(a,b PType)*sourceParserTypePair{return &sourceParserTypePair{a,b}})
    current:=sourceParserSubstitutionRight(s)
    if !sourcewriterlist.Forall(zipped,func(p *sourceParserTypePair)bool{
        if current==nil||current.self!=current||(current.left==nil)==(current.right==nil){return false}
        if current.left!=nil{
            // Original case Left((aa,bb)) => Left((aa,bb)):
            // new pair and wrapper for every subsequent fold callback.
            current=sourceParserSubstitutionLeft(current.left.first,current.left.second)
            return true
        }
        result,known:=sourceParserSubstitutionAddSelected(current.right,p.first,p.second);if !known||result==nil||result.self!=result{return false}
        if (result.left==nil)==(result.right==nil){return false}
        if result.left==nil{current=result;return true}
        failure:=result.left
        // Actual full zippedArgs.zipWithIndex before separate find.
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
        // Actual both gt1.withTypeArguments, left then right,
        // then fresh failure pair/Left.
        a,known:=sourceParserGenericWithArgs(gt1,args.First());if !known{return false}
        b,known:=sourceParserGenericWithArgs(gt1,args.Second());if !known{return false}
        current=sourceParserSubstitutionLeft(a,b)
        return true
    }){return nil,false}
    return current,true
}
