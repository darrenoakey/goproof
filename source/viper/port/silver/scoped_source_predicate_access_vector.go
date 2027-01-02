// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned DefaultPredicateEncoding.scala92–109, Expression.scala478–489.
// Actual selected Writer.sequence/receiver prepend Vector occurrence
// shares identical existing immutable Exp Vector law with FuncApp.
package silver

func ScopedSourceNewPredicateAccessVector(args ScopedSourceFuncAppVector,name string,pos Position,info Info,errT ErrorTrafo)(*PredicateAccess,bool){
    if !args.known(){return nil,false}
    access:=NewPredicateAccess(append([]Exp(nil),args.values...),name,pos,info,errT)
    access.sourcePredicateArgs=args
    return access,true
}
func ScopedSourcePredicateAccessVectorMarked(access *PredicateAccess)bool{
    return access!=nil&&(access.sourcePredicateArgs.id!=nil||access.sourcePredicateArgs.values!=nil||access.sourcePredicateArgs.lowerMarked)
}
func ScopedSourcePredicateAccessArgs(access *PredicateAccess)(ScopedSourceFuncAppVector,bool){
    if !scopedSourceGoCallFixedOwned(access)||sourcePredicateAccessListMarked(access)||!access.sourcePredicateArgs.known(){return ScopedSourceFuncAppVector{},false}
    vector:=access.sourcePredicateArgs
    if len(access.args2)!=len(vector.values){return ScopedSourceFuncAppVector{},false}
    for i,value:=range access.args2{
        if !scopedSourceGoCallFixedOwned(value)||value!=vector.values[i]{return ScopedSourceFuncAppVector{},false}
    }
    return vector,true
}

func ScopedSourcePredicateAccessLowerAdmitted(x *PredicateAccess)bool{
    args,known:=ScopedSourcePredicateAccessArgs(x)
    return known&&args.lowerMarked
}
