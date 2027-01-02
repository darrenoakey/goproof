// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Gobra CallEncoding.scala24–47, ViperWriter.scala228–231;
// Scala 2.13.18 Iterable.scala789–793, Vector.scala351–412,
// Silver Expression.scala396–409, Rewritable.scala40–94.
package silver

import (
    "reflect"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourcewritervec"
)

// A selected source Vector0/Vector1 occurrence produced by the actual
// Writer.sequence result (unzip), Vector.prepended, or Vector.map. The
// ordinary FuncApp Args slice is NOT an occurrence witness. This owner
// is retained privately by the actual concrete source constructor only.
type ScopedSourceFuncAppVector struct{
    id *scopedSourceOutlineVectorId
    values []Exp
    lower sourcewritervec.SourceWriterEffectVector[Exp]
    lowerMarked bool
}

func(v ScopedSourceFuncAppVector)known()bool{
    if v.lowerMarked{
        if v.id!=nil||!v.lower.Known()||v.lower.Len()!=len(v.values)||len(v.values)>32{return false}
        for i,x:=range v.values{
            if !scopedSourceGoCallFixedOwned(x)||v.lower.At(i)!=x{return false}
        }
        return true
    }
    return v.id!=nil&&len(v.values)<=32&&((len(v.values)==0)==(v.id==scopedSourceOutlineVector0))
}

// This factory is exclusively for the selected actual Writer.sequence
// vector result (separate source call sites), not arbitrary []Exp from
// an existing AST field. Copy protects the source immutable projection.
func ScopedSourceFuncAppWriterVector(values []Exp)(ScopedSourceFuncAppVector,bool){
    if len(values)>32{return ScopedSourceFuncAppVector{},false}
    for _,value:=range values{
        if !scopedSourceGoCallFixedOwned(value){return ScopedSourceFuncAppVector{},false}
    }
    return ScopedSourceFuncAppVector{id:scopedSourceOutlineMappedId(len(values)),values:append([]Exp(nil),values...)},true
}

// Actual lower Writer.sequence result retained as the very same
// source cell, not inferred via the legacy native []Exp producer.
func ScopedSourceFuncAppFromWriterVector(v sourcewritervec.SourceWriterEffectVector[Exp])(ScopedSourceFuncAppVector,bool){
    if !v.Known()||v.Len()>32{return ScopedSourceFuncAppVector{},false}
    owner:=ScopedSourceFuncAppVector{lower:v,lowerMarked:true,values:v.Values()}
    if !owner.known(){return ScopedSourceFuncAppVector{},false}
    return owner,true
}

// Actual Vector0/Vector1 prepended selected branch. Source Vec32→Vec33
// is unsupported here; no falsely claimed Vector1 or host slice fallback.
func(v ScopedSourceFuncAppVector)Prepend(value Exp)(ScopedSourceFuncAppVector,bool){
    if !v.known()||len(v.values)>=32||!scopedSourceGoCallFixedOwned(value){return ScopedSourceFuncAppVector{},false}
    values:=make([]Exp,len(v.values)+1)
    values[0]=value
    copy(values[1:],v.values)
    if v.lowerMarked{
        // Original fitting prepended allocates the new actual lower
        // Vector occurrence once, not an independent legacy witness.
        result,known:=sourcewritervec.BuildFrom(v.lower,values)
        if !known{return ScopedSourceFuncAppVector{},false}
        return ScopedSourceFuncAppFromWriterVector(result)
    }
    return ScopedSourceFuncAppVector{id:scopedSourceOutlineMappedId(len(values)),values:values},true
}

// New selected source occurrence. The original immutable argument
// projection is copied separately into the ordinary translated field;
// no global identity registry or source witness for ordinary constructors.
func ScopedSourceNewFuncAppVector(name string,args ScopedSourceFuncAppVector,pos Position,info Info,typ Type,errT ErrorTrafo)(*FuncApp,bool){
    if !args.known(){return nil,false}
    app:=NewFuncApp(name,append([]Exp(nil),args.values...),pos,info,typ,errT)
    app.sourceCallArgs=args
    return app,true
}

// A marked source occurrence that lost qualification (including a
// copied native object carrying its original fields) must not fall
// back to the older genuinely unmarked CausedBy input path.
func ScopedSourceFuncAppVectorMarked(app *FuncApp)bool{
    return app!=nil&&(app.sourceCallArgs.id!=nil||app.sourceCallArgs.values!=nil||app.sourceCallArgs.lowerMarked)
}

func ScopedSourceFuncAppArgs(app *FuncApp)(ScopedSourceFuncAppVector,bool){
    if ScopedSourceFuncAppListMarked(app)||!scopedSourceGoCallFixedOwned(app)||!app.sourceCallArgs.known(){return ScopedSourceFuncAppVector{},false}
    vector:=app.sourceCallArgs
    if len(app.args)!=len(vector.values){return ScopedSourceFuncAppVector{},false}
    for i,value:=range app.args{
        if !scopedSourceGoCallFixedOwned(value)||value!=vector.values[i]{return ScopedSourceFuncAppVector{},false}
    }
    return vector,true
}

// Value hash and equality use actual selected source Vector semantics;
// identity is the retained witness, never pointer comparison of Go slices.
// Compute child hashes in source order; compare known lengths before
// each ordered child equality (same occurrence short-circuits).
func(v ScopedSourceFuncAppVector)Hash(hash func(Exp)(uint32,bool))(uint32,bool){
    if !v.known()||hash==nil{return 0,false}
    hashes:=make([]uint32,len(v.values))
    for i,value:=range v.values{
        h,known:=hash(value);if !known{return 0,false}
        hashes[i]=h
    }
    return scalavalue.ScalaStrictSeqValueHash(hashes),true
}
func(v ScopedSourceFuncAppVector)Equal(other ScopedSourceFuncAppVector,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !v.known()||!other.known(){return false,false}
    if v.lowerMarked&&other.lowerMarked{
        same,known:=sourcewritervec.Same(v.lower,other.lower)
        if !known||same{return same,known}
    }else if v.lowerMarked!=other.lowerMarked{
        // Separate prior and actual lower source identity models.
        // Canonical empty is common; do not guess mixed positive
        // reference identity or promote an unqualified occurrence.
        if len(v.values)==0&&len(other.values)==0{return true,true}
        return false,false
    }else if v.id==other.id{return true,true}
    if len(v.values)!=len(other.values){return false,true}
    if equal==nil{return false,false}
    for i,value:=range v.values{
        same,known:=equal(value,other.values[i])
        if !known||!same{return same,known}
    }
    return true,true
}

// Actual retained Vector.map with source callback in order. Vector0
// returns itself; nonempty Vector1 maps to a new source occurrence.
func(v ScopedSourceFuncAppVector)Map(f func(Exp)(Exp,bool))(ScopedSourceFuncAppVector,bool){
    if !v.known()||f==nil{return ScopedSourceFuncAppVector{},false}
    if len(v.values)==0{return v,true}
    if v.lowerMarked{
        result,known:=sourcewritervec.Map(v.lower,func(e Exp)(Exp,bool){
            mapped,known:=f(e)
            return mapped,known&&scopedSourceGoCallFixedOwned(mapped)
        })
        if !known{return ScopedSourceFuncAppVector{},false}
        return ScopedSourceFuncAppFromWriterVector(result)
    }
    values:=make([]Exp,len(v.values))
    for i,value:=range v.values{
        got,known:=f(value)
        if !known||!scopedSourceGoCallFixedOwned(got){return ScopedSourceFuncAppVector{},false}
        values[i]=got
    }
    return ScopedSourceFuncAppVector{id:scopedSourceOutlineMappedId(len(values)),values:values},true
}

// Pure scoped traversal admission of the retained immutable vector.
func(v ScopedSourceFuncAppVector)Each(f func(Exp)bool)bool{
    if !v.known()||f==nil{return false}
    for _,value:=range v.values{if !f(value){return false}}
    return true
}

// Actual FuncApp first-list name then argument vector. The source type
// belongs to the second constructor list and does not enter value identity.
func ScopedSourceFuncAppHash(app *FuncApp,hash func(Exp)(uint32,bool))(uint32,bool){
    if ScopedSourceFuncAppListMarked(app){return sourceFuncAppListHash(app,hash)}
    if !scopedSourceGoCallFixedOwned(app)||hash==nil{return 0,false}
    name,known:=scalavalue.ScalaUTF16StringHash(app.Funcname())
    if !known{return 0,false}
    args,known:=ScopedSourceFuncAppArgs(app);if !known{return 0,false}
    h,known:=args.Hash(hash);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("FuncApp",name,h)
}
func ScopedSourceFuncAppEqual(a,b *FuncApp,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if ScopedSourceFuncAppListMarked(a)||ScopedSourceFuncAppListMarked(b){return sourceFuncAppListEqual(a,b,equal)}
    if !scopedSourceGoCallFixedOwned(a)||!scopedSourceGoCallFixedOwned(b){return false,false}
    if a==b{
        if ScopedSourceFuncAppVectorMarked(a){if _,known:=ScopedSourceFuncAppArgs(a);!known{return false,false}}
        return true,true
    }
    same,known:=SourceCauseStringEqual(a.Funcname(),b.Funcname())
    if !known||!same{return same,known}
    av,known:=ScopedSourceFuncAppArgs(a);if !known{return false,false}
    bv,known:=ScopedSourceFuncAppArgs(b);if !known{return false,false}
    return av.Equal(bv,equal)
}

// The actual retained ProductElements slot is the constructor's native
// projection of the already witnessed source Vector. Backing-slice
// agreement is only correspondence to this owner, not a source ID.
func scopedSourceFuncAppVectorSlot(app *FuncApp,slot any)(ScopedSourceFuncAppVector,bool){
    raw,ok:=slot.([]Exp)
    if !ok||!app.sourceCallArgs.known()||len(raw)!=len(app.args)||len(raw)!=len(app.sourceCallArgs.values){return ScopedSourceFuncAppVector{},false}
    if reflect.ValueOf(raw).Pointer()!=reflect.ValueOf(app.args).Pointer(){return ScopedSourceFuncAppVector{},false}
    return app.sourceCallArgs,true
}

// Read the actual first-list lazy product before mapping its source
// string (unchanged by ClassTag[Exp]) and retained Vector. The initial
// admission/reader validates native projection correspondence.
func ScopedSourceFuncAppReadChildren(app *FuncApp)(string,ScopedSourceFuncAppVector,bool){
    if !scopedSourceGoCallFixedOwned(app){return "",ScopedSourceFuncAppVector{},false}
    children:=app.Children()
    if len(children)!=2{return "",ScopedSourceFuncAppVector{},false}
    name,ok:=children[0].(string)
    if !ok||name!=app.Funcname(){return "",ScopedSourceFuncAppVector{},false}
    retained,known:=scopedSourceFuncAppVectorSlot(app,children[1])
    if !known{return "",ScopedSourceFuncAppVector{},false}
    _,known=ScopedSourceFuncAppArgs(app)
    return name,retained,known
}

// Actual withChildren re-read. First-list equality is short-circuiting:
// never access slot 1 or its payload before the original name comparison.
func ScopedSourceFuncAppChildrenEqual(app *FuncApp,name string,mapped ScopedSourceFuncAppVector,equal func(Exp,Exp)(bool,bool))(bool,bool){
    if !scopedSourceGoCallFixedOwned(app){return false,false}
    originals:=app.Children()
    if len(originals)!=2{return false,false}
    oldName,ok:=originals[0].(string)
    if !ok{return false,false}
    same,known:=SourceCauseStringEqual(oldName,name)
    if !same||!known{return same,known}
    original,known:=scopedSourceFuncAppVectorSlot(app,originals[1])
    if !known{return false,false}
    return original.Equal(mapped,equal)
}

// Actual Rewritable special FuncApp constructor metadata second-list:
// pos, info, typ, errT. Resolve existing typed mirror before reading
// these fields and bind the mapped Vector occurrence to the actual result.
func ScopedSourceRebuildFuncApp(app *FuncApp,name string,mapped ScopedSourceFuncAppVector)(*FuncApp,bool){
    if !scopedSourceGoCallFixedOwned(app)||!mapped.known(){return nil,false}
    constructor:=RewritableObj.primaryConstructors(app)
    first:=[]any{name,append([]Exp(nil),mapped.values...)}
    pos,info,typ,trafo:=app.Pos(),app.Info(),app.Typ(),app.ErrT()
    for _,value:=range []any{pos,info,typ,trafo}{
        if value==nil{return nil,false}
        v:=reflect.ValueOf(value)
        if v.Kind()==reflect.Pointer&&v.IsNil(){return nil,false}
    }
    result,ok:=constructor(append(first,pos,info,typ,trafo)).(*FuncApp)
    if !ok||!scopedSourceGoCallFixedOwned(result){return nil,false}
    if _,extra:=any(result).(HasExtraVars);extra{return nil,false}
    result.sourceCallArgs=mapped
    _,known:=ScopedSourceFuncAppArgs(result)
    return result,known
}

// Actual Nodes.FuncApp args followed by the independent Typed
// singleton List. Only the actual lower source Writer Vector can
// flow into this selected retained Node Vector operation.
func ScopedSourceLowerFuncAppSubnodes(x *FuncApp)(sourcewritervec.SourceWriterEffectVector[Node],bool){
    var no sourcewritervec.SourceWriterEffectVector[Node]
    args,known:=ScopedSourceFuncAppArgs(x)
    if !known||!args.lowerMarked{return no,false}
    nodes,known:=sourcewritervec.CovariantView[Exp,Node](args.lower)
    if !known{return no,false}
    typ:=x.Typ()
    if !sourcePureFunctionNodeOwned(typ){return no,false}
    list:=sourceTriggerListCons[Node](typ,nil)
    return sourcewritervec.AppendIterableResult(nodes,sourceTriggerListValues(list))
}
