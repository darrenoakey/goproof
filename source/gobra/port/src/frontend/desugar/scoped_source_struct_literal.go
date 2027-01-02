// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra Desugar.scala3244–3251,3296–3330 and selected Scala immutable Map
// builder/application and Vector zip/map source laws.
// Source-only selected StructT.fields source vector. ADT fields have a
// separate unqualified native producer; no generic signature admission.
package desugar

import(
    "unicode/utf8"
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
)

type sourceStructLiteralField struct{name string;typ in.Type}
func(d *desugarer)sourceStructLiteralSignature(fields in.SourceStructFieldsVector)sourceLiteralDVector[*sourceStructLiteralField]{
    result:=make([]*sourceStructLiteralField,0,fields.Len())
    if !fields.Each(func(f *in.Field)bool{
        if f==nil{panic(scopedLoweringAttributionUnavailable{stage:"source struct literal field"})}
        name:=d.nm.inverse(f.Name)
        result=append(result,&sourceStructLiteralField{name:name,typ:f.Typ})
        return true
    }){panic(scopedLoweringAttributionUnavailable{stage:"source struct signature map"})}
    return sourceLiteralDVectorFromMap(result)
}
func sourceStructLiteralStringKeys()*scalachamp.Ops[string]{
    ops,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){return a==b,utf8.ValidString(a)&&utf8.ValidString(b)},
        func(a,b string)(bool,bool){return false,false})
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual struct literal source String keys"})}
    return ops
}
// Source toMap selected builder and apply/contains only. Native String
// value known; source reference identity is explicitly not fabricated.
func sourceStructLiteralMap[V any](entries sourceLiteralDVector[*struct{name string;value V}])scalachamp.Map[string,V]{
    ops,known:=scalachamp.NewMapOps(sourceStructLiteralStringKeys(),func(a,b V)(bool,bool){return false,false})
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual struct literal Map ops"})}
    builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual struct literal Map builder"})}
    for _,entry:=range entries.values(){if !builder.Add(entry.name,entry.value){panic(scopedLoweringAttributionUnavailable{stage:"actual struct literal Map add"})}}
    return builder.Result()
}
func sourceStructLiteralMapApply[V any](m scalachamp.Map[string,V],name string)V{
    v,found,known:=m.Get(name)
    if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual struct literal Map.apply"})}
    if !found{panic(rt.NewNoSuchElementException("key not found: "+name))}
    // Actual Map.apply's selected Some projection.
    return ast.NewSourceAstSome(v).Get()
}
func(d *desugarer)sourceStructLitLikeArguments(ctx *functionContext,ti info.TypeInfo,lit *ast.PLiteralValue,signature sourceLiteralDVector[*sourceStructLiteralField])w[sourceLiteralDVector[in.Expr]]{
    src:=d.meta(lit,ti)
    fields:=signature.values()
    checkedElems:=lit.Elems
    convert:=func(e ast.PCompositeVal,typ in.Type)w[in.Expr]{
        return mapW(d.compositeValueForType(ctx,ti,e,typ),func(v in.Expr)in.Expr{return d.implicitConversion(v.GetTyp(),typ,v)})
    }
    hasUnkeyed:=false
    for i:=0;i<checkedElems.Len();i++{if checkedElems.At(i).Key.IsEmpty(){hasUnkeyed=true;break}}
    var wArgs sourceLiteralDVector[w[in.Expr]]
    if hasUnkeyed{
        // Original shorter signature.zip(lit.elems) completes before map.
        elems:=lit.Elems
        type pair struct{field *sourceStructLiteralField;elem *ast.PKeyedElement}
        pairs:=make([]*pair,min(len(fields),elems.Len()))
        for i:=range pairs{pairs[i]=&pair{fields[i],elems.At(i)}}
        zipped:=sourceLiteralDVectorFromMap(pairs)
        items:=make([]w[in.Expr],len(pairs))
        for i,p:=range zipped.values(){items[i]=convert(p.elem.Exp,p.field.typ)}
        wArgs=sourceLiteralDVectorFromMap(items)
    }else{
        // Original signature itself is Vector[Tuple2(String,Type)];
        // use its retained members as the selected builder input.
        types,known:=scalachamp.NewMapOps(sourceStructLiteralStringKeys(),func(a,b in.Type)(bool,bool){return false,false})
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual struct signature Map ops"})}
        builder,known:=scalachamp.NewMapBuilder(types,scalachamp.SmallMapFactory)
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual struct signature Map builder"})}
        for _,f:=range fields{if !builder.Add(f.name,f.typ){panic(scopedLoweringAttributionUnavailable{stage:"actual struct signature Map add"})}}
        typeMap:=builder.Result()
        elems:=lit.Elems
        type entry=struct{name string;value w[in.Expr]}
        entries:=make([]*entry,elems.Len())
        for i:=range entries{
            e:=elems.At(i)
            key,value:=e.Key,e.Exp
            if key.IsEmpty(){panic(violationf("expected identifier as a key"))}
            k,ok:=key.Get().(*ast.PIdentifierKey)
            if !ok{panic(violationf("expected identifier as a key"))}
            id:=k.Id
            fieldType:=sourceStructLiteralMapApply(typeMap,id.Name)
            // Original wv is constructed before the second key.name
            // demand and the implicit conversion Writer.map.
            wv:=d.compositeValueForType(ctx,ti,value,fieldType)
            name:=id.Name
            mapped:=mapW(wv,func(v in.Expr)in.Expr{return d.implicitConversion(v.GetTyp(),fieldType,v)})
            entries[i]=&entry{name:name,value:mapped}
        }
        vMap:=sourceStructLiteralMap(sourceLiteralDVectorFromMap(entries))
        // Original isDefinedAt followed by independent apply, otherwise
        // a fresh default Writer, in actual signature vector order.
        items:=make([]w[in.Expr],len(fields))
        for i,f:=range fields{
            found,known:=vMap.Contains(f.name)
            if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual struct literal value Map.contains"})}
            if found{items[i]=sourceStructLiteralMapApply(vMap,f.name)}else{items[i]=util.SourceUnitWriter[in.Stmt,in.BlockDeclaration](ast.SourceCanonicalVector0Reference(),in.Expr(in.NewDfltVal(f.typ,src)))}
        }
        wArgs=sourceLiteralDVectorFromMap(items)
    }
    return sourceLiteralDSequence(wArgs)
}
