// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source Gobra Desugar.scala3257–3274 and DesugarWriter.scala16–19,
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Selected literal elements Writer.sequence source outer vectors only.
// Existing Writer effect-vector and internal Expr representations remain
// native projections; no arbitrary source Writer admission or backing parity.
package desugar

import(
    "math/big"
    ast "gobra-direct/ast/frontend"
    in "gobra-direct/ast/ast_internal"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info"
    "gobra-direct/util"
)
// The source occurrence is now represented in the internal AST package
// so a selected actual internal constructor can retain the same Vector,
// without reconstructing it from this native read-only projection.
type sourceLiteralDVector[A any]struct{source in.SourceDesugarResultVector[A]}
func sourceLiteralDVectorFromMap[A any](values []A)sourceLiteralDVector[A]{
    return sourceLiteralDVector[A]{source:in.NewSourceDesugarResultVectorFromMappedResult(values)}
}
func(v sourceLiteralDVector[A])values()[]A{return v.source.Values()}
type sourceLiteralWriterRun[A any]struct{
    stmts []in.Stmt
    decls []in.BlockDeclaration
    value A
}
func(d *desugarer)sourceLiteralElementsD(ctx *functionContext,ti info.TypeInfo,lit *ast.PLiteralValue,typ in.Type)w[sourceLiteralDVector[in.Expr]]{
    // Original strict lit.elems.map(compositeValD(...)).
    elems:=lit.Elems
    items:=make([]w[in.Expr],elems.Len())
    for i:=range items{items[i]=d.compositeValD(ctx,ti,elems.At(i).Exp,typ)}
    return sourceLiteralDSequence(sourceLiteralDVectorFromMap(items))
}
func sourceLiteralDSequence[A any](ws sourceLiteralDVector[w[A]])w[sourceLiteralDVector[A]]{
    // Original ws.map(_.run) fully completes before unzip3.
    // Actual selected run produces its own fresh Tuple3 retaining
    // the source effect Vectors. Unknown effect paths keep the preexisting
    // native projection and never acquire a source witness from it.
    type sourceRun = util.SourceWriterRun[in.Stmt,in.BlockDeclaration,A]
    writers:=ws.values()
    runs:=make([]any,len(writers))
    allKnown:=true
    for i,writer:=range writers{
        if run,known:=writer.ScopedSourceRun();known{runs[i]=run}else{
            allKnown=false
            stmts,decls,value:=writer.Run()
            runs[i]=&sourceLiteralWriterRun[A]{stmts:stmts,decls:decls,value:value}
        }
    }
    triples:=sourceLiteralDVectorFromMap(runs)
    // Actual strict unzip3 produces three independent outer Vectors.
    if allKnown{
        stmts:=make([]util.SourceWriterEffectVector[in.Stmt],len(runs))
        decls:=make([]util.SourceWriterEffectVector[in.BlockDeclaration],len(runs))
        values:=make([]A,len(runs))
        for i,value:=range triples.values(){
            r:=value.(*sourceRun)
            stmts[i],decls[i],values[i]=r.Statements,r.Declarations,r.Result
        }
        unzipped:=&struct{
            stmtVectors sourceLiteralDVector[util.SourceWriterEffectVector[in.Stmt]]
            declVectors sourceLiteralDVector[util.SourceWriterEffectVector[in.BlockDeclaration]]
            results sourceLiteralDVector[A]
        }{sourceLiteralDVectorFromMap(stmts),sourceLiteralDVectorFromMap(decls),sourceLiteralDVectorFromMap(values)}
        stmtVectors,declVectors,results:=unzipped.stmtVectors,unzipped.declVectors,unzipped.results
        canonical:=ast.SourceCanonicalVector0Reference()
        allStmts,known:=util.SourceWriterFlatten(canonical,stmtVectors.values())
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual literal Writer stmts.flatten"})}
        allDecls,known:=util.SourceWriterFlatten(canonical,declVectors.values())
        if !known{panic(scopedLoweringAttributionUnavailable{stage:"actual literal Writer decls.flatten"})}
        return util.SourceWriterFromEffects(allStmts,allDecls,results)
    }
    stmts:=make([][]in.Stmt,len(runs))
    decls:=make([][]in.BlockDeclaration,len(runs))
    values:=make([]A,len(runs))
    for i,value:=range triples.values(){
        switch r:=value.(type){
        case *sourceRun:stmts[i],decls[i],values[i]=r.Statements.Values(),r.Declarations.Values(),r.Result
        case *sourceLiteralWriterRun[A]:stmts[i],decls[i],values[i]=r.stmts,r.decls,r.value
        default:panic(scopedLoweringAttributionUnavailable{stage:"actual literal Writer run tuple"})
        }
    }
    unzipped:=&struct{
        stmtVectors sourceLiteralDVector[[]in.Stmt]
        declVectors sourceLiteralDVector[[]in.BlockDeclaration]
        results sourceLiteralDVector[A]
    }{sourceLiteralDVectorFromMap(stmts),sourceLiteralDVectorFromMap(decls),sourceLiteralDVectorFromMap(values)}
    stmtVectors,declVectors,results:=unzipped.stmtVectors,unzipped.declVectors,unzipped.results
    // Source left flatten completes before right flatten. Native Writer
    // still owns projected effect-vector contents at this boundary.
    var allStmts []in.Stmt
    for _,v:=range stmtVectors.values(){allStmts=append(allStmts,v...)}
    var allDecls []in.BlockDeclaration
    for _,v:=range declVectors.values(){allDecls=append(allDecls,v...)}
    return write(allStmts,allDecls,results)
}

type sourceLiteralIndexBindingTuple struct{
    index *big.Int
    value in.Expr
}
// Actual source indexed literal left Vector.zip(right retained Writer
// result) creates all fresh tuples in encounter order before toMap.
// The existing source Map builder has only BigInt numeric value law,
// and makes its own defensive key projection at that boundary.
func(d *desugarer)sourceLiteralIndexMap(ti info.TypeInfo,elems ast.SourceLiteralElemsVector,exprs sourceLiteralDVector[in.Expr])in.SourceIndexedExprMap{
    a:=d.scopedAttribution
    if a==nil{panic(scopedLoweringAttributionUnavailable{stage:"actual indexed literal source owner"})}
    indices:=a.owner(ti).ScopedKeyElementIndicesSourceIn(a.scope,elems)
    values:=exprs.values()
    n:=min(indices.Len(),len(values))
    tuples:=make([]*sourceLiteralIndexBindingTuple,n)
    for i:=range tuples{tuples[i]=&sourceLiteralIndexBindingTuple{index:indices.AtValue(i),value:values[i]}}
    zipped:=sourceLiteralDVectorFromMap(tuples)
    bindings:=make([]in.SourceIndexedExprBinding,0,n)
    for _,pair:=range zipped.values(){bindings=append(bindings,in.SourceIndexedExprBinding{Index:pair.index,Value:pair.value})}
    return in.NewSourceIndexedExprMap(bindings)
}

// Actual selected Map/MathMap literal handleMapEntries: capture the
// PKeyedElement extractor's key/value before the key Writer callback.
func(d *desugarer)sourceLiteralMapEntriesD(ctx *functionContext,ti info.TypeInfo,lit *ast.PLiteralValue,keys,values in.Type)w[sourceLiteralDVector[*literalMapEntry]]{
    if !keys.GetAddressability().IsExclusive(){panic(violationf("Map literal keys always have exclusive types, but got %v",keys))}
    if !values.GetAddressability().IsExclusive(){panic(violationf("Map literal values always have exclusive types, but got %v",values))}
    elems:=lit.Elems
    items:=make([]w[*literalMapEntry],elems.Len())
    for i:=range items{
        e:=elems.At(i)
        keyOpt,value:=e.Key,e.Exp
        if keyOpt.IsEmpty(){panic(violationf("unexpected pattern, missing key in map literal"))}
        var key w[in.Expr]
        switch k:=keyOpt.Get().(type){
        case ast.PCompositeVal:key=d.compositeValD(ctx,ti,k,keys)
        case *ast.PIdentifierKey:
            switch s:=d.loweringRegular(ti,k.Id).(type){
            case st.Variable:key=util.SourceUnitWriter[in.Stmt,in.BlockDeclaration,in.Expr](ast.SourceCanonicalVector0Reference(),d.varD(ctx,ti,k.Id))
            case st.Constant:key=util.SourceUnitWriter[in.Stmt,in.BlockDeclaration,in.Expr](ast.SourceCanonicalVector0Reference(),d.globalConstD(s,d.meta(k,ti)))
            default:panic(violationf("unexpected key %v",k))
            }
        default:panic(scopedLoweringAttributionUnavailable{stage:"actual map literal key pattern"})
        }
        // Original value binding in for-yield creates the intermediate
        // Writer.map tuple; only then flatMap extracts the converted key.
        type keyBinding struct{original,converted in.Expr}
        bound:=mapW(key,func(k in.Expr)*keyBinding{
            converted:=d.implicitConversion(k.GetTyp(),keys,k)
            return &keyBinding{original:k,converted:converted}
        })
        items[i]=flatMap(bound,func(binding *keyBinding)w[*literalMapEntry]{
            converted:=binding.converted
            return mapW(d.compositeValD(ctx,ti,value,values),func(v in.Expr)*literalMapEntry{
                return &literalMapEntry{F0:converted,F1:v}
            })
        })
    }
    return sourceLiteralDSequence(sourceLiteralDVectorFromMap(items))
}
// Existing internal literal constructor still takes native tuple/vector
// projection. Actual Source Writer result stays retained until here.
func sourceLiteralMapEntryProjection(v sourceLiteralDVector[*literalMapEntry])[]literalMapEntry{
    out:=make([]literalMapEntry,len(v.values()))
    for i,p:=range v.values(){if p==nil{panic(scopedLoweringAttributionUnavailable{stage:"actual map literal entry"})};out[i]=*p}
    return out
}
