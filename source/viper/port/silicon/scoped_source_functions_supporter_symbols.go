// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2026 ETH Zurich.
// Original FunctionVerificationUnit.scala134–156 symbol contribution.
package silicon
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionsSupporterSymbolEffects struct{
    self *sourceFunctionsSupporterSymbolEffects
    factories *sourceSelectedFactoryWitness
    constModule func()bool
}
func(w *sourceFunctionsSupporterSymbolEffects)known()bool{return w!=nil&&w.self==w&&w.factories.known()&&w.constModule!=nil}
type sourceFunctionSymbolEither struct{left bool;comment string;decl Decl}
func sourceFunctionsSupporterDataDecls(x *DefaultFunctionsSupporterT,d *FunctionData,w *sourceFunctionsSupporterSymbolEffects)(sourcewriterlist.List[Decl],bool){
    var no sourcewriterlist.List[Decl]
    if !sourceFunctionDataInitialKnown(d)||!x.sourceFunctionsSupporter.witness.seqModule(){return no,false}
    o:=d.sourceFunctionPrefix
    // Original Seq arguments in exact order, then independently retain
    // actual encoding.auxiliaryFunctions result and concat.
    base:=sourcewriterlist.Literal[Function](o.function,o.limited,o.stateless,o.precondition)
    aux,k:=sourceDefaultFunctionAuxiliaryFunctions(x.sourceFunctionsSupporter.encoding,d);if !k{return no,false}
    covar,k:=sourcewriterlist.CovariantView[*Fun,Function](aux);if !k{return no,false}
    all:=sourcewriterlist.Concat(base,covar)
    // FunctionDecl is the actual Function1 companion object argument,
    // demanded once after complete receiver Seq concat, not per element.
    if !sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return no,false}
    return sourcewriterlist.MapQualified(all,func(f Function)(Decl,bool){decl,k:=sourceFunctionDeclApply(FunctionDeclObj,f,w.factories);return decl,k})
}
type sourceFunctionDeclFlatIterator struct{
    outer *scala21318treeseqmap.SourceValueTreeSeqValues
    cur *sourcewriterlist.SourceListIterator[Decl]
    status int
    apply func(any)(sourcewriterlist.List[Decl],bool)
}
func(i *sourceFunctionDeclFlatIterator)hasNext()(bool,bool){
    if i.status!=-1{return i.status==1,true}
    for{
        more,k:=i.cur.HasNext();if !k{return false,false};if more{i.status=1;return true,true}
        pending,k:=i.outer.HasNext();if !k{return false,false}
        if !pending{i.status=0;i.cur=nil;return false,true}
        // Original nextCur clears cur before independent outer.next,
        // completed map callback and actual result iterator.
        i.cur=nil;v,k:=i.outer.Next();if !k{return false,false}
        seq,k:=i.apply(v);if !k{return false,false}
        i.cur,k=sourcewriterlist.NewSourceListIterator(seq);if !k{return false,false};i.status=-1
    }
}
func(i *sourceFunctionDeclFlatIterator)next()(Decl,bool){
    more,k:=i.hasNext();if !k||!more{return nil,false};i.status=-1;return i.cur.Next()
}
func sourceFunctionsSupporterGenerateSymbols(x *DefaultFunctionsSupporterT,w *sourceFunctionsSupporterSymbolEffects)(sourcewriterlist.List[*sourceFunctionSymbolEither],bool){
    var no sourcewriterlist.List[*sourceFunctionSymbolEither]
    if !sourceFunctionsSupporterKnown(x)||!w.known(){return no,false}
    o:=x.sourceFunctionsSupporter
    if !o.witness.seqModule(){return no,false}
    left:=sourcewriterlist.Literal(&sourceFunctionSymbolEither{left:true,comment:"Declaring symbols related to program functions (from program analysis)"})
    // Original Map.values.flatMap via View.FlatMap, knownSize zero
    // avoids iterator and callback; positive actual nested iterator.
    mapping:=o.functionData;n,k:=mapping.Size();if !k{return no,false}
    decls:=sourcewriterlist.Nil[Decl]()
    if n!=0{
        outer,k:=mapping.ValuesIterator();if !k{return no,false}
        it:=&sourceFunctionDeclFlatIterator{outer:outer,status:-1,apply:func(v any)(sourcewriterlist.List[Decl],bool){d,k:=v.(*FunctionData);if !k{return sourcewriterlist.List[Decl]{},false};return sourceFunctionsSupporterDataDecls(x,d,w)}}
        decls,k=sourcewriterlist.FromIteratorQualified(func()(Decl,bool,bool){
            more,k:=it.hasNext();if !k||!more{return nil,false,k};d,k:=it.next();return d,k,k
        });if !k{return no,false}
    }
    right,k:=sourcewriterlist.MapQualified(decls,func(d Decl)(*sourceFunctionSymbolEither,bool){if d==nil{return nil,false};return &sourceFunctionSymbolEither{decl:d},true});if !k{return no,false}
    return sourcewriterlist.Concat(left,right),true
}
func sourceFunctionsSupporterSnapshotDecl(x *DefaultFunctionsSupporterT,w *sourceFunctionsSupporterSymbolEffects)(Decl,bool){
    // Original ConstDecl module before actual ?s argument, then
    // ConstDecl.apply(v)=FunctionDecl(v) independent companion demand.
    if !w.constModule(){return nil,false}
    predef,k:=sourcePredefModule(x.sourceFunctionsSupporter.witness.predef);if !k{return nil,false};v:=predef.Qs()
    if !sourceSelectedFactoryModule(FunctionDeclObj,w.factories){return nil,false}
    decl,k:=sourceFunctionDeclApply(FunctionDeclObj,v,w.factories);return decl,k
}
func sourceFunctionsSupporterSymbolsAfterAnalysis(x *DefaultFunctionsSupporterT,w *sourceFunctionsSupporterSymbolEffects)(sourcewriterlist.List[Decl],bool){
    var no sourcewriterlist.List[Decl]
    pairs,k:=sourceFunctionsSupporterGenerateSymbols(x,w);if !k{return no,false}
    decls,k:=sourcewriterlist.CollectQualified(pairs,func(p *sourceFunctionSymbolEither)(Decl,bool,bool){if p==nil{return nil,false,false};if p.left{return nil,false,true};return p.decl,true,p.decl!=nil});if !k{return no,false}
    if !x.sourceFunctionsSupporter.witness.seqModule(){return no,false}
    snapshot,k:=sourceFunctionsSupporterSnapshotDecl(x,w);if !k{return no,false}
    return sourcewriterlist.Concat(decls,sourcewriterlist.Literal(snapshot)),true
}
func sourceFunctionsSupporterDeclareSymbols(x *DefaultFunctionsSupporterT,sink AllProvers,w *sourceFunctionsSupporterSymbolEffects,effects *sourceSortWrapperEmitEffects)bool{
    if effects==nil||effects.preamble==nil{return false}
    pairs,k:=sourceFunctionsSupporterGenerateSymbols(x,w);if !k{return false}
    if !sourcewriterlist.Forall(pairs,func(p *sourceFunctionSymbolEither)bool{
        if p==nil{return false}
        if p.left{return sourceAllProversComment(sink,func()(string,bool){return p.comment,true},effects.preamble.comments)}
        return sourceAllProversDeclare(sink,p.decl,effects)
    }){return false}
    if !sourceAllProversComment(sink,func()(string,bool){return "Snapshot variable to be used during function verification",true},effects.preamble.comments){return false}
    decl,k:=sourceFunctionsSupporterSnapshotDecl(x,w);if !k||!sourceAllProversDeclare(sink,decl,effects){return false}
    return x.sourceFunctionsSupporter.freshVars.Len()==0
}
