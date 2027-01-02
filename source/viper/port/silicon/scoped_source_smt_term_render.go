// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Actual TermToSMTLib2Converter selected Var/App/Equals/Bool rendering.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceSMTSelectedTermRenderEffects struct{
    self *sourceSMTSelectedTermRenderEffects;converter *TermToSMTLib2Converter
    bools *sourceBooleanLiteralWitness
    precedingLiteral func(string,Term)(matched,known bool)
    seqModule func()bool
    projectionExtractor func(Term)bool
    andExtractor func(*And)bool
    letExtractor func(*Let)bool
}
func(w *sourceSMTSelectedTermRenderEffects)known(x *TermToSMTLib2Converter)bool{
    return w!=nil&&w.self==w&&w.converter==x&&sourceSMTTermConverterKnown(x)&&x.sourceSMT.sortRender!=nil&&
        w.bools.known()&&w.precedingLiteral!=nil&&w.seqModule!=nil&&w.bools.sorts==x.sourceSMT.sortRender.modules
}
func sourceSMTBindSelectedTermRender(x *TermToSMTLib2Converter,w *sourceSMTSelectedTermRenderEffects)bool{
    if !w.known(x)||x.sourceSMT.termRender!=nil{return false};x.sourceSMT.termRender=w;return true
}
func sourceSMTRenderSelectedBoolean(t Term,w *sourceSMTSelectedTermRenderEffects)(*silver.SourcePrettyDoc,bool){
    if !sourceBooleanLiteralKnown(t){return nil,false}
    // Original IntLiteral type mismatch, then stable Unit/ZeroMask/
    // PredZeroMask module/equality before stable True/False.
    for _,name:=range []string{"Unit","ZeroMask","PredZeroMask"}{same,k:=w.precedingLiteral(name,t);if !k||same{return nil,false}}
    truth,k:=sourceBooleanLiteralAccess(true,w.bools);if !k{return nil,false};if truth==t{return sourceSMTDocText("true")}
    falsity,k:=sourceBooleanLiteralAccess(false,w.bools);if !k||falsity!=t{return nil,false};return sourceSMTDocText("false")
}
func sourceSMTRenderSelectedBinary(x *TermToSMTLib2Converter,op string,t BinaryOp[Term],w *sourceSMTSelectedTermRenderEffects)(*silver.SourcePrettyDoc,bool){
    // Original renderBinaryOp text(op), nest(defaultIndent,
    // group(line <> render(p0) <> line <> render(p1))).
    head,k:=sourceSMTDocText(op);if !k{return nil,false};indent:=x.sourceSMT.indent
    line,k:=silver.ScopedSourcePrettyLine();if !k{return nil,false}
    l,k:=sourceSMTRenderSelectedTerm(x,t.P0(),w);if !k{return nil,false};body,k:=silver.ScopedSourcePrettyConcat(line,l);if !k{return nil,false}
    line,k=silver.ScopedSourcePrettyLine();if !k{return nil,false};body,k=silver.ScopedSourcePrettyConcat(body,line);if !k{return nil,false}
    r,k:=sourceSMTRenderSelectedTerm(x,t.P1(),w);if !k{return nil,false};body,k=silver.ScopedSourcePrettyConcat(body,r);if !k{return nil,false}
    body,k=silver.ScopedSourcePrettyGroup(body);if !k{return nil,false};body,k=silver.ScopedSourcePrettyNest(indent,body);if !k{return nil,false};doc,k:=silver.ScopedSourcePrettyConcat(head,body);if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
}
func sourceSMTRenderSelectedApp(x *TermToSMTLib2Converter,name string,args sourcewriterlist.List[Term],out Sort,smt bool,w *sourceSMTSelectedTermRenderEffects)(*silver.SourcePrettyDoc,bool){
    if !args.Known()||!sourceSortKnown(out){return nil,false}
    var k bool;if !smt{name,k=sourceSMTConverterSanitize(x,name);if !k{return nil,false}}
    head,k:=sourceSMTDocText(name);if !k{return nil,false}
    // Actual text/sanitize before complete argument map then immutable
    // Seq conversion and independent space separator document.
    docs,k:=sourcewriterlist.MapQualified(args,func(t Term)(*silver.SourcePrettyDoc,bool){return sourceSMTRenderSelectedTerm(x,t,w)});if !k{return nil,false}
    rest,k:=silver.ScopedSourcePrettySSepSpace(docs);if !k{return nil,false}
    body,k:=silver.ScopedSourcePrettySpaced(head,rest);if !k{return nil,false}
    if !args.IsEmpty(){return silver.ScopedSourcePrettyParens(body)}
    if smt{return body,true}
    as,k:=sourceSMTDocText("as");if !k{return nil,false};as,k=silver.ScopedSourcePrettySpaced(as,body);if !k{return nil,false}
    sort,k:=sourceSMTDoRenderSort(x,out,false,x.sourceSMT.sortRender);if !k{return nil,false}
    as,k=silver.ScopedSourcePrettySpaced(as,sort);if !k{return nil,false};return silver.ScopedSourcePrettyParens(as)
}
func sourceSMTRenderSelectedTerm(x *TermToSMTLib2Converter,t Term,w *sourceSMTSelectedTermRenderEffects)(*silver.SourcePrettyDoc,bool){
    if !w.known(x)||x.sourceSMT.termRender!=w||!sourceBuiltinAxiomTermKeyKnown(t){return nil,false}
    // Selected actual terms implement no HasVarRepr.
    switch a:=t.(type){
    case *First,*Second:
        if w.projectionExtractor==nil||!w.projectionExtractor(t){return nil,false}
        owner,_,k:=sourceSnapshotProjectionFields(t);if !k{return nil,false}
        name:="$Snap.second";if owner.kind=="First"{name="$Snap.first"}
        head,k:=sourceSMTDocText(name);if !k{return nil,false}
        child,k:=sourceSMTRenderSelectedTerm(x,owner.p,w);if !k{return nil,false}
        doc,k:=silver.ScopedSourcePrettySpaced(head,child);if !k{return nil,false};return silver.ScopedSourcePrettyParens(doc)
    case *Combine:return sourceSMTRenderSelectedBinary(x,"$Snap.combine",a,w)
    case *UnitObjT:
        // Original IntLiteral type mismatch then actual stable Unit.
        same,k:=w.precedingLiteral("Unit",t);if !k||!same||!sourceSnapshotUnitKnown(a){return nil,false};return sourceSMTDocText("$Snap.unit")
    case *TrueObjT,*FalseObjT:return sourceSMTRenderSelectedBoolean(t,w)
    case *Var:
        id,k:=sourceSMTRenderIdentifier(x,a.Id(),true);if !k{return nil,false};return sourceSMTDocText(id)
    case *App:
        _,smt:=a.Applicable().(*SMTFun)
        name:=a.Applicable().Id().Name();args:=a.sourceApp.members.args;out:=a.Sort()
        return sourceSMTRenderSelectedApp(x,name,args,out,smt,w)
    case *Quantification:return sourceSMTRenderSelectedQuantification(x,a,w)
    case *Distinct:return sourceSMTRenderSelectedDistinct(x,a,w)
    case *Let:return sourceSMTRenderLet(x,a,w)
    case *And:return sourceSMTRenderAndList(x,a,w)
    case *Implies:return sourceSMTRenderSelectedBinary(x,"=>",a,w)
    case *BuiltinEquals:return sourceSMTRenderSelectedBinary(x,"=",a,w)
    case *CustomEquals:
        sort:=a.P0().Sort()
        switch sort.(type){
        case *Seq:return sourceSMTRenderSelectedBinary(x,"Seq_equal",a,w)
        case *Set,*Multiset,*Map:
            name:="Map_equal";switch sort.(type){case *Set:name="Set_equal";case *Multiset:name="Multiset_equal"}
            if !w.seqModule(){return nil,false}
            l,r:=a.P0(),a.P1();args:=sourcewriterlist.Literal[Term](l,r);out:=a.Sort()
            return sourceSMTRenderSelectedApp(x,name,args,out,false,w)
        }
    }
    return nil,false
}
func sourceSMTConvertTerm(x *TermToSMTLib2Converter,t Term)(string,bool){
    if !sourceSMTTermConverterKnown(x)||x.sourceSMT.termRender==nil{return "",false}
    width:=x.sourceSMT.width;doc,k:=sourceSMTRenderSelectedTerm(x,t,x.sourceSMT.termRender);if !k{return "",false}
    return silver.ScopedSourcePrettyLayout(width,doc)
}
