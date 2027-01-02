// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala246–267 actual PIdnUseName mutable immutable-List
// roots, ClassTag flatMap then independent filter, repeated decls.
package silver
import(
    "reflect"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)
type sourceIdnUseOwner struct{
    self PIdnUseName
    mixin *PIdnUseNameMixin
    decls sourcewriterlist.List[PDeclarationInner]
    filters sourcewriterlist.List[func(PDeclarationInner)bool]
}
func(m *PIdnUseNameMixin)sourceIdnUseMixin()*PIdnUseNameMixin{return m}
func sourceIdnUseMarked(x PIdnUseName)bool{
    value:=reflect.ValueOf(x)
    if !value.IsValid()||value.Kind()!=reflect.Pointer||value.IsNil(){return false}
    actual,ok:=x.(interface{sourceIdnUseMixin()*PIdnUseNameMixin});if !ok{return false}
    m:=actual.sourceIdnUseMixin()
    return m!=nil&&m.sourceNameUse!=nil
}
func sourceIdnUseFields(x PIdnUseName)(*sourceIdnUseOwner,bool){
    if !sourceIdnUseMarked(x)||!sourcePNodeOwned(x){return nil,false}
    m:=x.(interface{sourceIdnUseMixin()*PIdnUseNameMixin}).sourceIdnUseMixin()
    o:=m.sourceNameUse
    if o.self!=x||o.mixin!=m||!o.decls.Known()||!o.filters.Known()||len(m.declsVar)!=0||len(m.filtersVar)!=0||
       !sourcewriterlist.Forall(o.decls,func(d PDeclarationInner)bool{return sourcePNodeOwned(d)})||
       !sourcewriterlist.Forall(o.filters,func(f func(PDeclarationInner)bool)bool{return f!=nil}){return nil,false}
    return o,true
}
func sourceInitIdnUse(x PIdnUseName)bool{
    if !sourcePNodeOwned(x){return false}
    actual,ok:=x.(interface{sourceIdnUseMixin()*PIdnUseNameMixin});if !ok{return false}
    m:=actual.sourceIdnUseMixin()
    if m==nil||m.sourceNameUse!=nil||len(m.declsVar)!=0||len(m.filtersVar)!=0{return false}
    // Original protected _decls = Nil and private _filters = Nil.
    m.sourceNameUse=&sourceIdnUseOwner{x,m,sourcewriterlist.Nil[PDeclarationInner](),sourcewriterlist.Nil[func(PDeclarationInner)bool]()}
    return true
}
func sourceIdnUseDecls(x PIdnUseName)(sourcewriterlist.List[PDeclarationInner],bool){
    var no sourcewriterlist.List[PDeclarationInner]
    o,k:=sourceIdnUseFields(x);if !k{return no,false}
    // Original complete ClassTag _decls.flatMap Some(d)/None.
    typed,k:=sourcewriterlist.FlatMapOption(o.decls,func(d PDeclarationInner)sourceoption.Option[PDeclarationInner]{
        if x.TypePredicate()(d){return sourceoption.Some(d)}
        return sourceoption.None[PDeclarationInner]()
    });if !k{return no,false}
    // Original independent .filter. Each callback reads current
    // _filters, then captures that actual List receiver for forall.
    return sourcewriterlist.FilterQualified(typed,func(d PDeclarationInner)(bool,bool){
        current,k:=sourceIdnUseFields(x);if !k{return false,false}
        fs:=current.filters
        matched:=sourcewriterlist.Forall(fs,func(f func(PDeclarationInner)bool)bool{return f(d)})
        return matched,true
    })
}
func sourceIdnUseDecl(x PIdnUseName)(sourceoption.Option[PDeclarationInner],bool){
    no:=sourceoption.None[PDeclarationInner]()
    first,k:=sourceIdnUseDecls(x);if !k{return no,false}
    if first.Len()!=1{return no,true}
    // Original decls.length then INDEPENDENT decls.head. A filter
    // callback can have changed the underlying state.
    repeated,k:=sourceIdnUseDecls(x);if !k{return no,false}
    if repeated.IsEmpty(){panic(rt.NewNoSuchElementException("head of empty list"))}
    return sourceoption.Some(sourcewriterlist.Head(repeated)),true
}
func sourceIdnUsePrepend(x PIdnUseName,ds sourcewriterlist.List[PDeclarationInner])bool{
    o,k:=sourceIdnUseFields(x);if !k||!ds.Known()||!sourcewriterlist.Forall(ds,func(d PDeclarationInner)bool{return sourcePNodeOwned(d)}){return false}
    // Actual _decls = ds ++ _decls (retain original suffix).
    o.decls=sourcewriterlist.Concat(ds,o.decls)
    return true
}
func sourceIdnUseNewDecl(x PIdnUseName,d PDeclarationInner)bool{
    o,k:=sourceIdnUseFields(x);if !k||!sourcePNodeOwned(d){return false}
    o.decls=sourcewriterlist.AppendOne(o.decls,d)
    return true
}
func sourceIdnUseFilter(x PIdnUseName,f func(PDeclarationInner)bool)(bool,bool){
    o,k:=sourceIdnUseFields(x);if !k||f==nil{return false,false}
    o.filters=sourcewriterlist.AppendOne(o.filters,f)
    result,k:=sourceIdnUseDecls(x);if !k{return false,false}
    return result.IsEmpty(),true
}
func sourcePIdnUseExpDecl(x *PIdnUseExp)(sourceoption.Option[PTypedVarDecl],bool){
    var no sourceoption.Option[PTypedVarDecl]
    if !sourcePNodeOwned(x){return no,false}
    o,k:=sourceIdnUseDecl(x.idnref);if !k{return no,false}
    // Actual source idnref.decl is Option[PTypedVarDecl], no
    // independent Option.map or second Some allocation.
    return sourceoption.NarrowView[PDeclarationInner,PTypedVarDecl](o)
}
func sourceTypedVarDeclToIdnUse(self PTypedVarDecl)*PIdnUseExp{
    ref:=NewPIdnRef[PTypedVarDecl](self.Idndef().Name(),self.Idndef().Pos())
    if !sourceInitIdnUse(ref)||!sourceIdnUseNewDecl(ref,self){panic(SourceAnnotationInfoUnavailable{Stage:"actual source typed var decl toIdnUse"})}
    use:=NewPIdnUseExp(ref)
    use.SetTyp(self.Typ())
    return use
}
