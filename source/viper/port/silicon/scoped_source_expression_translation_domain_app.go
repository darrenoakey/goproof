// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ExpressionTranslator DomainFuncApp selected actual List owner.
package silicon
import("strings";"gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceExpressionDomainAppEffects struct{
    self *sourceExpressionDomainAppEffects;ids *sourceIdentifierModuleWitness;functions *sourceSelectedFactoryWitness
    apps *sourceAppFactoryEffects;seqModule func()bool
}
func(w *sourceExpressionDomainAppEffects)known()bool{return w!=nil&&w.self==w&&w.ids.known()&&w.functions.known()&&w.apps.known()&&w.apps.factories==w.functions&&w.seqModule!=nil}
func sourceTranslateSelectedDomainApp(owner *DefaultDomainsTranslator,x *silver.DomainFuncApp,toSort func(silver.Type)(Sort,bool),f func(silver.Exp)(Term,bool),w *sourceExpressionDomainAppEffects)(Term,bool){
    if !sourceDomainsTranslatorKnown(owner)||!w.known()||toSort==nil||f==nil{return nil,false}
    name,args,k:=silver.ScopedSourceSiliconDomainAppList(x);if !k{return nil,false}
    targs,k:=sourcewriterlist.MapQualified(args,func(e silver.Exp)(Term,bool){v,k:=f(e);return v,k&&sourceSelectedTermKnown(v)});if !k{return nil,false}
    in,k:=sourcewriterlist.MapQualified(targs,func(t Term)(Sort,bool){s:=t.Sort();return s,sourceSortKnown(s)});if !k{return nil,false}
    out,k:=toSort(x.Typ());if !k||!sourceSortKnown(out){return nil,false}
    // Original branch and Identifier receiver precede independent
    // singleton Seq and String rendering, selected logical mkString.
    builtin:=owner.isBuiltin
    idModule,k:=sourceIdentifierModule(w.ids);if !k{return nil,false}
    if !builtin{
        if !w.seqModule(){return nil,false}
        suffix:=sourcewriterlist.Literal(out);var b strings.Builder;b.WriteString("[");it,k:=sourcewriterlist.NewSourceListIterator(suffix);if !k{return nil,false}
        more,k:=it.HasNext();if !k||!more{return nil,false};s,k:=it.Next();if !k{return nil,false}
        rendered,k:=sourceSortString(s);if !k{return nil,false};b.WriteString(rendered);more,k=it.HasNext();if !k||more{return nil,false}
        b.WriteString("]");name=name+b.String()
    }
    id,k:=sourceIdentifierApply(idModule,name,w.ids);if !k{return nil,false}
    if !sourceSelectedFactoryModule(FunObj,w.functions){return nil,false}
    df,k:=sourceFunApply(FunObj,id,in,out,w.functions);if !k{return nil,false}
    if !sourceSelectedFactoryModule(AppObj,w.functions){return nil,false}
    return sourceAppApply(AppObj,df,targs,w.apps)
}
