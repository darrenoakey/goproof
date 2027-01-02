// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BuiltinDomainsContributor symbolConverter same lazy and
// BuiltinDomainAwareSymbolConverter actual selected constructor.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
type sourceBuiltinAwareEffects struct{
    self *sourceBuiltinAwareEffects
    class func()bool
    collectionModule func(string)bool
    atomic func(string)(Sort,bool)
    collection func(string,Sort,Sort)(Sort,bool)
}
func(w *sourceBuiltinAwareEffects)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.collectionModule!=nil&&w.atomic!=nil&&w.collection!=nil}
type sourceBuiltinAwareOwner struct{
    self *BuiltinDomainAwareSymbolConverter
    base *DefaultSymbolConverterBase
    contributor BuiltinDomainsContributor
    name string
    target func(sourcewriterlist.List[Sort])(Sort,bool)
    effects *sourceBuiltinAwareEffects
}
func sourceBuiltinAwareKnown(x *BuiltinDomainAwareSymbolConverter)bool{
    if x==nil||x.Self()!=x||x.sourceBuiltinAware==nil{return false}
    o:=x.sourceBuiltinAware
    return o.self==x&&o.base==&x.DefaultSymbolConverterBase&&sourceBuiltinConcreteKnown(o.contributor)&&o.name==x.sourceDomainName&&o.target!=nil&&o.effects.known()&&x.targetSortFactory==nil
}
func sourceBuiltinTargetSort(x BuiltinDomainsContributor,args sourcewriterlist.List[Sort],w *sourceBuiltinAwareEffects)(Sort,bool){
    if !sourceBuiltinConcreteKnown(x)||!args.Known()||!w.known(){return nil,false}
    o,_,_,_:=sourceBuiltinConcreteFields(x)
    // Original assert(argumentSorts.size) before actual head or tail.head.
    if o.kind=="Map"{
        if args.Len()!=2||!w.collectionModule("Map"){return nil,false}
        left:=sourcewriterlist.Head(args);right:=sourcewriterlist.Head(sourcewriterlist.DropOne(args))
        r,k:=w.collection("Map",left,right);return r,k&&sourceSortKnown(r)
    }
    if args.Len()!=1||!w.collectionModule(o.kind){return nil,false}
    a:=sourcewriterlist.Head(args);r,k:=w.collection(o.kind,a,nil);return r,k&&sourceSortKnown(r)
}
func sourceBuiltinSymbolConverter(x BuiltinDomainsContributor,w *sourceBuiltinAwareEffects)(*BuiltinDomainAwareSymbolConverter,bool){
    if !sourceBuiltinConcreteKnown(x)||!w.known(){return nil,false}
    b:=sourceBuiltinDomainBase(x)
    result,k:=b.symbolConverter.GetQualified(func()(*BuiltinDomainAwareSymbolConverter,bool){
        // Original new class demand before sourceDomainName getter
        // and actual eta closure capturing concrete targetSortFactory.
        if !w.class(){return nil,false}
        o,_,_,_:=sourceBuiltinConcreteFields(x);name:=o.name
        target:=func(args sourcewriterlist.List[Sort])(Sort,bool){return sourceBuiltinTargetSort(x,args,w)}
        converter:=&BuiltinDomainAwareSymbolConverter{sourceDomainName:name}
        converter.InitSelf(converter)
        converter.sourceBuiltinAware=&sourceBuiltinAwareOwner{self:converter,base:&converter.DefaultSymbolConverterBase,contributor:x,name:name,target:target,effects:w}
        return converter,sourceBuiltinAwareKnown(converter)
    },func(c *BuiltinDomainAwareSymbolConverter)bool{return sourceBuiltinAwareKnown(c)&&c.sourceBuiltinAware.contributor==x&&c.sourceBuiltinAware.effects==w})
    return result,k&&sourceBuiltinAwareKnown(result)
}
func sourceBuiltinAwareToSort(x *BuiltinDomainAwareSymbolConverter,typ silver.Type)(Sort,bool){
    if !sourceBuiltinAwareKnown(x)||typ==nil{return nil,false}
    o:=x.sourceBuiltinAware
    // Original concrete DomainType guard name == sourceDomainName;
    // only matching branch maps actual full typVarsMap.values.
    if d,k:=typ.(*silver.DomainType);k{
        if !silver.ScopedSourceBuiltinTypeKnown(d){return nil,false}
        equal,k:=silver.SourceCauseStringEqual(d.DomainName(),o.name);if !k{return nil,false}
        if equal{
            target:=o.target
            m,k:=silver.ScopedSourceBuiltinDomainTypeValues(d);if !k{return nil,false}
            var args sourcewriterlist.List[Sort]
            if m.Len()==0{args=sourcewriterlist.Nil[Sort]()}else{
                it,k:=scalachamp.NewSourceMapValueIterator(m);if !k{return nil,false}
                args,k=sourcewriterlist.FromIteratorQualified(func()(Sort,bool,bool){
                    more,k:=it.HasNext();if !k||!more{return nil,false,k}
                    t,k:=it.Next();if !k{return nil,false,false};v,k:=sourceBuiltinAwareToSort(x,t);return v,k,k
                });if !k{return nil,false}
            }
            return target(args)
        }
    }
    // Original super.toSort body still dispatches recursive calls
    // virtually through actual builtin-aware concrete receiver.
    return sourceSymbolConverterSortBody(typ,o.effects.atomic,o.effects.collection,func(t silver.Type)(Sort,bool){return sourceBuiltinAwareToSort(x,t)})
}
