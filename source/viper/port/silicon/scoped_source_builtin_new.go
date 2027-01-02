// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original four BuiltinDomainsContributor concrete new expressions.
// Actual class-demand token precedes caller args, technical one-shot.
package silicon
type sourceBuiltinNewEffects struct{
    self *sourceBuiltinNewEffects
    class func(string)bool
    concrete *sourceBuiltinConcreteEffects
    sorts *sourceBuiltinOrderedWitness[Sort]
    functions *sourceBuiltinOrderedWitness[*DomainFun]
    axioms *sourceBuiltinOrderedWitness[Term]
}
func(w *sourceBuiltinNewEffects)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.concrete.known()&&w.sorts.known()&&w.functions.known()&&w.axioms.known()}
type sourceBuiltinNewToken struct{self *sourceBuiltinNewToken;effects *sourceBuiltinNewEffects;kind string;used bool}
func sourceBuiltinNewDemand(w *sourceBuiltinNewEffects,kind string)(*sourceBuiltinNewToken,bool){
    if !w.known(){return nil,false}
    var class string
    switch kind{case "Set":class="DefaultSetsContributor";case "Seq":class="DefaultSequencesContributor";case "Multiset":class="DefaultMultisetsContributor";case "Map":class="DefaultMapsContributor";default:return nil,false}
    if !w.class(class){return nil,false}
    t:=&sourceBuiltinNewToken{effects:w,kind:kind};t.self=t;return t,true
}
func sourceBuiltinConstruct(t *sourceBuiltinNewToken,translator DomainsTranslator[Term],config *Config)(BuiltinDomainsContributor,bool){
    if t==nil||t.self!=t||t.used||!t.effects.known()||config==nil||!sourceBuiltinTranslatorSame(translator,translator){return nil,false}
    t.used=true
    var x BuiltinDomainsContributor
    // Original class parameters retained, inherited base then
    // actual concrete eager fields; no native constructor fallback.
    switch t.kind{
    case "Set":x=&DefaultSetsContributor{domainTranslator:translator,config:config}
    case "Seq":x=&DefaultSequencesContributor{domainTranslator:translator,config:config}
    case "Multiset":x=&DefaultMultisetsContributor{domainTranslator:translator,config:config}
    case "Map":x=&DefaultMapsContributor{domainTranslator:translator,config:config}
    default:return nil,false
    }
    w:=t.effects
    if !sourceBuiltinDomainInit(x,w.sorts,w.functions,w.axioms)||!sourceBuiltinConcreteFinish(x,t.kind,w.concrete){return nil,false}
    return x,sourceBuiltinConcreteKnown(x)
}
