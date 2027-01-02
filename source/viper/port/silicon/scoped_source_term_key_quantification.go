// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Trigger StructuralEqualityUnaryOp and Quantification CF.
package silicon
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/silver")
func sourceTermKeyTriggerHash(t *Trigger,w *sourceTermKeyEffects)(uint32,bool){
    if !sourceTriggerKnown(t)||!w.known(){return 0,false}
    // Original def hashCode = p.hashCode, not cached class hash.
    return sourcewriterlist.Hash(t.sourceTrigger.p,func(t Term)(uint32,bool){return sourceTermKeyHash(t,w)})
}
func sourceTermKeyTriggerEqual(a,b *Trigger,w *sourceTermKeyEffects)(bool,bool){
    if !sourceTriggerKnown(a)||!sourceTriggerKnown(b)||!w.known(){return false,false}
    if a==b{return true,true}
    // Original UnaryOp.equals class demand other then receiver.
    same,k:=w.sameClass(b,a);if !k||!same{return same,k}
    return sourcewriterlist.Equal(a.sourceTrigger.p,b.sourceTrigger.p,func(a,b Term)(bool,bool){return sourceTermKeyEqual(a,b,w)})
}
func sourceTermKeyQuantificationHash(x *Quantification,w *sourceTermKeyEffects)(uint32,bool){
    if !sourceQuantificationKnown(x)||!w.known(){return 0,false}
    m:=x.sourceQuantification.members
    return sourceCFKeyHash(&x.CondFlyweight,x,"Quantification",w,func()(uint32,bool){
        q,k:=scalavalue.ScalaCaseClassValueHash("Forall");if !k{return 0,false}
        vars,k:=sourcewriterlist.Hash(m.vars,func(v *Var)(uint32,bool){return sourceTermKeyVarHash(v,w)});if !k{return 0,false}
        body,k:=sourceTermKeyHash(m.body,w);if !k{return 0,false}
        triggers,k:=sourcewriterlist.Hash(m.triggers,func(t *Trigger)(uint32,bool){return sourceTermKeyTriggerHash(t,w)});if !k{return 0,false}
        name,k:=scalavalue.ScalaUTF16StringHash(m.name);if !k{return 0,false}
        // Actual source admitted false/global and canonical None.
        weight,k:=scalavalue.ScalaCaseClassValueHash("None");if !k{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("Tuple7",q,vars,body,triggers,name,1237,weight)
    })
}
func sourceTermKeyQuantificationMembersEqual(a,b *Quantification,w *sourceTermKeyEffects)(bool,bool){
    if !sourceQuantificationKnown(a)||!sourceQuantificationKnown(b){return false,false}
    x,y:=a.sourceQuantification.members,b.sourceQuantification.members
    if x.q!=y.q{return false,false} // selected exact Forall owner only
    same,k:=sourcewriterlist.Equal(x.vars,y.vars,func(a,b *Var)(bool,bool){return sourceTermKeyEqual(a,b,w)});if !k||!same{return same,k}
    same,k=sourceTermKeyEqual(x.body,y.body,w);if !k||!same{return same,k}
    same,k=sourcewriterlist.Equal(x.triggers,y.triggers,func(a,b *Trigger)(bool,bool){return sourceTermKeyTriggerEqual(a,b,w)});if !k||!same{return same,k}
    same,k=silver.SourceCauseStringEqual(x.name,y.name);if !k||!same{return same,k}
    return x.isGlobal==y.isGlobal&&x.weight.IsEmpty()&&y.weight.IsEmpty(),true
}
func sourceBuiltinAxiomTermKeyKnown(t Term)bool{
    if d,k:=t.(*Distinct);k{return sourceDistinctKnown(d)}
    if q,k:=t.(*Quantification);k{return sourceQuantificationKnown(q)}
    return sourceSelectedTermKnown(t)
}
func sourceBuiltinAxiomTermHash(t Term,w *sourceTermKeyEffects)(uint32,bool){
    if d,k:=t.(*Distinct);k{return sourceDistinctHash(d,w)}
    if q,k:=t.(*Quantification);k{return sourceTermKeyQuantificationHash(q,w)}
    return sourceTermKeyHash(t,w)
}
func sourceBuiltinAxiomTermEqual(a,b Term,w *sourceTermKeyEffects)(bool,bool){
    if !sourceBuiltinAxiomTermKeyKnown(a)||!sourceBuiltinAxiomTermKeyKnown(b)||!w.known(){return false,false}
    if a==b{return true,true}
    _,ad:=a.(*Distinct);_,bd:=b.(*Distinct);if ad||bd{return sourceDistinctTermEqual(a,b,w)}
    x,xk:=a.(*Quantification);y,yk:=b.(*Quantification)
    if !xk&&!yk{return sourceTermKeyEqual(a,b,w)}
    if _,ok:=a.(*UnitObjT);ok{return false,true}
    if sourceBooleanLiteralKnown(a){return false,true}
    if _,ok:=b.(*UnitObjT);ok{fly,k:=w.factories.useFlyweight();_=fly;return false,k}
    if sourceBooleanLiteralKnown(b){fly,k:=w.factories.useFlyweight();_ = fly;return false,k}
    same,k:=sourceTermKeyComparableClass(a,b,w);if !k||!same{return same,k}
    if !xk||!yk{return false,false}
    return sourceTermKeyQuantificationMembersEqual(x,y,w)
}
func sourceBuiltinAxiomTermOps(w *sourceTermKeyEffects)(*scalachamp.Ops[Term],bool){
    if !w.known(){return nil,false}
    return scalachamp.NewOps(func(t Term)(uint32,bool){return sourceBuiltinAxiomTermHash(t,w)},func(a,b Term)(bool,bool){return sourceBuiltinAxiomTermEqual(a,b,w)},func(a,b Term)(bool,bool){return a==b,sourceBuiltinAxiomTermKeyKnown(a)&&sourceBuiltinAxiomTermKeyKnown(b)})
}
