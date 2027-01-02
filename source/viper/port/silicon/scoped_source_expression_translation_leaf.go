// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original ExpressionTranslator selected leaf branches.
package silicon
import "gobra-direct/viper/silver"
type sourceExpressionTranslationLeafEffects struct{
    self *sourceExpressionTranslationLeafEffects
    bools *sourceBooleanLiteralWitness
    vars *sourceVarModuleWitness
    ids *sourceIdentifierModuleWitness
}
func(w *sourceExpressionTranslationLeafEffects)known()bool{return w!=nil&&w.self==w&&w.bools.known()&&w.vars.known()&&w.ids.known()&&w.bools.sorts==w.vars.modules}
func sourceTranslateSelectedLeaf(exp silver.Exp,toSort func(silver.Type)(Sort,bool),w *sourceExpressionTranslationLeafEffects)(Term,bool){
    if !w.known()||toSort==nil||!silver.ScopedSourceSiliconTranslationLeafKnown(exp){return nil,false}
    switch x:=exp.(type){
    case *silver.TrueLit:return sourceBooleanLiteralAccess(true,w.bools)
    case *silver.FalseLit:return sourceBooleanLiteralAccess(false,w.bools)
    case silver.AbstractLocalVar:
        // Original Var(Identifier(v.name), toSort(v.typ), false):
        // outer receiver before nested receiver, then independent type.
        module,k:=sourceVarModule(w.vars);if !k{return nil,false}
        idModule,k:=sourceIdentifierModule(w.ids);if !k{return nil,false}
        id,k:=sourceIdentifierApply(idModule,x.Name(),w.ids);if !k{return nil,false}
        sort,k:=toSort(x.Typ());if !k||!sourceSortKnown(sort){return nil,false}
        return sourceVarFactoryApply(module,id,sort,false,w.vars)
    }
    return nil,false
}
