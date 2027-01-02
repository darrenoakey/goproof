// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Main.createInitialState four independent resource
// collections, exact InsertionOrderedSet.from and map receiver order.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp")
type sourceInitialResourceWitness struct{
 self *sourceInitialResourceWitness
 quantifiedModule func()bool
 fields *sourceBuiltinOrderedWitness[*silver.Field]
 predicates *sourceBuiltinOrderedWitness[*silver.Predicate]
 rawWands *sourceBuiltinOrderedWitness[*silver.MagicWand]
 wands *sourceBuiltinOrderedWitness[*MagicWandIdentifier]
 rawTriggers *sourceBuiltinOrderedWitness[silver.Resource]
 triggers *sourceBuiltinOrderedWitness[any]
 structure *silver.ScopedSourceMagicWandStructureWitness
 wandModule *sourceMagicWandIdentifierModuleWitness
 installed bool
}
func(w *sourceInitialResourceWitness)known(p *silver.Program)bool{return w!=nil&&w.self==w&&w.installed&&w.quantifiedModule!=nil&&w.fields.known()&&w.predicates.known()&&w.rawWands.known()&&w.wands.known()&&w.rawTriggers.known()&&w.triggers.known()&&w.structure.Known(p)&&w.wandModule.known()}
func sourceResourceIdentifierKnown(v any)bool{
 switch x:=v.(type){case *MagicWandIdentifier:return sourceMagicWandIdentifierKnown(x);case *silver.Field:return silver.ScopedSourceSiliconQuantifiedFieldKnown(x);case *silver.Predicate:return silver.ScopedSourceSiliconQuantifiedPredicateKnown(x)};return false
}
func sourceResourceIdentifierHash(v any)(uint32,bool){
 switch x:=v.(type){case *MagicWandIdentifier:return sourceMagicWandIdentifierHash(x);case *silver.Field:return silver.ScopedSourceSiliconQuantifiedFieldHash(x);case *silver.Predicate:return silver.ScopedSourceSiliconQuantifiedPredicateHash(x)};return 0,false
}
func sourceResourceIdentifierEqual(a,b any)(bool,bool){
 if !sourceResourceIdentifierKnown(a)||!sourceResourceIdentifierKnown(b){return false,false}
 switch x:=a.(type){
 case *MagicWandIdentifier:y,k:=b.(*MagicWandIdentifier);if !k{return false,true};return sourceMagicWandIdentifierEqual(x,y)
 case *silver.Field:y,k:=b.(*silver.Field);if !k{return false,true};return silver.ScopedSourceSiliconQuantifiedFieldEqual(x,y)
 case *silver.Predicate:y,k:=b.(*silver.Predicate);if !k{return false,true};return silver.ScopedSourceSiliconQuantifiedPredicateEqual(x,y)
 };return false,false
}
func sourceInitialResourceInstallKeys(w *sourceInitialResourceWitness)bool{
 if w==nil||w.self!=w||w.installed{return false}
 fields,k:=scalachamp.NewOps(silver.ScopedSourceSiliconQuantifiedFieldHash,silver.ScopedSourceSiliconQuantifiedFieldEqual,func(a,b *silver.Field)(bool,bool){return a==b,silver.ScopedSourceSiliconQuantifiedFieldKnown(a)&&silver.ScopedSourceSiliconQuantifiedFieldKnown(b)});if !k{return false}
 preds,k:=scalachamp.NewOps(silver.ScopedSourceSiliconQuantifiedPredicateHash,silver.ScopedSourceSiliconQuantifiedPredicateEqual,func(a,b *silver.Predicate)(bool,bool){return a==b,silver.ScopedSourceSiliconQuantifiedPredicateKnown(a)&&silver.ScopedSourceSiliconQuantifiedPredicateKnown(b)});if !k{return false}
 wandKnown:=func(x *silver.MagicWand)bool{return silver.ScopedSourceSiliconResourceKnown(x)}
 rawWands,k:=scalachamp.NewOps(func(x *silver.MagicWand)(uint32,bool){return silver.ScopedSourceSiliconResourceHash(x)},func(a,b *silver.MagicWand)(bool,bool){return silver.ScopedSourceSiliconResourceEqual(a,b)},func(a,b *silver.MagicWand)(bool,bool){return a==b,wandKnown(a)&&wandKnown(b)});if !k{return false}
 wands,k:=scalachamp.NewOps(sourceMagicWandIdentifierHash,sourceMagicWandIdentifierEqual,func(a,b *MagicWandIdentifier)(bool,bool){return a==b,sourceMagicWandIdentifierKnown(a)&&sourceMagicWandIdentifierKnown(b)});if !k{return false}
 rawTriggers,k:=scalachamp.NewOps(silver.ScopedSourceSiliconResourceHash,silver.ScopedSourceSiliconResourceEqual,func(a,b silver.Resource)(bool,bool){return a==b,silver.ScopedSourceSiliconResourceKnown(a)&&silver.ScopedSourceSiliconResourceKnown(b)});if !k{return false}
 triggers,k:=scalachamp.NewOps(sourceResourceIdentifierHash,sourceResourceIdentifierEqual,func(a,b any)(bool,bool){if !sourceResourceIdentifierKnown(a)||!sourceResourceIdentifierKnown(b){return false,false};return a==b,true});if !k{return false}
 if !sourceBuiltinInstallKeyLaw(w.fields,fields,silver.ScopedSourceSiliconQuantifiedFieldKnown)||!sourceBuiltinInstallKeyLaw(w.predicates,preds,silver.ScopedSourceSiliconQuantifiedPredicateKnown)||!sourceBuiltinInstallKeyLaw(w.rawWands,rawWands,wandKnown)||!sourceBuiltinInstallKeyLaw(w.wands,wands,sourceMagicWandIdentifierKnown)||!sourceBuiltinInstallKeyLaw(w.rawTriggers,rawTriggers,silver.ScopedSourceSiliconResourceKnown)||!sourceBuiltinInstallKeyLaw(w.triggers,triggers,sourceResourceIdentifierKnown){return false}
 w.installed=true;return true
}
func sourceBuiltinOrderedFromActualIterator[A any](w *sourceBuiltinOrderedWitness[A],open func()(func()(bool,bool),func()(A,bool),bool))(*sourceBuiltinOrderedSet[A],bool){
 if !w.known()||open==nil{return nil,false}
 // Actual captured module already demanded by caller. Nonordered
 // source Iterable.from newBuilder before actual input iterator.
 b,k:=sourceBuiltinOrderedNewBuilder(w);if !k{return nil,false};has,next,k:=open();if !k||has==nil||next==nil{return nil,false}
 for{more,k:=has();if !k{return nil,false};if !more{return b.result()};v,k:=next();if !k||!b.add(v){return nil,false}}
}
type sourceInitialResourceFields struct{
 fields *sourceBuiltinOrderedSet[*silver.Field];predicates *sourceBuiltinOrderedSet[*silver.Predicate]
 wands *sourceBuiltinOrderedSet[*MagicWandIdentifier];triggers *sourceBuiltinOrderedSet[any]
}
func sourceMainInitialResources(member silver.Member,p *silver.Program,w *sourceInitialResourceWitness)(*sourceInitialResourceFields,bool){
 if !w.known(p)||!silver.ScopedSourceSiliconInitialStateMemberKnown(member){return nil,false}
 // Original independent InsertionOrderedSet module before each
 // QuantifiedPermissions module and actual complete collection.
 if !w.fields.module()||!w.quantifiedModule(){return nil,false}
 f,k:=silver.ScopedSourceSiliconQuantifiedFields(member,p);if !k{return nil,false}
 fields,k:=sourceBuiltinOrderedFromActualIterator(w.fields,func()(func()(bool,bool),func()(*silver.Field,bool),bool){i,k:=silver.ScopedSourceQuantifiedFieldsIterator(f);if !k{return nil,nil,false};return i.HasNext,i.Next,true});if !k{return nil,false}
 if !w.predicates.module()||!w.quantifiedModule(){return nil,false}
 pr,k:=silver.ScopedSourceSiliconQuantifiedPredicates(member,p);if !k{return nil,false}
 preds,k:=sourceBuiltinOrderedFromActualIterator(w.predicates,func()(func()(bool,bool),func()(*silver.Predicate,bool),bool){i,k:=pr.Iterator();if !k{return nil,nil,false};return i.HasNext,i.Next,true});if !k{return nil,false}
 if !w.rawWands.module()||!w.quantifiedModule(){return nil,false}
 structures,k:=silver.ScopedSourceSiliconQuantifiedWands(member,p,w.structure.Structure);if !k{return nil,false}
 rawWands,k:=sourceBuiltinOrderedFromActualIterator(w.rawWands,func()(func()(bool,bool),func()(*silver.MagicWand,bool),bool){i,k:=scalachamp.NewSourceSetIterator(structures);if !k{return nil,nil,false};return i.HasNext,i.Next,true});if !k{return nil,false}
 wands,k:=sourceBuiltinOrderedMap(rawWands,w.wands,func(v *silver.MagicWand)(*MagicWandIdentifier,bool){m,k:=sourceMagicWandIdentifierModule(w.wandModule);if !k{return nil,false};return sourceMagicWandIdentifierApply(m,v,p,w.structure,w.wandModule)});if !k{return nil,false}
 if !w.rawTriggers.module()||!w.quantifiedModule(){return nil,false}
 resources,k:=silver.ScopedSourceSiliconResourceTriggers(member,p);if !k{return nil,false}
 rawResources,k:=sourceBuiltinOrderedFromActualIterator(w.rawTriggers,func()(func()(bool,bool),func()(silver.Resource,bool),bool){i,k:=resources.Iterator();if !k{return nil,nil,false};return i.HasNext,i.Next,true});if !k{return nil,false}
 triggers,k:=sourceBuiltinOrderedMap(rawResources,w.triggers,func(r silver.Resource)(any,bool){
  if v,k:=r.(*silver.MagicWand);k{m,k:=sourceMagicWandIdentifierModule(w.wandModule);if !k{return nil,false};return sourceMagicWandIdentifierApply(m,v,p,w.structure,w.wandModule)}
  return r,silver.ScopedSourceSiliconResourceKnown(r)
 });if !k{return nil,false}
 return &sourceInitialResourceFields{fields:fields,predicates:preds,wands:wands,triggers:triggers},true
}
