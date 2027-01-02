// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Terms.scala1064–1076 Implies.apply selected stable Boolean
// simplifications, before recursive/non-simplifying factory branches.
package silicon
import("gobra-direct/viper/rt";"gobra-direct/viper/silver")
func(o *ImpliesObjT)requireOrdinaryImpliesFactory(){sourceSelectedFactoryNativeGuard(o.sourceModule);o.sourceNativeImplies=true}
func(o *ImpliesObjT)Unapply(v *Implies)rt.Option[rt.Tuple2[Term,Term]]{o.requireOrdinaryImpliesFactory();sourceTermNativeGuard(v);return o.condFlyweightFactoryBase.Unapply(v)}
func sourceImpliesModule(w *sourceSelectedFactoryWitness)(*ImpliesObjT,bool){
 if ImpliesObj.sourceNativeImplies||!sourceSelectedFactoryModule(ImpliesObj,w){return nil,false};return ImpliesObj,true
}
type sourceImpliesPair struct{left,right Term}
func sourceImpliesSelected(module *ImpliesObjT,left,right Term,w *sourceTermKeyEffects,bools *sourceBooleanLiteralWitness)(Term,bool){
 if !w.known()||!bools.known()||!sourceSelectedFactoryKnown(module,w.factories)||!sourceBuiltinAxiomTermKeyKnown(left)||!sourceBuiltinAxiomTermKeyKnown(right){return nil,false}
 // Actual tuple argument before original ordered stable patterns.
 pair:=&sourceImpliesPair{left:left,right:right}
 t,k:=sourceBooleanLiteralAccess(true,bools);if !k{return nil,false}
 same,k:=sourceBuiltinAxiomTermEqual(t,pair.left,w);if !k{return nil,false};if same{return pair.right,true}
 f,k:=sourceBooleanLiteralAccess(false,bools);if !k{return nil,false}
 same,k=sourceBuiltinAxiomTermEqual(f,pair.left,w);if !k{return nil,false};if same{return sourceBooleanLiteralAccess(true,bools)}
 t,k=sourceBooleanLiteralAccess(true,bools);if !k{return nil,false}
 same,k=sourceBuiltinAxiomTermEqual(t,pair.right,w);if !k{return nil,false};if same{return sourceBooleanLiteralAccess(true,bools)}
 // Selected definite non-Implies RHS: nested extractor type does
 // not match. Original next equality guard then independent pair.
 if _,nested:=pair.right.(*Implies);nested{return nil,false}
 if !sourceImpliesOperandKnown(pair.left)||!sourceImpliesOperandKnown(pair.right){return nil,false}
 same,k=sourceBuiltinAxiomTermEqual(pair.left,pair.right,w);if !k{return nil,false};if same{return sourceBooleanLiteralAccess(true,bools)}
 args:=&sourceImpliesPair{pair.left,pair.right}
 fly,k:=w.factories.useFlyweight();if !k||fly{return nil,false}
 x:=&Implies{p0:args.left,p1:args.right};x.InitSelf(x)
 // Original BooleanTerm initializes Bool before CF binary tuple;
 // concrete op follows both inherited traits.
 sort,k:=sourceAtomicSort("Bool",bools.sorts);if !k{return nil,false}
 members:=&sourceImpliesPair{x.p0,x.p1};x.initCF(x,members)
 x.sourceImplies=&sourceImpliesOwner{self:x,members:members,sort:sort,op:"==>"}
 return x,sourceImpliesKnown(x)
}

type sourceImpliesOwner struct{self *Implies;members *sourceImpliesPair;sort Sort;op string;stringKnown bool}
func sourceImpliesOperandKnown(t Term)bool{
 switch x:=t.(type){
 case *App:return sourceAppKnown(x)&&x.sourceApp.sort==Bool&&sourceAtomicSortKnown(Bool)
 case *BuiltinEquals:return sourceBuiltinEqualsKnown(x)
 case *TrueObjT:return sourceBooleanLiteralKnown(x)
 case *FalseObjT:return sourceBooleanLiteralKnown(x)
 }
 return false
}
func sourceImpliesKnown(x *Implies)bool{
 if x==nil||x.Self()!=x||x.sourceImplies==nil{return false};o:=x.sourceImplies
 return o.self==x&&o.members!=nil&&o.members.left==x.p0&&o.members.right==x.p1&&x.CondFlyweight.self==x&&x.CondFlyweight.equalityDefiningMembers==o.members&&o.sort==Bool&&sourceAtomicSortKnown(o.sort)&&o.op=="==>"&&sourceImpliesOperandKnown(x.p0)&&sourceImpliesOperandKnown(x.p1)
}
func(x *Implies)requireSourceImplies(){if !sourceImpliesKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"invalid source Implies"})}}
func sourceImpliesString(x *Implies)(string,bool){
 if !sourceImpliesKnown(x){return "",false};o:=x.sourceImplies
 return x.toString.GetQualified(func()(string,bool){
  left,op,right:=x.p0,x.Op(),x.p1
  l,k:=sourceSelectedTermString(left);if !k{return "",false};r,k:=sourceSelectedTermString(right);if !k{return "",false}
  o.stringKnown=true;return l+" "+op+" "+r,true
 },func(string)bool{return o.stringKnown})
}
