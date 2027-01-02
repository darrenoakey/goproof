// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Terms.scala137–144,517–539 actual FunctionDecl CF key law.
package silicon
import "gobra-direct/viper/deps/scalachamp"

func sourceFunctionDeclKeyKnown(x *FunctionDecl)bool{
 if !sourceFunctionDeclKnown(x){return false}
 f:=x.sourceFunctionDecl.function
 return sourceTermKeyApplicableKnown(f)&&sourceFreshIdentifierKnown(x.sourceFunctionDecl.id)
}
func sourceFunctionDeclKeyHash(x *FunctionDecl,w *sourceTermKeyEffects)(uint32,bool){
 if !sourceFunctionDeclKeyKnown(x){return 0,false}
 return sourceCFKeyHash(&x.CondFlyweight,x,"FunctionDecl",w,func()(uint32,bool){return sourceTermKeyApplicableHash(x.sourceFunctionDecl.function,w)})
}
func sourceFunctionDeclKeyEqual(a,b *FunctionDecl,w *sourceTermKeyEffects)(bool,bool){
 if !w.known()||!sourceFunctionDeclKeyKnown(a)||!sourceFunctionDeclKeyKnown(b){return false,false}
 if a==b{return true,true}
 same,k:=sourceTermKeyComparableClass(a,b,w);if !k||!same{return same,k}
 // Original single equality defining member is Function, not tuple.
 return sourceTermKeyApplicableEqual(a.sourceFunctionDecl.function,b.sourceFunctionDecl.function,w)
}
func sourceFunctionDeclKeyOps(w *sourceTermKeyEffects)(*scalachamp.Ops[*FunctionDecl],bool){
 if !w.known(){return nil,false}
 return scalachamp.NewOps(func(x *FunctionDecl)(uint32,bool){return sourceFunctionDeclKeyHash(x,w)},func(a,b *FunctionDecl)(bool,bool){return sourceFunctionDeclKeyEqual(a,b,w)},func(a,b *FunctionDecl)(bool,bool){return a==b,sourceFunctionDeclKeyKnown(a)&&sourceFunctionDeclKeyKnown(b)})
}
