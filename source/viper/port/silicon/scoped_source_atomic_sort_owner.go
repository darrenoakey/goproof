// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala sorts Snap/Int/Bool/Ref/Perm/Unit stable modules.
package silicon
import("gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/rt")
type sourceAtomicSortOwner struct{self Sort;base *sortBase;kind string;identifier Identifier;stringLazy rt.Lazy[string];stringKnown bool}
type sourceAtomicSortModuleWitness struct{
 self *sourceAtomicSortModuleWitness
 // Actual selected original singleton access/first initialization
 // authority, never inferred from eager native compatibility globals.
 access func(string,Sort)(firstInitialization bool,known bool)
}
func sourceAtomicSortSelect(kind string)(Sort,*sortBase,string,bool){
 switch kind{
 case "Snap":return Snap,&Snap.sortBase,"Snap",true
 case "Int":return Int,&Int.sortBase,"Int",true
 case "Bool":return Bool,&Bool.sortBase,"Bool",true
 case "Ref":return Ref,&Ref.sortBase,"Ref",true
 case "Perm":return Perm,&Perm.sortBase,"Perm",true
 case "Unit":return Unit,&Unit.sortBase,"()",true
 }
 return nil,nil,"",false
}
func sourceAtomicSortKnown(s Sort)bool{
 var kind string
 switch s{case Snap:kind="Snap";case Int:kind="Int";case Bool:kind="Bool";case Ref:kind="Ref";case Perm:kind="Perm";case Unit:kind="Unit";default:return false}
 actual,b,_,k:=sourceAtomicSortSelect(kind);if !k||actual!=s||b.sourceAtomic==nil{return false}
 o:=b.sourceAtomic;if o.self!=s||o.base!=b||o.kind!=kind||o.identifier!=b.id{return false}
 id,k:=o.identifier.(*SimpleIdentifier);return k&&sourceSimpleIdentifierKnown(id)
}
func sourceAtomicSort(kind string,w *sourceAtomicSortModuleWitness)(Sort,bool){
 if w==nil||w.self!=w||w.access==nil{return nil,false}
 sort,b,name,k:=sourceAtomicSortSelect(kind);if !k{return nil,false}
 first,k:=w.access(kind,sort);if !k{return nil,false}
 if first{
  if b.sourceAtomic!=nil{return nil,false}
  // Original actual singleton field id=Identifier(literal), fresh
  // source identifier on first qualified module construction. Existing
  // native id is compatibility only, never certified as source.
  id,k:=sourceNewSimpleIdentifier(name);if !k{return nil,false}
  b.id=id;b.sourceAtomic=&sourceAtomicSortOwner{self:sort,base:b,kind:kind,identifier:id}
 }
 if !sourceAtomicSortKnown(sort){return nil,false};return sort,true
}
func sourceAtomicSortString(s Sort)(string,bool){
 if !sourceAtomicSortKnown(s){return "",false}
 var b *sortBase
 switch x:=s.(type){case *SnapT:b=&x.sortBase;case *IntT:b=&x.sortBase;case *BoolT:b=&x.sortBase;case *RefT:b=&x.sortBase;case *PermT:b=&x.sortBase;case *UnitT:b=&x.sortBase}
 o:=b.sourceAtomic
 // Original same per-module lazy val toString=id.toString.
 return o.stringLazy.GetQualified(func()(string,bool){id,k:=o.identifier.(*SimpleIdentifier);if !k||!sourceSimpleIdentifierKnown(id){return "",false};o.stringKnown=true;return id.sourceSimple.toString,true},func(string)bool{return o.stringKnown})
}
func sourceAtomicSortHash(s Sort)(uint32,bool){
 if !sourceAtomicSortKnown(s){return 0,false}
 var kind string;switch s{case Snap:kind="Snap";case Int:kind="Int";case Bool:kind="Bool";case Ref:kind="Ref";case Perm:kind="Perm";case Unit:kind="Unit"}
 return scalavalue.ScalaCaseClassValueHash(kind)
}
func sourceAtomicSortEqual(a,b Sort)(bool,bool){if !sourceAtomicSortKnown(a)||!sourceAtomicSortKnown(b){return false,false};return a==b,true}
