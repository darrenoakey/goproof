// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Terms.scala sorts selected compound case-class constructors.
package silicon
import("gobra-direct/viper/rt";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/silver")
type sourceCompositeSortOwner struct{
 self Sort;base *sortBase;id Identifier;kind string
 first,second Sort;field string;stringLazy rt.Lazy[string];stringKnown bool
}
func sourceCompositeSortFields(v Sort)(*sourceCompositeSortOwner,bool){
 var b *sortBase;var kind,field string;var first,second Sort
 switch x:=v.(type){
 case *Seq:if x==nil{return nil,false};b=&x.sortBase;kind="Seq";first=x.elementsSort
 case *Set:if x==nil{return nil,false};b=&x.sortBase;kind="Set";first=x.elementsSort
 case *Multiset:if x==nil{return nil,false};b=&x.sortBase;kind="Multiset";first=x.elementsSort
 case *Map:if x==nil{return nil,false};b=&x.sortBase;kind="Map";first,second=x.keySort,x.valueSort
 case *UserSort:if x==nil{return nil,false};b=&x.sortBase;kind="UserSort"
 case *SMTSort:if x==nil{return nil,false};b=&x.sortBase;kind="SMTSort"
 case *FieldValueFunction:if x==nil{return nil,false};b=&x.sortBase;kind="FieldValueFunction";first=x.codomainSort;field=x.fieldName
 case *HeapSortImpl:if x==nil{return nil,false};b=&x.sortBase;kind="HeapSort";first=x.valueSort
 case *MaskSortT:if x!=MaskSort{return nil,false};b=&x.sortBase;kind="HeapSort";first=x.valueSort
 case *PredicateSnapFunction:if x==nil{return nil,false};b=&x.sortBase;kind="PredicateSnapFunction";first=x.codomainSort;field=x.predName
 case *FieldPermFunction:if x==nil{return nil,false};b=&x.sortBase;kind="FieldPermFunction"
 case *PredicatePermFunction:if x==nil{return nil,false};b=&x.sortBase;kind="PredicatePermFunction"
 default:return nil,false
 }
 o:=b.sourceComposite;if b.sourceAtomic!=nil||o==nil||o.self!=v||o.base!=b||o.kind!=kind||o.id!=b.id||o.first!=first||o.second!=second||o.field!=field{return nil,false}
 id,k:=o.id.(*SimpleIdentifier);return o,k&&sourceSimpleIdentifierKnown(id)
}
func sourceCompositeSortKnown(v Sort)bool{_,k:=sourceCompositeSortFields(v);return k}
func sourceSortKnown(v Sort)bool{return sourceAtomicSortKnown(v)||sourceCompositeSortKnown(v)||sourceSpecialSortKnown(v)}
func sourceIdentifierMarked(v Identifier)bool{switch x:=v.(type){case *SimpleIdentifier:return x!=nil&&x.sourceSimple!=nil;case *SortBasedIdentifier:return x!=nil&&x.sourceSortBased!=nil;case *SuffixedIdentifier:return x!=nil&&x.sourceSuffixed!=nil};return false}
func sourceSortMarked(v Sort)bool{
 switch x:=v.(type){
 case *MagicWandSnapFunctionT:return x!=nil&&x.sourceSpecial!=nil
 case *WandHeapSortT:return x!=nil&&x.sourceSpecial!=nil
 case *PredHeapSortT:return x!=nil&&x.sourceSpecial!=nil
 case *PredMaskSortT:return x!=nil&&x.sourceSpecial!=nil
 case *SnapT:return x!=nil&&x.sourceAtomic!=nil
 case *IntT:return x!=nil&&x.sourceAtomic!=nil
 case *BoolT:return x!=nil&&x.sourceAtomic!=nil
 case *RefT:return x!=nil&&x.sourceAtomic!=nil
 case *PermT:return x!=nil&&x.sourceAtomic!=nil
 case *UnitT:return x!=nil&&x.sourceAtomic!=nil
 case *Seq:return x!=nil&&x.sourceComposite!=nil
 case *Set:return x!=nil&&x.sourceComposite!=nil
 case *Multiset:return x!=nil&&x.sourceComposite!=nil
 case *Map:return x!=nil&&x.sourceComposite!=nil
 case *UserSort:return x!=nil&&x.sourceComposite!=nil
 case *SMTSort:return x!=nil&&x.sourceComposite!=nil
 case *FieldValueFunction:return x!=nil&&x.sourceComposite!=nil
 case *HeapSortImpl:return x!=nil&&x.sourceComposite!=nil
 case *MaskSortT:return x!=nil&&x.sourceComposite!=nil
 case *PredicateSnapFunction:return x!=nil&&x.sourceComposite!=nil
 case *FieldPermFunction:return x!=nil&&x.sourceComposite!=nil
 case *PredicatePermFunction:return x!=nil&&x.sourceComposite!=nil
 }
 return false
}
func sourceCompositeSortString(v Sort)(string,bool){
 o,k:=sourceCompositeSortFields(v);if !k{return "",false}
 return o.stringLazy.GetQualified(func()(string,bool){id,k:=o.id.(*SimpleIdentifier);if !k||!sourceSimpleIdentifierKnown(id){return "",false};o.stringKnown=true;return id.sourceSimple.toString,true},func(string)bool{return o.stringKnown})
}
func sourceSortString(v Sort)(string,bool){
 if sourceAtomicSortKnown(v){return sourceAtomicSortString(v)};if sourceSpecialSortKnown(v){return sourceSpecialSortString(v)}
 return sourceCompositeSortString(v)
}
func sourceAttachCompositeSort(v Sort,b *sortBase,kind string,id Identifier,a,c Sort,field string)(Sort,bool){
 ident,k:=id.(*SimpleIdentifier);if !k||!sourceSimpleIdentifierKnown(ident)||b==nil||b.sourceComposite!=nil||b.sourceAtomic!=nil{return nil,false}
 b.id=id;b.sourceComposite=&sourceCompositeSortOwner{self:v,base:b,id:id,kind:kind,first:a,second:c,field:field}
 return v,sourceCompositeSortKnown(v)
}
func sourceNewCollectionSort(kind string,a,c Sort)(Sort,bool){
 if !sourceSortKnown(a){return nil,false}
 if kind=="Map"{if !sourceSortKnown(c){return nil,false}}else if c!=nil{return nil,false}
 // Original fresh concrete primary object before eager id initializer.
 var actual Sort;var base *sortBase
 switch kind{
 case "Seq":x:=&Seq{elementsSort:a};actual,base=x,&x.sortBase
 case "Set":x:=&Set{elementsSort:a};actual,base=x,&x.sortBase
 case "Multiset":x:=&Multiset{elementsSort:a};actual,base=x,&x.sortBase
 case "Map":x:=&Map{keySort:a,valueSort:c};actual,base=x,&x.sortBase
 default:return nil,false
 }
 first,k:=sourceSortString(a);if !k{return nil,false}
 text:=kind+"["+first
 if kind=="Map"{second,k:=sourceSortString(c);if !k{return nil,false};text+=","+second}
 text+="]";id,k:=sourceNewSimpleIdentifier(text);if !k{return nil,false}
 return sourceAttachCompositeSort(actual,base,kind,id,a,c,"")
}
func sourceNewNamedSort(kind string,id Identifier)(Sort,bool){
 switch kind{case "UserSort":x:=&UserSort{};return sourceAttachCompositeSort(x,&x.sortBase,kind,id,nil,nil,"");case "SMTSort":x:=&SMTSort{};return sourceAttachCompositeSort(x,&x.sortBase,kind,id,nil,nil,"")}
 return nil,false
}
func sourceNewFieldValueFunctionSort(codomain Sort,field string)(Sort,bool){
 if !sourceSortKnown(codomain){return nil,false}
 x:=&FieldValueFunction{codomainSort:codomain,fieldName:field}
 // Original eager id only interpolates fieldName.
 id,k:=sourceNewSimpleIdentifier("FVF["+field+"]");if !k{return nil,false}
 return sourceAttachCompositeSort(x,&x.sortBase,"FieldValueFunction",id,codomain,nil,field)
}
func sourceSortEqual(a,b Sort)(bool,bool){
 if !sourceSortKnown(a)||!sourceSortKnown(b){return false,false}
 if a==b{return true,true}
 if sourceAtomicSortKnown(a)||sourceAtomicSortKnown(b)||sourceSpecialSortKnown(a)||sourceSpecialSortKnown(b){return false,true}
 x,k:=sourceCompositeSortFields(a);if !k{return false,false};y,k:=sourceCompositeSortFields(b);if !k{return false,false}
 if x.kind!=y.kind{return false,true}
 switch x.kind{
 case "UserSort","SMTSort":return sourceSimpleIdentifierEqual(x.id,y.id)
 case "FieldPermFunction","PredicatePermFunction":return true,true
 case "Seq","Set","Multiset","Map","FieldValueFunction","PredicateSnapFunction","HeapSort":
  same,k:=sourceSortEqual(x.first,y.first);if !k||!same{return same,k}
  if x.kind=="Map"{return sourceSortEqual(x.second,y.second)}
  if x.kind=="FieldValueFunction"||x.kind=="PredicateSnapFunction"{return silver.SourceCauseStringEqual(x.field,y.field)}
  return true,true
 }
 return false,false
}
func sourceSortHash(v Sort)(uint32,bool){
 if sourceAtomicSortKnown(v){return sourceAtomicSortHash(v)};if sourceSpecialSortKnown(v){return sourceSpecialSortHash(v)}
 o,k:=sourceCompositeSortFields(v);if !k{return 0,false}
 switch o.kind{
 case "UserSort","SMTSort":
  h,k:=sourceSimpleIdentifierHash(o.id);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash(o.kind,h)
 case "FieldPermFunction","PredicatePermFunction":return scalavalue.ScalaCaseClassValueHash(o.kind)
 case "Seq","Set","Multiset","Map","FieldValueFunction","PredicateSnapFunction","HeapSort":
  h,k:=sourceSortHash(o.first);if !k{return 0,false}
  if o.kind=="Map"{h2,k:=sourceSortHash(o.second);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash(o.kind,h,h2)}
  if o.kind=="FieldValueFunction"||o.kind=="PredicateSnapFunction"{h2,k:=scalavalue.ScalaUTF16StringHash(o.field);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash(o.kind,h,h2)}
  return scalavalue.ScalaCaseClassValueHash(o.kind,h)
 }
 return 0,false
}
