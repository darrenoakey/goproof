// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Program.scala Field/DomainAxiom and Expression.scala LocalVar checks.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
func sourceSelectedTypeConcrete(t Type)(bool,bool){
 if !sourcePureFunctionNodeOwned(t){return false,false}
 if sourceSiliconEmbeddingKnown(t){return t.IsConcrete(),true}
 switch x:=t.(type){
 case *TypeVar:if !sourceDomainTypeKeyKnown(x){return false,false}
 case AtomicType:if _,known:=SourceMeasureTypeTag(x);!known{return false,false}
 case *DomainType:
    switch{
    case ScopedSourceListDomainTypeMarked(x):if !scopedSourceListDomainTypeKnown(x){return false,false}
    case ScopedSourceEmptyDomainTypeMarked(x):if !scopedSourceEmptyDomainTypeKnown(x){return false,false}
    case ScopedSourceVectorDomainTypeMarked(x):if !scopedSourceVectorDomainTypeKnown(x){return false,false}
    case ScopedSourceDomainTypeMarked(x):if !scopedSourceDomainTypeKnown(x){return false,false}
    default:return false,false
    }
 case *SeqType,*SetType,*MultisetType,*MapType:
    if _,known:=sourceSilverCollectionFields(t);!known{return false,false}
 default:return false,false
 }
 return t.IsConcrete(),true
}
func sourceFixedMemberCheckParts(n Node)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 switch x:=n.(type){
 case *Field:
    concrete,known:=sourceSelectedTypeConcrete(x.Typ());if !known{return no,false}
    if !concrete{return sourcewriterlist.Literal(NewConsistencyError(fmt.Sprintf("Type of field %s must be concrete, but found %s.",x.Name(),rt.Str(x.Typ())),x.Pos())),true}
 case *LocalVar:
    valid,known:=sourceValidUserDefinedIdentifier(Consistency,x.Name());if !known{return no,false}
    if !valid{return sourcewriterlist.Literal(NewConsistencyError("Local var name must be valid identifier.",x.Pos())),true}
 case DomainAxiom:
    result:=sourcewriterlist.Nil[*ConsistencyError]()
    region:=func(match func(Node)bool,message string)(sourcewriterlist.List[*ConsistencyError],bool){
       none,known:=sourceSelectedNoClass(x.Exp(),match);if !known{return no,false}
       if !none{return sourcewriterlist.Literal(NewConsistencyError(message,x.Exp().Pos())),true}
       return sourcewriterlist.Nil[*ConsistencyError](),true
    }
    first,known:=region(func(n Node)bool{_,ok:=n.(*Result);return ok},"Axioms can never contain result variables.");if !known{return no,false}
    result=first
    second,known:=region(func(n Node)bool{_,ok:=n.(*Old);return ok},"Axioms can never contain old expressions.");if !known{return no,false}
    result=sourcewriterlist.Concat(result,second)
    third,known:=region(func(n Node)bool{_,ok:=n.(LocationAccess);return ok},"Axioms can never contain location accesses.");if !known{return no,false}
    result=sourcewriterlist.Concat(result,third)
    fourth,known:=region(func(n Node)bool{_,ok:=n.(*Asserting);return ok},"Axioms can never contain asserting expressions.");if !known{return no,false}
    result=sourcewriterlist.Concat(result,fourth)
    valid,known:=sourceQuantifiedBoolSubtype(x.Exp());if !known{return no,false}
    fifth:=sourcewriterlist.Nil[*ConsistencyError]()
    if !valid{fifth=sourcewriterlist.Literal(NewConsistencyError("Axioms must be of Bool type",x.Exp().Pos()))}
    result=sourcewriterlist.Concat(result,fifth)
    sixth,known:=sourceCheckPureList(x.Exp());if !known{return no,false}
    return sourcewriterlist.Concat(result,sixth),true
 default:return no,false
 }
 return sourcewriterlist.Nil[*ConsistencyError](),true
}
func sourceFixedMemberCheck(n Node)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 if !sourcePureFunctionNodeOwned(n){return no,false}
 var cell *rt.Lazy[[]*ConsistencyError]
 switch x:=n.(type){
 case *Field:cell=&x.check
 case *LocalVar:cell=&x.check
 case *NamedDomainAxiom:cell=&x.check
 case *AnonymousDomainAxiom:cell=&x.check
 default:return no,false
 }
 carrier,ok:=n.(interface{sourceNodeBase()*NodeBase});if !ok{return no,false};base:=carrier.sourceNodeBase()
 if base==nil||base.Self()!=n{return no,false}
 _,known:=cell.GetQualified(func()([]*ConsistencyError,bool){
    v,known:=sourceFixedMemberCheckParts(n);if !known{return nil,false}
    base.sourceConcreteCheck=v;return v.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(base.sourceConcreteCheck,v)})
 return base.sourceConcreteCheck,known
}
