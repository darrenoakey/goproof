// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original Program.scala192–217/247–257 actual selected name-use Option
// callbacks. Explicit known declaration classes, native formatter held.
package silver
import(
 "fmt"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
func sourceProgramDeclarationClass(d Declaration)(string,bool){
 if !sourceProgramDeclarationKnown(d){return "",false}
 switch d.(type){
 case *LocalVarDecl:return "LocalVarDecl",true
 case *Method:return "Method",true
 case *Function:return "Function",true
 case *DomainFunc:return "DomainFunc",true
 case *Field:return "Field",true
 case *Predicate:return "Predicate",true
 case *Label:return "Label",true
 case *Domain:return "Domain",true
 case *NamedDomainAxiom:return "NamedDomainAxiom",true
 default:return "",false
 }
}
func sourceProgramLocalVarUse(name string,n *LocalVar,m sourceProgramDeclarationMap)(sourceoption.Option[*ConsistencyError],bool){
 no:=sourceoption.None[*ConsistencyError]()
 found,known:=sourceProgramDeclarationGet(m,name);if !known{return no,false}
 if found.IsEmpty(){return sourceoption.Some(NewConsistencyError(fmt.Sprintf("Local variable %s not found.",name),n.Pos())),true}
 d:=found.Get()
 if local,ok:=d.(*LocalVarDecl);ok{
    same,known:=SourceTypeEqual(local.Typ(),n.Typ());if !known{return no,false};if same{return no,true}
    message:=fmt.Sprintf("No matching local variable %s found with type %s, instead found %s.",name,rt.Str(n.Typ()),rt.Str(local.Typ()))
    return sourceoption.Some(NewConsistencyError(message,n.Pos())),true
 }
 typText:=rt.Str(n.Typ())
 class,known:=sourceProgramDeclarationClass(d);if !known{return no,false}
 message:=fmt.Sprintf("No matching local variable %s found with type %s, instead found other identifier of type %s.",name,typText,class)
 return sourceoption.Some(NewConsistencyError(message,n.Pos())),true
}
func sourceProgramNameUse(name string,n Positioned,expected string,m sourceProgramDeclarationMap)(sourceoption.Option[*ConsistencyError],bool){
 no:=sourceoption.None[*ConsistencyError]()
 found,known:=sourceProgramDeclarationGet(m,name);if !known{return no,false}
 if found.IsEmpty(){return sourceoption.Some(NewConsistencyError(fmt.Sprintf("No matching identifier %s found of type %s.",name,expected),n.Pos())),true}
 class,known:=sourceProgramDeclarationClass(found.Get());if !known{return no,false}
 if class==expected{return no,true}
 return sourceoption.Some(NewConsistencyError(fmt.Sprintf("No matching identifier %s found of type %s, instead found of type %s.",name,expected,class),n.Pos())),true
}
func sourceProgramIdentifierUse(n Node,m sourceProgramDeclarationMap)(sourceoption.Option[*ConsistencyError],bool){
 no:=sourceoption.None[*ConsistencyError]()
 if !sourcePureFunctionNodeOwned(n){return no,false}
 switch x:=n.(type){
 case *LocalVar:return sourceProgramLocalVarUse(x.Name(),x,m)
 case *MethodCall:return sourceProgramNameUse(x.MethodName(),x,"Method",m)
 case *FuncApp:return sourceProgramNameUse(x.Funcname(),x,"Function",m)
 case *DomainFuncApp:return sourceProgramNameUse(x.Funcname(),x,"DomainFunc",m)
 case *FieldAccess:return sourceProgramNameUse(x.Field().Name(),x,"Field",m)
 case *PredicateAccess:return sourceProgramNameUse(x.PredicateName(),x,"Predicate",m)
 case *Goto:return sourceProgramNameUse(x.Target(),x,"Label",m)
 case *LabelledOld:
    name:=x.OldLabel()
    same,known:=SourceCauseStringEqual(name,LabelledOldObj.LhsOldLabel());if !known{return no,false};if same{return no,true}
    return sourceProgramNameUse(name,x,"Label",m)
 default:return no,true
 }
}
