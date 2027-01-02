// Source: Gobra AdvancedMemberSet.scala:85-87, TypeTyping and frontend
// PrettyPrinter.scala, pinned baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant actual method-set diagnostic adapter, no old diagnostic changes.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// The default formatter has an independently readable exact branch for
// primitive/named/qualified syntax, simple parameters and empty/flag-only
// specs. Other products may have structural hashes but not yet a certified
// display. Refuse them before evaluating a subject's formatted lazy value.
func preparedDuplicateParameters(ps []ast.PParameter) bool {
    for _,p:=range ps{
        var typ ast.PType
        switch x:=p.(type){
        case *ast.PNamedParameter:if x==nil{return false};typ=x.Typ
        case *ast.PUnnamedParameter:if x==nil{return false};typ=x.Typ
        case *ast.PExplicitGhostParameter:
            if x==nil{return false}
            switch a:=x.Actual.(type){
            case *ast.PNamedParameter:if a==nil{return false};typ=a.Typ
            case *ast.PUnnamedParameter:if a==nil{return false};typ=a.Typ
            default:return false
            }
        default:return false
        }
        if _,ok:=scalaReceiverDescribeName(typ);!ok{return false}
    }
    return true
}

func preparedDuplicateSubject(src ast.PType) (uint32,string,bool) {
    var product methodSyntaxProduct
    switch x:=src.(type){
    case *ast.PInterfaceType:
        if x==nil{return 0,"",false}
        for _,sig:=range x.MethSpecs.Values(){
            if sig==nil||sig.Spec==nil||sig.Result==nil||
                sig.Spec.Clauses.Len()!=0||sig.Spec.TerminationMeasures.Len()!=0||sig.Spec.BackendAnnotations.Len()!=0||
                !preparedDuplicateParameters(sig.Args.Values())||!preparedDuplicateParameters(sig.Result.Outs.Values()){return 0,"",false}
        }
        for _,sig:=range x.PredSpecs.Values(){
            if sig==nil||!preparedDuplicateParameters(sig.Args.Values()){return 0,"",false}
        }
        // This descriptor also verifies all ID/name and embedded-name fields.
        var ok bool
        product,ok=methodInterfaceDeclaration(x);if !ok{return 0,"",false}
    case *ast.PStructType:
        if x==nil{return 0,"",false}
        for _,clause:=range x.Clauses.Values(){
            group,ok:=clause.(*ast.PFieldDecls)
            if !ok||group==nil||group.Fields.Len()==0{return 0,"",false}
            var first scalaReceiverSyntaxName
            for i,field:=range group.Fields.Values(){
                if field==nil||field.Id==nil{return 0,"",false}
                // Restrict the grouped-field printer's existing constructor
                // equality guard to certified scalar/named syntax.
                t,ok:=scalaReceiverDescribeName(field.Typ);if !ok{return 0,"",false}
                if i==0{first=t}else if t!=first{return 0,"",false}
            }
        }
        var ok bool
        product,ok=methodType(x);if !ok{return 0,"",false}
    case *ast.PAdtType:
        if x==nil{return 0,"",false}
        // Source PAdtClause prints each field group via fields.head.typ.
        // Restrict display to admitted simple name/type syntax and
        // nonempty groups, while hashing all original grouped fields.
        for _,clause:=range x.Clauses.Values() {
            if clause==nil{return 0,"",false}
            for _,group:=range clause.Args.Values() {
                if group==nil||group.Fields.Len()==0{return 0,"",false}
                for _,f:=range group.Fields.Values() {
                    if f==nil||f.Id==nil{return 0,"",false}
                    if _,ok:=scalaReceiverDescribeName(f.Typ);!ok{return 0,"",false}
                }
            }
        }
        var ok bool
        product,ok=adtTypeDeclaration(x);if !ok{return 0,"",false}
    default:return 0,"",false
    }
    hash,ok:=methodProductHash(product);if !ok{return 0,"",false}
    // The source formatter is the translated default width80/indent2
    // Doc path. A fresh default printer reads only these admitted fields,
    // not PNode.String/Formatted caches or semantic attributes.
    preview:=ast.NewDefaultPrettyPrinterBase(nil).Format(src)
    if _,ok:=util.ScalaUTF16StringHash(preview);!ok{return 0,"",false}
    return hash,preview,true
}

func preparedMethodDuplicateErrors(set scopedMethodSet,n ast.PType) []sourcebase.Message {
    out,known:=set.PrepareDuplicateMessages(n,func()(uint32,string,bool){
        return preparedDuplicateSubject(n)
    })
    if !known{util.Violation("prepared method duplicate diagnostics lack supported source subject or formatter")}
    return out
}
