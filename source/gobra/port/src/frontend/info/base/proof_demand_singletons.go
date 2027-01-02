// Source: Gobra Type.scala actual case objects used in a supported
// implementation-demand type product. No mutable exported singleton
// interface variables, type string or semantic alias is used as admission.
package base

func ProofDemandSingletonTag(t Type) (string,bool) {
    switch x:=t.(type){
    case *nilType:if x!=nil{return "NilType",true}
    case *booleanType:if x!=nil{return "BooleanT",true}
    case *stringType:if x!=nil{return "StringT",true}
    }
    return "",false
}
