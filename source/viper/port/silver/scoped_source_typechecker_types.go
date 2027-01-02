// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala407–455 actual selected primitive, domain and
// collection type check with retained source name filters/options.
package silver
import(
    "strconv"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceTypeCheckLength[T any](g *PGrouped[*PDelimited[T,*PReserved]])(int,bool){
    if !sourcePNodeOwned(g){return 0,false}
    return sourcePDelimitedLength(g.Inner())
}
func sourceTypeCheckOptionLength[T any](args sourceoption.Option[*PGrouped[*PDelimited[T,*PReserved]]])(sourceoption.Option[int],bool){
    no:=sourceoption.None[int]()
    if !args.Known(){return no,false}
    if args.IsEmpty(){return no,true}
    n,k:=sourceTypeCheckLength(args.Get());if !k{return no,false}
    return sourceoption.Some(n),true
}
func sourceTypeCheckMustLength[T any](g *PGrouped[*PDelimited[T,*PReserved]])int{
    n,k:=sourceTypeCheckLength(g)
    if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker type-argument length"})}
    return n
}
func sourceTypeCheckMustDomain(x *PDomain)*sourcePDomainOwner{
    o,k:=sourcePDomainFields(x)
    if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker domain declaration"})}
    return o
}
func sourceTypeCheckerCheckType(x *TypeChecker,t PType)bool{
    if _,k:=sourceTypeCheckerFields(x);!k||!sourcePNodeOwned(t){return false}
    switch p:=t.(type){
    case *PPrimitiv[*IntObjT],*PPrimitiv[*BoolObjT],*PPrimitiv[*PermObjT],*PPrimitiv[*RefObjT],*PPrimitiv[*RationalObjT]:
        _,k:=sourceResolverPrimitive(t);return k
    case *PDomainType:
        o,k:=sourceParsedDomainTypeFields(p);if !k{return false}
        // Original resolved case guard before second matched case,
        // independent assertion !isResolved.
        if p.IsResolved(){return true}
        if p.IsResolved(){panic(SourceAnnotationInfoUnavailable{Stage:"actual TypeChecker expected unresolved domain type"})}
        domain,args:=o.domain,o.args
        if _,k:=sourceIdnUseFields(domain);!k{return false}
        // Original Option.foreach of actual group, source inner
        // toSeq completes before recursively checking every type.
        if !args.IsEmpty(){
            values,k:=sourcePDelimitedToSeq(args.Get().Inner());if !k{return false}
            if !sourcewriterlist.Forall(values,func(a PType)bool{return sourceTypeCheckerCheckType(x,a)}){return false}
        }
        p.SetKind(Undeclared)
        declarations,k:=sourceIdnUseDecls(domain);if !k{return false}
        if declarations.IsEmpty(){
            if !args.IsEmpty(){
                return sourceTypeCheckerRecord(x,p,func()(string,bool){return "undeclared type `"+domain.Name()+"`, expected domain",true})
            }
            return sourceTypeCheckerRecord(x,p,func()(string,bool){return "undeclared type `"+domain.Name()+"`",true})
        }
        if !args.IsEmpty(){
            empty,k:=sourceIdnUseFilter(domain,func(d PDeclarationInner)bool{
                actual,ok:=d.(*PDomain);if !ok{return false}
                // Actual original repeated typVars getter after
                // independent class guard/Option isDefined.
                a:=sourceTypeCheckMustDomain(actual)
                if a.typVars.IsEmpty(){return false}
                b:=sourceTypeCheckMustDomain(actual)
                return sourceTypeCheckMustLength(b.typVars.Get())==sourceTypeCheckMustLength(args.Get())
            });if !k{return false}
            if empty{
                if !sourceTypeCheckerRecord(x,p,func()(string,bool){
                    name:=domain.Name()
                    n,k:=sourceTypeCheckLength(args.Get());if !k{return "",false}
                    again,k:=sourceTypeCheckLength(args.Get());if !k{return "",false}
                    plural:="s";if again==1{plural=""}
                    return "undeclared type `"+name+"`, expected domain with "+strconv.Itoa(n)+" type argument"+plural,true
                }){return false}
            }
        }else{
            empty,k:=sourceIdnUseFilter(domain,func(d PDeclarationInner)bool{
                actual,ok:=d.(*PDomain)
                return !ok||sourceTypeCheckMustDomain(actual).typVars.IsEmpty()
            });if !k{return false}
            if empty&&!sourceTypeCheckerRecord(x,p,func()(string,bool){return "undeclared type `"+domain.Name()+"`, found domain with type arguments",true}){return false}
        }
        // Original repeated domain.decl getter; if absent, independent
        // domain.decls.length, otherwise actual second decl.get.
        first,k:=sourceIdnUseDecl(domain);if !k{return false}
        if first.IsEmpty(){
            all,k:=sourceIdnUseDecls(domain);if !k{return false}
            if all.Len()>1{return sourceTypeCheckerRecord(x,p,func()(string,bool){return "ambiguous type `"+domain.Name()+"`",true})}
            return true
        }
        actual,k:=sourceIdnUseDecl(domain);if !k{return false}
        switch d:=actual.Get().(type){
        case *PDomain:
            owner,k:=sourcePDomainFields(d);if !k{return false}
            left,k:=sourceTypeCheckOptionLength(args);if !k{return false}
            right,k:=sourceTypeCheckOptionLength(owner.typVars);if !k{return false}
            // Actual Option[Int] case product primitive equality.
            same:=sourceoption.Same(left,right)
            if !same{same=left.IsEmpty()==right.IsEmpty()&&(left.IsEmpty()||left.Get()==right.Get())}
            if !sourceTypeCheckerEnsure(x,same,t,"wrong number of type arguments"){return false}
            p.SetKind(DomainObj);return true
        case *PTypeVarDecl:
            if !sourcePNodeOwned(d){return false}
            p.SetKind(TypeVarObj);return true
        default:return false
        }
    case *PSeqType,*PSetType,*PMultisetType:
        c,ok:=t.(PGenericCollectionType);if !ok{return false}
        if _,known:=sourceParserCollectionFields(c);!known{return false}
        return sourceTypeCheckerCheckType(x,c.ElementType().Inner())
    case *PMapType:
        if _,known:=sourceParserCollectionFields(p);!known{return false}
        if !sourceTypeCheckerCheckType(x,p.KeyType()){return false}
        return sourceTypeCheckerCheckType(x,p.ValueType())
    case *PFunctionType:return sourceTypeCheckerCheckFunctionType(x,p)
    // Extension and broader internal type cases held.
    default:return false
    }
}
