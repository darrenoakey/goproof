// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// ParseAst.scala398 actual first-list PDomainType domain then Option
// grouped arguments; ParseAstKeyword.scala29/54–89 PDelimited custom product.
package silver
import("unicode/utf8";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceParsedDomainProduct(t *PDomainType)(*sourceParsedDomainTypeOwner,bool){
    o,k:=sourceParsedDomainTypeFields(t);if !k{return nil,false}
    if !sourcePNodeOwned(o.domain)||!utf8.ValidString(o.domain.Name())||t.genericName_!=o.domain.Name(){return nil,false}
    args,k:=sourceParsedDomainTypeEager(t,false);if !k{return nil,false}
    sub,k:=sourceParsedDomainTypeEager(t,true);if !k{return nil,false}
    same,k:=sourcewriterlist.Same(args,sub);if !k||!same{return nil,false}
    if o.args.IsEmpty(){return o,args.IsEmpty()}
    g:=o.args.Get()
    if !sourcePNodeOwned(g)||!sourcePNodeOwned(g.L())||g.L().Rs()!=LBracket||!sourcePNodeOwned(g.R())||g.R().Rs()!=RBracket{return nil,false}
    d,k:=sourcePDelimitedFields(g.Inner());if !k||!d.toSeq.Known(){return nil,false}
    same,k=sourcewriterlist.Same(args,d.toSeq);if !k||!same{return nil,false}
    if d.end.IsDefined(){v:=d.end.Get();if !sourcePNodeOwned(v)||v.Rs()!=Comma{return nil,false}}
    if !sourcewriterlist.Forall(d.inner,func(v *sourcePDelimitedPair[PType,*PReserved])bool{return v!=nil&&sourcePNodeOwned(v.delimiter)&&v.delimiter.Rs()==Comma&&sourcePNodeOwned(v.term)}){return nil,false}
    return o,true
}
func sourceParserDomainOptionEqual[A any](a,b sourceoption.Option[A],equal func(A,A)(bool,bool))(bool,bool){
    if !a.Known()||!b.Known(){return false,false}
    if sourceoption.Same(a,b){return true,true}
    if a.IsEmpty()||b.IsEmpty(){return false,true}
    return equal(a.Get(),b.Get())
}
func sourceParserDomainOptionHash[A any](a sourceoption.Option[A],hash func(A)(uint32,bool))(uint32,bool){
    if !a.Known(){return 0,false}
    if a.IsEmpty(){return scalavalue.ScalaCaseClassValueHash("None")}
    h,k:=hash(a.Get());if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Some",h)
}
func sourceParserPopulatedDomainEqual(a,b *PDomainType,eq func(PType,PType)(bool,bool))(bool,bool){
    u,uk:=sourceParsedDomainProduct(a);v,vk:=sourceParsedDomainProduct(b)
    if !uk||!vk||eq==nil{return false,false}
    if a==b{return true,true}
    if u.domain!=v.domain&&u.domain.Name()!=v.domain.Name(){return false,true}
    return sourceParserDomainOptionEqual(u.args,v.args,func(a,b *sourceParsedDomainTypeGroup)(bool,bool){
        if a==b{return true,true}
        same,k:=sourceResolverReservedEqual(a.L(),b.L());if !k||!same{return same,k}
        if a.Inner()!=b.Inner(){
            x,xk:=sourcePDelimitedFields(a.Inner());y,yk:=sourcePDelimitedFields(b.Inner());if !xk||!yk{return false,false}
            same,k=sourceParserDomainOptionEqual(x.first,y.first,eq);if !k||!same{return same,k}
            same,k=sourcewriterlist.Equal(x.inner,y.inner,func(a,b *sourcePDelimitedPair[PType,*PReserved])(bool,bool){
                if a==b{return true,true}
                same,k:=sourceResolverReservedEqual(a.delimiter,b.delimiter);if !k||!same{return same,k}
                return eq(a.term,b.term)
            });if !k||!same{return same,k}
            same,k=sourceParserDomainOptionEqual(x.end,y.end,sourceResolverReservedEqual);if !k||!same{return same,k}
        }
        return sourceResolverReservedEqual(a.R(),b.R())
    })
}
func sourceParserPopulatedDomainHash(t *PDomainType,hash func(PType)(uint32,bool))(uint32,bool){
    o,k:=sourceParsedDomainProduct(t);if !k||hash==nil{return 0,false}
    name,k:=scalavalue.ScalaUTF16StringHash(o.domain.Name());if !k{return 0,false}
    ref,k:=scalavalue.ScalaCaseClassValueHash("PIdnRef",name);if !k{return 0,false}
    option,k:=sourceParserDomainOptionHash(o.args,func(g *sourceParsedDomainTypeGroup)(uint32,bool){
        left,k:=sourceResolverReservedHash(g.L());if !k{return 0,false}
        d,k:=sourcePDelimitedFields(g.Inner());if !k{return 0,false}
        first,k:=sourceParserDomainOptionHash(d.first,hash);if !k{return 0,false}
        inner,k:=sourcewriterlist.Hash(d.inner,func(v *sourcePDelimitedPair[PType,*PReserved])(uint32,bool){
            delimiter,k:=sourceResolverReservedHash(v.delimiter);if !k{return 0,false}
            term,k:=hash(v.term);if !k{return 0,false}
            return scalavalue.ScalaCaseClassValueHash("Tuple2",delimiter,term)
        });if !k{return 0,false}
        end,k:=sourceParserDomainOptionHash(d.end,sourceResolverReservedHash);if !k{return 0,false}
        // Original custom PDelimited.hashCode Common.generateHashCode,
        // actual independent first/inner/end hashes, 32-bit wrap.
        h:=(first*41+inner)*41+end
        right,k:=sourceResolverReservedHash(g.R());if !k{return 0,false}
        return scalavalue.ScalaCaseClassValueHash("PGrouped",left,h,right)
    });if !k{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("PDomainType",ref,option)
}
