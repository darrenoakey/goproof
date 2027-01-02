// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// FastParser950 and ParseAst1707 actual PAxiom independent
// optional identifier and retained member annotation List.
package silver
import(
    "gobra-direct/viper/deps/fastparse"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourcePAxiomOwner struct{
    self *PAxiom
    id sourceoption.Option[*PIdnDef]
}
func sourcePAxiomFields(x *PAxiom)(*sourcePAxiomOwner,bool){
    if !sourcePNodeOwned(x)||x.sourceAxiom==nil{return nil,false}
    o:=x.sourceAxiom
    return o,o.self==x&&sourcePDelimitedOptionMatches(x.idndef,o.id)
}
func sourceParserAxiom(b *FastParserBase)fastparse.P[func(*PAnnotationsPosition)*PAxiom]{
    type parts=rt.Tuple3[*PReserved,sourceoption.Option[*PIdnDef],*PBracedExp]
    return fastparse.Map(fastparse.Def("axiomDecl",func()fastparse.P[parts]{
        kw:=b.reservedKw(Axiom)
        id:=fastparse.Map(fastparse.Opt(b.Idndef()),sourceParserOption[*PIdnDef])
        return fpSeq3(kw,id,b.BracedExp())
    }),func(t parts)func(*PAnnotationsPosition)*PAxiom{
        return func(ap *PAnnotationsPosition)*PAxiom{
            x:=NewPAxiom(ap.Annotations(),t.F1,sourcePDelimitedProjection(t.F2),t.F3,ap.Pos())
            sourceBindParsedAnnotations(x,ap)
            x.sourceAxiom=&sourcePAxiomOwner{x,t.F2}
            if _,known:=sourcePAxiomFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Axiom owner"})}
            return x
        }
    })
}
func sourcePAxiomChildFields(x *PAxiom,emit func(PNode)bool)bool{
    o,k:=sourcePAxiomFields(x);if !k{return false}
    if !sourceResolverEmitAnnotations(x,emit)||!emit(x.axiom){return false}
    if !o.id.IsEmpty()&&!emit(o.id.Get()){return false}
    return emit(x.exp)
}
