// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ParseAst.scala1719–1724 and FastParser.scala962
// PSpecs.toSeq delegates actual retained PDelimited lazy List.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourcePSpecsOwner struct{
 self *PSpecs
 specs *PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]]
}
func sourcePSpecsFields(x *PSpecs)(*sourcePSpecsOwner,bool){
 if x==nil||x.Self()!=x||x.sourceSpecs==nil{return nil,false}
 o:=x.sourceSpecs
 if o.self!=x||!sourcePDelimitedRef(x.specs,o.specs){return nil,false}
 _,known:=sourcePDelimitedFields(o.specs);return o,known
}
func newSourcePSpecs(s *PDelimited[*PSpecification,*ND[rt.Option[*PReserved]]],pos Pos)*PSpecs{
 x:=NewPSpecs(s,pos);x.sourceSpecs=&sourcePSpecsOwner{x,s}
 if _,known:=sourcePSpecsFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PSpecs constructor"})}
 return x
}
func sourcePSpecsToSeq(x *PSpecs)(sourcewriterlist.List[*PSpecification],bool){
 var no sourcewriterlist.List[*PSpecification];o,known:=sourcePSpecsFields(x);if !known{return no,false}
 return sourcePDelimitedToSeq(o.specs)
}
