// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Program.scala27–33 first-list Vector fields and ordinary
// LookupTable reference; actual selected construction only.
package internal
import(
    "gobra-direct/reporting"
    "gobra-direct/util"
)
type SourceProgramFields struct{
    Types SourceDesugarResultVector[TopType]
    Members SourceDesugarResultVector[Member]
}
type sourceProgramOwner struct{self *Program;fields SourceProgramFields;table *LookupTable}
func NewSourceProgram(fields SourceProgramFields,table *LookupTable,info reporting.ParserInfo)*Program{
    if table==nil{panic(sourceDesugarResultVectorUnavailable{})}
    p:=NewProgram(fields.Types.Values(),fields.Members.Values(),table,info)
    p.sourceProgramFields=&sourceProgramOwner{self:p,fields:fields,table:table}
    return p
}
func(p *Program)ScopedSourceProgramMarked()bool{return p!=nil&&p.sourceProgramFields!=nil}
func(p *Program)ScopedSourceProgramFields()(SourceProgramFields,bool){
    var no SourceProgramFields
    if p==nil||p.sourceProgramFields==nil{return no,false}
    o:=p.sourceProgramFields;f:=o.fields
    if o.self!=p||o.table==nil||o.table!=p.Table||!f.Types.known()||!f.Members.known()||f.Types.Len()!=len(p.Types)||f.Members.Len()!=len(p.Members){return no,false}
    for i,t:=range p.Types{
        l,lk:=f.Types.At(i).(Type);r,rk:=t.(Type)
        if !lk||!rk||!sourceInternalTypeRef(l,r){return no,false}
    }
    for i,m:=range p.Members{if !sourceWriterNodeRef(f.Members.At(i),m){return no,false}}
    return f,true
}
func sourceProgramTopTypesEqual(a,b SourceDesugarResultVector[TopType])(bool,bool){
    same,known:=SourceDesugarResultVectorSame(a,b);if !known||same{return same,known}
    if a.Len()!=b.Len(){return false,true}
    for i:=0;i<a.Len();i++{
        l,lk:=a.At(i).(Type);r,rk:=b.At(i).(Type)
        if !lk||!rk{return false,false}
        eq,known:=ScopedSourceInternalTypeEqual(l,r);if !known||!eq{return eq,known}
    }
    return true,true
}
func sourceProgramTopTypesHash(v SourceDesugarResultVector[TopType])(uint32,bool){
    if !v.known(){return 0,false}
    hashes:=make([]uint32,0,v.Len())
    for i:=0;i<v.Len();i++{
        t,ok:=v.At(i).(Type);if !ok{return 0,false}
        h,known:=ScopedSourceInternalTypeHash(t);if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaVectorValueHash(hashes),true
}
