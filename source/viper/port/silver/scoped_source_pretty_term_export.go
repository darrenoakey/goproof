// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func ScopedSourcePrettyLine()(*SourcePrettyDoc,bool){return sourcePrettyLine(" "),true}
func ScopedSourcePrettyGroup(d *SourcePrettyDoc)(*SourcePrettyDoc,bool){if d==nil||d.apply==nil{return nil,false};return sourcePrettyGroup(d),true}
func ScopedSourcePrettyNest(n int32,d *SourcePrettyDoc)(*SourcePrettyDoc,bool){if n!=2||d==nil||d.apply==nil{return nil,false};return sourcePrettyNest(n,d),true}
func ScopedSourcePrettyNil()(*SourcePrettyDoc,bool){return sourcePrettyNilDoc,true}
func ScopedSourcePrettySSepLine(ds sourcewriterlist.List[*SourcePrettyDoc])(*SourcePrettyDoc,bool){
    if !ds.Known()||!sourcewriterlist.Forall(ds,func(d *SourcePrettyDoc)bool{return d!=nil&&d.apply!=nil}){return nil,false}
    return sourcePrettySSep(SourceDomainSeq[*sourcePrettyDoc]{list:ds},sourcePrettyLine(" "))
}
