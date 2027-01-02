// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Selected external Silicon source use of actual PrettyPrintPrimitives.
package silver
import("unicode/utf8";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type SourcePrettyDoc = sourcePrettyDoc
func ScopedSourcePrettyText(text string)(*SourcePrettyDoc,bool){if !utf8.ValidString(text){return nil,false};return sourcePrettyText(text),true}
func ScopedSourcePrettyConcat(left,right *SourcePrettyDoc)(*SourcePrettyDoc,bool){if left==nil||right==nil||left.apply==nil||right.apply==nil{return nil,false};return sourcePrettyConcat(left,right),true}
func ScopedSourcePrettySpaced(left,right *SourcePrettyDoc)(*SourcePrettyDoc,bool){if left==nil||right==nil||left.apply==nil||right.apply==nil{return nil,false};return sourcePrettySpaced(left,right),true}
func ScopedSourcePrettyParens(d *SourcePrettyDoc)(*SourcePrettyDoc,bool){if d==nil||d.apply==nil{return nil,false};return sourcePrettyParens(d),true}
func ScopedSourcePrettyLayout(width int32,d *SourcePrettyDoc)(string,bool){if width!=80||d==nil||d.apply==nil{return "",false};return sourcePrettyLayout(width,d),true}

// Original selected concrete List.to(immutable.Seq) retains same List,
// before actual ssep receives independent source space document.
func ScopedSourcePrettySSepSpace(ds sourcewriterlist.List[*SourcePrettyDoc])(*SourcePrettyDoc,bool){
 if !ds.Known()||!sourcewriterlist.Forall(ds,func(d *SourcePrettyDoc)bool{return d!=nil&&d.apply!=nil}){return nil,false}
 return sourcePrettySSep(SourceDomainSeq[*sourcePrettyDoc]{list:ds},sourcePrettySpace())
}
// Original Vector.to(immutable.Seq) retains the same Vector.
func ScopedSourcePrettySSepSpaceVector(ds sourcewritervec.SourceWriterEffectVector[*SourcePrettyDoc])(*SourcePrettyDoc,bool){
 if !ds.Known()||ds.Len()>32{return nil,false}
 for i:=0;i<ds.Len();i++{d:=ds.At(i);if d==nil||d.apply==nil{return nil,false}}
 return sourcePrettySSep(SourceDomainSeq[*SourcePrettyDoc]{vector:ds},sourcePrettySpace())
}
