// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
func ScopedSourcePrettyLine()(*SourcePrettyDoc,bool){return sourcePrettyLine(" "),true}
func ScopedSourcePrettyGroup(d *SourcePrettyDoc)(*SourcePrettyDoc,bool){if d==nil||d.apply==nil{return nil,false};return sourcePrettyGroup(d),true}
func ScopedSourcePrettyNest(n int32,d *SourcePrettyDoc)(*SourcePrettyDoc,bool){if n!=2||d==nil||d.apply==nil{return nil,false};return sourcePrettyNest(n,d),true}
