// Scala 2.13.18 LinearSeq.find actual selected List head/tail
// loop and fresh matched Some, Apache License 2.0.
package sourcewriterlist
import "gobra-direct/viper/deps/sourceoption"
func FindQualified[A any](v List[A],predicate func(A)(bool,bool))(sourceoption.Option[A],bool){
    no:=sourceoption.None[A]()
    if !v.Known()||predicate==nil{return no,false}
    for c:=v.head;c!=nil;c=c.tail{
        value,ok:=c.head.(A);if !ok{return no,false}
        found,known:=predicate(value);if !known{return no,false}
        if found{return sourceoption.Some(value),true}
    }
    return no,true
}
