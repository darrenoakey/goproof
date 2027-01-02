// Scala 2.13.18 StrictOptimizedIterableOps.zip, Apache License 2.0.
// Actual selected List receiver zip retained Vector; private builder
// never escapes and appends immediately after every fresh pair.
package sourcewriterlist
import "gobra-direct/viper/deps/sourcewritervec"
func ZipWithVector[A,B,C any](a List[A],b sourcewritervec.SourceWriterEffectVector[B],pair func(A,B)C)(List[C],bool){
 if !a.Known()||!b.Known()||pair==nil{return List[C]{},false}
 var out listBuilder[C]
 left:=a
 for i:=0;i<b.Len()&&!left.IsEmpty();i++{
    out.add(pair(Head(left),b.At(i)))
    left=DropOne(left)
 }
 return out.finish(),true
}
