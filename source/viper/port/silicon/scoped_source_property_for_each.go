// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original selected resource delayed property ForEach(Seq(c1,c2),body)
// retains exact source List and performs both original successful requires.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcearrayseq";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue")
type sourcePropertyForEachWitness struct{
 self *sourcePropertyForEachWitness
 operators *sourcePropertyOperatorWitness
 seqModule func()bool
 wrap func(*ChunkVariable,*ChunkVariable)bool
}
func(w *sourcePropertyForEachWitness)known()bool{return w!=nil&&w.self==w&&w.operators.known()&&w.seqModule!=nil&&w.wrap!=nil}
type sourcePropertyForEachOwner struct{
 self *ForEach;w *sourcePropertyForEachWitness
 chunks sourcewriterlist.List[*ChunkVariable]
 body PropertyExpression[Boolean]
}
func sourcePropertyForEachNative(x *ForEach){if x!=nil&&x.sourceForEach!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected ForEach native List projection held"})}}
func sourcePropertyForEachKnown(x *ForEach,w *sourcePropertyForEachWitness)bool{
 if x==nil||!w.known()||x.sourceForEach==nil||x.chunkVariables!=nil{return false}
 o:=x.sourceForEach;if o.self!=x||o.w!=w||o.body!=x.body||!sourcePropertyBooleanKnown(o.body,w.operators)||!o.chunks.Known(){return false}
 n,k:=sourcewriterlist.SourceListLength(o.chunks);if !k||n!=2{return false}
 a:=sourcewriterlist.Head(o.chunks);b:=sourcewriterlist.Head(sourcewriterlist.DropOne(o.chunks))
 return sourcePropertyPlaceholderKnown(a,w.operators.cases)&&sourcePropertyPlaceholderKnown(b,w.operators.cases)&&a.name=="c1"&&b.name=="c2"
}
func sourcePropertyChunkSeq(w *sourcePropertyForEachWitness,left,right *ChunkVariable)(sourcewriterlist.List[*ChunkVariable],bool){
 var zero sourcewriterlist.List[*ChunkVariable]
 if !w.known()||!w.seqModule(){return zero,false}
 // Original Seq receiver then c1 and c2; actual reference varargs
 // ArraySeq producer followed by Seq.apply -> List.from.
 if !sourcePropertyPlaceholderKnown(left,w.operators.cases)||!sourcePropertyPlaceholderKnown(right,w.operators.cases)||left.name!="c1"||right.name!="c2"{return zero,false}
 a,k:=sourcearrayseq.WrapSourceRefPair(left,right,w.wrap);if !k{return zero,false}
 return sourcearrayseq.SourceArrayToList(a)
}
func sourcePropertyChunkOps(w *sourcePropertyForEachWitness)(*scalachamp.Ops[*ChunkVariable],bool){
 if !w.known(){return nil,false}
 known:=func(x *ChunkVariable)bool{return sourcePropertyPlaceholderKnown(x,w.operators.cases)}
 eq:=func(a,b *ChunkVariable)(bool,bool){if !known(a)||!known(b){return false,false};return a==b||a.name==b.name,true}
 return scalachamp.NewOps(func(x *ChunkVariable)(uint32,bool){if !known(x){return 0,false};h,k:=scalavalue.ScalaUTF16StringHash(x.name);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("ChunkVariable",h)},eq,eq)
}
func sourcePropertyForEach(w *sourcePropertyForEachWitness,left,right *ChunkVariable,body func()(PropertyExpression[Boolean],bool))(*ForEach,bool){
 if !w.known()||body==nil||!w.operators.cases.module("ForEach"){return nil,false}
 chunks,k:=sourcePropertyChunkSeq(w,left,right);if !k{return nil,false}
 b,k:=body();if !k||!sourcePropertyBooleanKnown(b,w.operators)||!w.operators.cases.class("ForEach"){return nil,false}
 x:=&ForEach{body:b}
 // Both original Predef.require calls, success messages unforced.
 if !w.operators.cases.predef()||chunks.IsEmpty(){return nil,false}
 if !w.operators.cases.predef(){return nil,false}
 keys,k:=sourcePropertyChunkOps(w);if !k{return nil,false}
 distinct,k:=sourcewriterlist.DistinctIteratorQualified(chunks,func()(func(*ChunkVariable)(bool,bool),bool){
  seen,k:=scalachamp.NewSourceDistinctSet(keys);if !k{return nil,false};return seen.Add,true
 });if !k{return nil,false}
 n,k:=sourcewriterlist.SourceListLength(distinct);if !k{return nil,false}
 orig,k:=sourcewriterlist.SourceListLength(chunks);if !k||n!=orig{return nil,false}
 x.sourceForEach=&sourcePropertyForEachOwner{self:x,w:w,chunks:chunks,body:b}
 return x,sourcePropertyForEachKnown(x,w)
}
