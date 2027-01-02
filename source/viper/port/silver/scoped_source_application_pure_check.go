// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Expression.scala397/413/435/484 original args.flatMap(CheckPure),
// actual retained inner source List and receiver-family result.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceApplicationPureList(args sourcewriterlist.List[Exp])(sourcewriterlist.List[*ConsistencyError],bool){
 return sourcewriterlist.FlatMapSeq(args,func(e Exp)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
    v,k:=sourceCheckPureList(e);return v,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},k
 })
}
func sourceApplicationPureVector(args sourcewritervec.SourceWriterEffectVector[Exp])(sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
 var no sourcewritervec.SourceWriterEffectVector[*ConsistencyError]
 if !args.Known(){return no,false}
 // Original strict Vector.flatMap adds each completed List before
 // advancing to the next source argument. Physical backing held.
 var values []*ConsistencyError
 for i:=0;i<args.Len();i++{
    v,k:=sourceCheckPureList(args.At(i));if !k{return no,false}
    v.Each(func(e *ConsistencyError){values=append(values,e)})
 }
 return sourcewritervec.BuildFrom(args,values)
}
