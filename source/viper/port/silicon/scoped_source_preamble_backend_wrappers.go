// Selected original DefaultMainVerifier backend wrapper collection.
package silicon
import "gobra-direct/viper/silver"
func sourceMainEmitBackendWrappers(v DefaultMainVerifier,program *silver.Program,sink AllProvers,w *sourceSortWrapperEmitEffects,converter func(DefaultMainVerifier)(*DefaultSymbolConverterImpl,*sourceSymbolSortFactory,bool))bool{
 if !w.known(v)||converter==nil{return false}
 backendTypes,k:=sourceNewPreambleLinkedSet(func(t *silver.BackendType)(uint32,bool){return silver.SourceTypeHash(t)},func(a,b *silver.BackendType)(bool,bool){return silver.SourceTypeEqual(a,b)});if !k{return false}
 if !silver.ScopedSourceSiliconBackendTypeVisit(program,func(t *silver.BackendType)bool{_,k:=backendTypes.add(t);return k}){return false}
 // Original eta-expanded symbolConverter.toSort: fresh converter getter
 // within callback, not before creation or for empty receiver.
 sorts,k:=sourceMapPreambleLinkedSet(backendTypes,func(t *silver.BackendType)(Sort,bool){
  c,f,k:=converter(v);if !k||c==nil{return nil,false};return sourceSymbolConverterToSort(c,t,f)
 },sourceSortHash,sourceSortEqual);if !k{return false}
 if sorts.size==0{return true}
 if !sourceAllProversComment(sink,func()(string,bool){return "Declaring additional sort wrappers",true},w.preamble.comments){return false}
 return sorts.foreach(func(sort Sort)bool{return sourceEmitOneSortWrapper(v,sort,sink,w)})
}
