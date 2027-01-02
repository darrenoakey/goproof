// Actual List and InsertionOrderedSet families returned by original contributor getters.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceMainSortIterable struct{list sourcewriterlist.List[Sort];insertion *sourceInsertionOrderedSortSet;builtin *sourceBuiltinOrderedSet[Sort];fvf *sourceBuiltinOrderedSet[*FieldValueFunction]}
func sourceMainEmitSortIterable(v DefaultMainVerifier,ss sourceMainSortIterable,sink AllProvers,w *sourceSortWrapperEmitEffects)bool{
 if !w.known(v){return false}
 if ss.fvf!=nil{
    if ss.list.Known()||ss.insertion!=nil||ss.builtin!=nil||!ss.fvf.known(){return false}
    if ss.fvf.elements.size==0{return true}
    if !sourceAllProversComment(sink,func()(string,bool){return "Declaring additional sort wrappers",true},w.preamble.comments){return false}
    return ss.fvf.foreach(func(s *FieldValueFunction)bool{return sourceEmitOneSortWrapper(v,s,sink,w)})
 }
 if ss.list.Known(){if ss.insertion!=nil||ss.builtin!=nil{return false};return sourceEmitSortWrappers(v,ss.list,sink,w)}
 if ss.builtin!=nil{
    if ss.insertion!=nil||!ss.builtin.known(){return false}
    if ss.builtin.elements.size==0{return true}
    if !sourceAllProversComment(sink,func()(string,bool){return "Declaring additional sort wrappers",true},w.preamble.comments){return false}
    return ss.builtin.foreach(func(sort Sort)bool{return sourceEmitOneSortWrapper(v,sort,sink,w)})
 }
 if !sourceInsertionOrderedSortSetKnown(ss.insertion){return false}
 // Actual nonEmpty then comment and original keys iterator foreach.
 if ss.insertion.elements.size==0{return true}
 if !sourceAllProversComment(sink,func()(string,bool){return "Declaring additional sort wrappers",true},w.preamble.comments){return false}
 return ss.insertion.foreach(func(sort Sort)bool{return sourceEmitOneSortWrapper(v,sort,sink,w)})
}
