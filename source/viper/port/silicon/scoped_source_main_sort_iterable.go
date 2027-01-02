// Actual List and InsertionOrderedSet families returned by original contributor getters.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceMainSortIterable struct{list sourcewriterlist.List[Sort];insertion *sourceInsertionOrderedSortSet}
func sourceMainEmitSortIterable(v DefaultMainVerifier,ss sourceMainSortIterable,sink AllProvers,w *sourceSortWrapperEmitEffects)bool{
 if !w.known(v){return false}
 if ss.list.Known(){if ss.insertion!=nil{return false};return sourceEmitSortWrappers(v,ss.list,sink,w)}
 if !sourceInsertionOrderedSortSetKnown(ss.insertion){return false}
 // Actual nonEmpty then comment and original keys iterator foreach.
 if ss.insertion.elements.size==0{return true}
 if !sourceAllProversComment(sink,func()(string,bool){return "Declaring additional sort wrappers",true},w.preamble.comments){return false}
 return ss.insertion.foreach(func(sort Sort)bool{return sourceEmitOneSortWrapper(v,sort,sink,w)})
}
