// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original strict List flatMap of actual source contract callback.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
func sourceContractErrorsList(in sourcewriterlist.List[Exp],f func(Exp)(sourcewriterlist.List[*ConsistencyError],bool))(sourcewriterlist.List[*ConsistencyError],bool){
 return sourcewriterlist.FlatMapSeq(in,func(e Exp)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){r,k:=f(e);return r,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},k})
}
