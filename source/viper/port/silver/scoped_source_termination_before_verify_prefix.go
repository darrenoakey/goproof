// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original TerminationPlugin.scala243–273 source beforeVerify prefix.
package silver
import("gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/rt")
func sourceTerminationCheckFunctionPosts(x *TerminationPlugin,input *Program)bool{
 if _,known:=sourceDefaultPluginFields(x);!known{return false}
 // Original selected default plugin config null, independent
 // deactivated def short-circuits on config!=null.
 if x.deactivated(){return true}
 // Original local lazy graph is constructed only at first function
 // that has no decreases clause, then retained for the remainder.
 var cycles rt.Lazy[sourceFunctionCycleMap]
 fields,known:=ScopedSourceProgramFieldsOf(input);if !known{return false}
 return sourcewriterlist.Forall(fields.Functions,func(f *Function)bool{
    has,known:=sourceTerminationHasDecreases(f);if !known{return false}
    if has{return true}
    m,known:=cycles.GetQualified(func()(sourceFunctionCycleMap,bool){return sourceFunctionCyclesViaBody(input)},func(m sourceFunctionCycleMap)bool{return m.known})
    if !known{return false}
    funcCycles,known:=sourceFunctionCycleMapGet(m,f.Name());if !known{return false}
    calls,known:=sourceTerminationProblematicPosts(input,f,funcCycles);if !known{return false}
    return sourceTerminationReportProblematic(x,input,f,calls)
 })
}
