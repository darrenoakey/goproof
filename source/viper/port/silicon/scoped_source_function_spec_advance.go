// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// FunctionData.scala194–200 and FunctionVerificationUnit.scala260–274.
// Selected first advance after one successful empty contract traversal.
package silicon
import "gobra-direct/viper/deps/sourcewritervec"

type sourceFunctionSpecResult struct{
 result VerificationResult
 phase1 sourcewritervec.SourceWriterEffectVector[*Phase1Data]
}
// Return only after the full original first phase advance. Phase 1→2
// and positive recordings are independently held.
func sourceFunctionDataAdvanceFirst(data *FunctionData,recorders sourcewritervec.SourceWriterEffectVector[FunctionRecorder],w *sourceRecorderMergeSymbolWitness)bool{
 if !sourceFunctionDataInitialKnown(data)||!recorders.Known()||recorders.Len()!=1||!w.known(){return false}
 a:=data.sourceFunctionPrefix.axioms
 // Original assert 0 <= phase && phase <= 1, actual phase0 branch.
 if a.phase<0||a.phase>1||a.phase!=0{return false}
 encoding:=data.sourceFunctionPrefix.effects.encoding
 additional,k:=sourceDefaultFunctionDeclsAfterWellDefinedness(encoding,data);if !k{return false}
 p,k:=sourceRecorderHandlerMergePrefix(data,recorders);if !k{return false}
 if !sourceRecorderMergeSymbols(p,additional,w)||!p.symbolsComplete{return false}
 // Original phase += 1 after all assignments.
 a.firstAdvance=p
 a.phase=int32(uint32(a.phase)+1)
 data.phase=int(a.phase)
 return true
}
func sourceFunctionSpecComplete(p *sourceFunctionSpecPendingAdvance,w *sourceRecorderMergeSymbolWitness)(*sourceFunctionSpecResult,bool){
 if p==nil||p.self!=p||p.advanceStarted||p.result==nil||!p.phase1.Known()||p.phase1.Len()!=1{return nil,false}
 p.advanceStarted=true
 if !sourceFunctionDataAdvanceFirst(p.data,p.recorders,w){return nil,false}
 // Original (result, phase1Data) fresh Tuple2 only after phase advance.
 return &sourceFunctionSpecResult{result:p.result,phase1:p.phase1},true
}
