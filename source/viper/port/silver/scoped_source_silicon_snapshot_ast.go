// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SnapshotSupporter.scala90–157 selected actual source AST
// purity, AccessPredicate and quantified permission extractors.
package silver
import "gobra-direct/viper/deps/sourceoption"
func ScopedSourceSiliconSnapshotPure(e Exp)(bool,bool){return sourceQuantifiedPure(e)}
type sourceSnapshotAccessPair struct{loc ResourceAccess;perm Exp}
func ScopedSourceSiliconSnapshotAccess(e Exp)(ResourceAccess,bool,bool){
 if !sourcePureFunctionNodeOwned(e){return nil,false,false}
 a,match:=e.(AccessPredicate);if !match{return nil,false,true}
 // Original AccessPredicate.unapply = Some((loc,perm)), actual
 // retained marked access validation before getter demands.
 if ScopedSourceAccessPermissionMarked(a){if _,k:=ScopedSourceAccessPermissionOption(a);!k{return nil,false,false}}
 switch a.(type){case *FieldAccessPredicate,*PredicateAccessPredicate,*MagicWand:default:return nil,false,false}
 loc,perm:=a.Loc(),a.Perm()
 if !sourcePureFunctionNodeOwned(loc)||!sourcePureFunctionNodeOwned(perm){return nil,false,false}
 extracted:=sourceoption.Some(&sourceSnapshotAccessPair{loc,perm})
 return extracted.Get().loc,true,true
}
func ScopedSourceSiliconSnapshotFindPredicate(program *Program,name string)(*Predicate,bool){
 if _,k:=ScopedSourceProgramFieldsOf(program);!k{return nil,false}
 program.PredicatesByName();found:=sourceProgramNameGet(&program.sourceProgram.predicatesNames,name)
 if found.IsEmpty(){return nil,false};return found.Get(),true
}
func ScopedSourceSiliconSnapshotPredicateName(a *PredicateAccess)(string,bool){
 if _,k:=sourceProgramPredicateAppArgs(a);!k{return "",false}
 return a.PredicateName(),true
}
func ScopedSourceSiliconSnapshotField(a *FieldAccess)(*Field,bool){
 if !sourcePureFunctionNodeOwned(a){return nil,false}
 field:=a.Field();if !sourcePureFunctionNodeOwned(field){return nil,false};return field,true
}
func ScopedSourceSiliconSnapshotQPField(e Exp)(*FieldAccessPredicate,bool,bool){
 if !sourcePureFunctionNodeOwned(e){return nil,false,false}
 q,match:=e.(*Forall);if !match{return nil,false,true}
 result,k:=sourceQuantifiedPermissionMatch(q);if !k{return nil,false,false};if result.IsEmpty(){return nil,false,true}
 acc,match:=result.Get().access.(*FieldAccessPredicate);if !match{return nil,false,true}
 return acc,true,true
}
func ScopedSourceSiliconSnapshotQPFieldLocation(a *FieldAccessPredicate)(*Field,bool){
 if !sourcePureFunctionNodeOwned(a){return nil,false}
 if ScopedSourceAccessPermissionMarked(a){if _,k:=ScopedSourceAccessPermissionOption(a);!k{return nil,false}}
 loc,k:=a.Loc().(*FieldAccess);if !k{return nil,false}
 return ScopedSourceSiliconSnapshotField(loc)
}

// Actual selected Program.findFunction name map and successful Option.
// Missing original exception materialization remains technical.
func ScopedSourceSiliconFindFunction(program *Program,name string)(*Function,bool){
 if _,k:=ScopedSourceProgramFieldsOf(program);!k{return nil,false}
 program.FunctionsByName();result:=sourceProgramNameGet(&program.sourceProgram.functionsNames,name);if result.IsEmpty(){return nil,false}
 f:=result.Get();return f,sourcePureFunctionNodeOwned(f)
}
