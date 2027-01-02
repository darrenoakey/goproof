// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original PredicateInstancePlugin.scala79–91 BottomUp rule body.
package silver
func sourcePIBottomUpRule(s *sourcePIFunctionState,n Node)(Node,bool){
 if s==nil||s.plugin==nil||s.input==nil{return nil,false}
 switch x:=n.(type){
 case *PredicateInstance:return sourcePIFunctionRule(s,x)
 case *Program:
   fields,k:=ScopedSourceProgramFieldsOf(x);if !k{return nil,false}
   // Scala copy defaults preserve all other primary children; actual
   // function sequence ++ ListMap.values occurs before metadata.
   functions,k:=sourceAppendPIFunctionValues(fields.Functions,s.created);if !k{return nil,false}
   fields.Functions=functions
   return NewScopedSourceProgram(fields,x.Pos(),x.Info(),x.ErrT())
 }
 // Partial rule no-match: original strategy returns same node/context.
 return n,sourcePureFunctionNodeOwned(n)
}
